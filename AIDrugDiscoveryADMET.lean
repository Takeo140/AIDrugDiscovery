/-!
# AI Drug Discovery: ADMET and Drug-Likeness Threshold Filters

An eighth part of the proof-verified AI drug discovery line in this
repository. `AIDrugDiscovery` screens a library, `AIDrugDiscoveryExt`
adds selectivity and certificates, `AIDrugDiscoveryDescent` optimizes a
single lead, `AIDrugDiscoveryCombo` combines two compounds,
`AIDrugDiscoveryDose` covers dose-response and the therapeutic window,
`AIDrugDiscoveryHalfLife` covers pharmacokinetics, and
`AIDrugDiscoveryResistance` covers target mutation and
re-optimization. This file covers the filter that stands in front of
all of them: **ADMET / drug-likeness triage** -- before a compound is
screened, optimized or dosed, its physicochemical descriptors are
checked against threshold rules, and compounds that break too many
rules are set aside as unlikely to be absorbed, distributed and
tolerated.

The rules formalized here are the standard ones. **Lipinski's rule of
five** (1997): poor oral absorption is more likely when a compound
violates more than one of molecular weight <= 500 Da, logP <= 5,
hydrogen-bond donors <= 5, hydrogen-bond acceptors <= 10. **Veber's
rules** (2002) add rotatable bonds <= 10 and topological polar surface
area <= 140 square angstroms for oral bioavailability. **Lead-like**
criteria are the same four Lipinski descriptors under stricter
thresholds, on the principle that a lead will gain size and lipophilicity
during optimization, so it should start with room to spare.

The model is a general threshold filter. A criterion is a pair
`(value, threshold)`; a compound's criteria list pairs each descriptor
with its threshold. The **violation count** is the number of criteria
whose value exceeds its threshold, and a compound **passes** a rule at
an **allowance** when its violation count does not exceed the allowance
(Lipinski's "more than one violation" is allowance 1).

Machine-checked properties (no `sorry` anywhere):

* `violations_le_length`
    -- a compound cannot violate more criteria than there are.
* `violations_eq_zero_iff`
    -- zero violations means exactly that every descriptor is within
       its threshold: the clean-pass characterization.
* `violations_mono`
    -- the engine of the file. If one criteria list is pointwise at
       most another in values and at least it in thresholds, its
       violation count is at most the other's. Tightening thresholds
       never turns a failing compound into a passing one, and
       improving descriptors never breaks a filter that was passed.
* `passes_mono_allowance` / `passes_of_leCriteria`
    -- passing is monotone in the allowance, and a pass under the
       stricter list implies a pass under the looser one.
* `violations_append` / `passes_append`
    -- combined rules add: the violation count of two rule sets
       together is the sum of the counts, so passing the combined
       Lipinski + Veber filter at an allowance implies passing each
       part at that allowance. No violation hides in the join.
* `violations_lipinski_le_leadLike` /
  `passes_lipinski_of_leadLike`
    -- lead-like thresholds are stricter than Lipinski's on the same
       descriptors, so every lead-like compound is Lipinski-clean at
       any allowance it meets lead-like. The stricter gate really is
       inside the looser one.
* `passes_drugLike_of_improves`
    -- if optimization improves every descriptor of a compound (none
       gets worse), a drug-likeness pass is preserved: descriptor
       improvement is safe for the filter.
* `countPass_mono` / `countPass_leadLike_le_lipinski`
    -- at library scale: if one rule never counts more violations
       than another, it passes at least as many compounds from any
       library. In particular a library never yields more lead-like
       compounds than Lipinski-passing ones -- the funnel narrows in
       the direction the thresholds say it does.
* `lipinskiCertified_sound` / `lipinskiCertified_complete`
    -- a decidable certificate checker for a claimed Lipinski pass is
       both sound and complete.

A web search (2026-12-18) found no Lean formalization of Lipinski's
rule of five, Veber's rules, lead-likeness, or ADMET threshold
filtering; the rules live in cheminformatics toolkits (RDKit and
similar) as unproved code. That is a search result, not a proof of
non-existence. The need is as wide as the field: ADMET attrition is a
leading cause of late-stage failure, so descriptor triage is applied
to essentially every compound library before expensive work begins --
and what is placed here is the proof-verified discrete form of that
gate: violation counting, threshold monotonicity, and the nesting of
the standard rules.

Honest note: this is a formal prototype. The thresholds are empirical
alerts, not laws -- approved drugs violate them, and whole modalities
(macrocycles, PROTACs, peptides) live beyond the rule of five by
design. Descriptors are natural numbers: logP is stored scaled by ten
and clamped below at zero, since only its upper threshold matters
here, and computing descriptors from a molecular structure is not
modelled. What is proved (Q.E.D.) is the correctness of the filter
arithmetic *inside the model*. Judgement of the model itself is left
to the reader.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AIDrugDiscoveryADMET

/-! ## Compounds and descriptors -/

/-- The physicochemical descriptors the threshold rules inspect.
    `logP10` is logP scaled by ten (so the Lipinski threshold 5 is
    50), clamped below at zero: the rules only bound logP above. -/
structure Compound where
  /-- Molecular weight, in daltons. -/
  mw : Nat
  /-- Ten times the octanol-water partition coefficient logP. -/
  logP10 : Nat
  /-- Hydrogen-bond donors. -/
  donors : Nat
  /-- Hydrogen-bond acceptors. -/
  acceptors : Nat
  /-- Rotatable bonds. -/
  rotatable : Nat
  /-- Topological polar surface area, in square angstroms. -/
  tpsa : Nat
deriving DecidableEq, Repr

/-! ## The general threshold filter -/

/-- The violation count of a criteria list: how many
    `(value, threshold)` pairs have the value above the threshold. -/
def violations : List (Nat × Nat) -> Nat
  | [] => 0
  | p :: cs => (if p.2 < p.1 then 1 else 0) + violations cs

/-- A criteria list passes at an allowance when its violation count
    does not exceed the allowance. Lipinski's "more than one
    violation" warning is allowance 1; a clean pass is allowance 0. -/
def passes (cs : List (Nat × Nat)) (allowance : Nat) : Prop :=
  violations cs <= allowance

/-- No compound violates more criteria than there are. -/
theorem violations_le_length (cs : List (Nat × Nat)) :
    violations cs <= cs.length := by
  induction cs with
  | nil => simp [violations]
  | cons p cs ih =>
    simp only [violations, List.length_cons]
    split <;> omega

/-- Zero violations means exactly that every descriptor is within
    its threshold. -/
theorem violations_eq_zero_iff {cs : List (Nat × Nat)} :
    violations cs = 0 <-> ∀ p ∈ cs, p.1 <= p.2 := by
  induction cs with
  | nil => simp [violations]
  | cons p cs ih =>
    constructor
    · intro h q hq
      simp only [violations] at h
      by_cases hp : p.2 < p.1
      · simp [hp] at h
      · have hcs : violations cs = 0 := by
          simp [hp] at h
          exact h
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · exact ih.mp hcs q hq'
    · intro h
      have hp : p.1 <= p.2 := h p List.mem_cons_self
      have hcs : violations cs = 0 :=
        ih.mpr (fun q hq => h q (List.mem_cons_of_mem p hq))
      simp only [violations]
      have : ¬ p.2 < p.1 := by omega
      simp [this, hcs]

/-- One criteria list is at most another when, pointwise, its values
    are no larger and its thresholds no smaller: it is the easier
    list to pass. Both tightening thresholds and worsening
    descriptors move a list upward in this order. -/
inductive LeCriteria : List (Nat × Nat) -> List (Nat × Nat) -> Prop
  | nil : LeCriteria [] []
  | cons {v v' t t' : Nat} {cs cs' : List (Nat × Nat)} :
      v <= v' -> t' <= t -> LeCriteria cs cs' ->
      LeCriteria ((v, t) :: cs) ((v', t') :: cs')

/-- The engine: violation counts respect the criteria order. The
    easier list never counts more violations than the harder one. -/
theorem violations_mono {cs cs' : List (Nat × Nat)}
    (h : LeCriteria cs cs') :
    violations cs <= violations cs' := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons v v' t t' cs cs' hv ht _ ih =>
    show (if t < v then 1 else 0) + violations cs
        <= (if t' < v' then 1 else 0) + violations cs'
    by_cases h1 : t < v <;> by_cases h2 : t' < v' <;>
      simp [h1, h2] <;> omega

/-- Passing is monotone in the allowance: a larger allowance never
    rejects what a smaller one accepted. -/
theorem passes_mono_allowance {cs : List (Nat × Nat)} {k k' : Nat}
    (h : passes cs k) (hk : k <= k') : passes cs k' :=
  Nat.le_trans h hk

/-- A pass under the harder criteria list is a pass under the easier
    one. Tightening thresholds never rescues a failing compound. -/
theorem passes_of_leCriteria {cs cs' : List (Nat × Nat)}
    (h : LeCriteria cs cs') {k : Nat} (hp : passes cs' k) :
    passes cs k :=
  Nat.le_trans (violations_mono h) hp

/-- The criteria order is preserved under joining rule sets. -/
theorem LeCriteria.append {cs cs' ds ds' : List (Nat × Nat)}
    (h1 : LeCriteria cs cs') (h2 : LeCriteria ds ds') :
    LeCriteria (cs ++ ds) (cs' ++ ds') := by
  induction h1 with
  | nil => exact h2
  | @cons v v' t t' cs cs' hv ht _ ih =>
    exact LeCriteria.cons hv ht ih

/-- Combined rules add: the violation count of two rule sets
    together is the sum of the two counts. -/
theorem violations_append (cs ds : List (Nat × Nat)) :
    violations (cs ++ ds) = violations cs + violations ds := by
  induction cs with
  | nil => simp [violations]
  | cons p cs ih =>
    simp only [List.cons_append, violations]
    rw [ih]
    omega

/-- Passing a combined filter at an allowance implies passing each
    part at that allowance: no violation hides in the join. -/
theorem passes_append {cs ds : List (Nat × Nat)} {k : Nat}
    (h : passes (cs ++ ds) k) :
    passes cs k ∧ passes ds k := by
  unfold passes at h ⊢
  rw [violations_append] at h
  constructor <;> omega

/-- Passing each part at its own allowance implies passing the
    combined filter at the sum of the allowances. -/
theorem passes_append_of {cs ds : List (Nat × Nat)} {k l : Nat}
    (h1 : passes cs k) (h2 : passes ds l) :
    passes (cs ++ ds) (k + l) := by
  unfold passes at h1 h2 ⊢
  rw [violations_append]
  omega

/-! ## The standard rules -/

/-- Lipinski's rule of five: molecular weight <= 500, logP <= 5,
    donors <= 5, acceptors <= 10. Poor oral absorption is more likely
    when more than one is violated, i.e. allowance 1. -/
def lipinskiCriteria (c : Compound) : List (Nat × Nat) :=
  [(c.mw, 500), (c.logP10, 50), (c.donors, 5), (c.acceptors, 10)]

/-- Veber's rules: rotatable bonds <= 10 and polar surface area
    <= 140, for oral bioavailability. -/
def veberCriteria (c : Compound) : List (Nat × Nat) :=
  [(c.rotatable, 10), (c.tpsa, 140)]

/-- Lead-like criteria: the Lipinski descriptors under stricter
    thresholds, leaving room for the growth optimization brings.
    Exact cutoffs vary by source; these are a common form. -/
def leadLikeCriteria (c : Compound) : List (Nat × Nat) :=
  [(c.mw, 350), (c.logP10, 30), (c.donors, 3), (c.acceptors, 7)]

/-- The combined oral drug-likeness filter: Lipinski plus Veber. -/
def drugLikeCriteria (c : Compound) : List (Nat × Nat) :=
  lipinskiCriteria c ++ veberCriteria c

/-- Lipinski's criteria are easier to pass than lead-like criteria
    on the same compound: same values, looser thresholds. -/
theorem lipinski_le_leadLike (c : Compound) :
    LeCriteria (lipinskiCriteria c) (leadLikeCriteria c) := by
  unfold lipinskiCriteria leadLikeCriteria
  exact LeCriteria.cons (Nat.le_refl _) (by omega)
    (LeCriteria.cons (Nat.le_refl _) (by omega)
      (LeCriteria.cons (Nat.le_refl _) (by omega)
        (LeCriteria.cons (Nat.le_refl _) (by omega)
          LeCriteria.nil)))

/-- A compound never counts more Lipinski violations than lead-like
    violations. -/
theorem violations_lipinski_le_leadLike (c : Compound) :
    violations (lipinskiCriteria c)
      <= violations (leadLikeCriteria c) :=
  violations_mono (lipinski_le_leadLike c)

/-- Every lead-like compound passes Lipinski at any allowance it
    meets lead-like: the stricter gate is inside the looser one. -/
theorem passes_lipinski_of_leadLike {c : Compound} {k : Nat}
    (h : passes (leadLikeCriteria c) k) :
    passes (lipinskiCriteria c) k :=
  passes_of_leCriteria (lipinski_le_leadLike c) h

/-- Passing the combined Lipinski + Veber filter at an allowance
    implies passing each rule set at that allowance. -/
theorem passes_lipinski_veber_of_drugLike {c : Compound} {k : Nat}
    (h : passes (drugLikeCriteria c) k) :
    passes (lipinskiCriteria c) k ∧ passes (veberCriteria c) k :=
  passes_append h

/-! ## Descriptor improvement is safe for the filter -/

/-- One compound improves another when no descriptor gets worse. -/
def Improves (c' c : Compound) : Prop :=
  c'.mw <= c.mw ∧ c'.logP10 <= c.logP10 ∧ c'.donors <= c.donors ∧
  c'.acceptors <= c.acceptors ∧ c'.rotatable <= c.rotatable ∧
  c'.tpsa <= c.tpsa

/-- Improving a compound makes its Lipinski criteria easier. -/
theorem lipinski_le_of_improves {c' c : Compound}
    (h : Improves c' c) :
    LeCriteria (lipinskiCriteria c') (lipinskiCriteria c) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  unfold lipinskiCriteria
  exact LeCriteria.cons h1 (Nat.le_refl _)
    (LeCriteria.cons h2 (Nat.le_refl _)
      (LeCriteria.cons h3 (Nat.le_refl _)
        (LeCriteria.cons h4 (Nat.le_refl _)
          LeCriteria.nil)))

/-- Improving a compound makes its Veber criteria easier. -/
theorem veber_le_of_improves {c' c : Compound}
    (h : Improves c' c) :
    LeCriteria (veberCriteria c') (veberCriteria c) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := h
  unfold veberCriteria
  exact LeCriteria.cons h5 (Nat.le_refl _)
    (LeCriteria.cons h6 (Nat.le_refl _)
      LeCriteria.nil)

/-- If optimization improves every descriptor, a drug-likeness pass
    is preserved. Descriptor improvement never breaks the filter. -/
theorem passes_drugLike_of_improves {c' c : Compound}
    (h : Improves c' c) {k : Nat}
    (hp : passes (drugLikeCriteria c) k) :
    passes (drugLikeCriteria c') k :=
  passes_of_leCriteria
    (LeCriteria.append (lipinski_le_of_improves h)
      (veber_le_of_improves h)) hp

/-! ## The funnel at library scale -/

/-- How many compounds of a library pass a rule at an allowance. -/
def countPass (rule : Compound -> List (Nat × Nat)) (allowance : Nat) :
    List Compound -> Nat
  | [] => 0
  | c :: lib =>
      (if violations (rule c) <= allowance then 1 else 0)
        + countPass rule allowance lib

/-- If one rule never counts more violations than another, it passes
    at least as many compounds from any library. -/
theorem countPass_mono {ruleA ruleB : Compound -> List (Nat × Nat)}
    (h : ∀ c, violations (ruleB c) <= violations (ruleA c))
    (k : Nat) (lib : List Compound) :
    countPass ruleA k lib <= countPass ruleB k lib := by
  induction lib with
  | nil => simp [countPass]
  | cons c lib ih =>
    have hc := h c
    simp only [countPass]
    by_cases h1 : violations (ruleA c) <= k <;>
      by_cases h2 : violations (ruleB c) <= k <;>
      simp [h1, h2] <;> omega

/-- A library never yields more lead-like compounds than
    Lipinski-passing ones, at any allowance: the funnel narrows in
    the direction the thresholds say it does. -/
theorem countPass_leadLike_le_lipinski (k : Nat)
    (lib : List Compound) :
    countPass leadLikeCriteria k lib
      <= countPass lipinskiCriteria k lib :=
  countPass_mono violations_lipinski_le_leadLike k lib

/-! ## Certificate checker -/

/-- A decidable checker for a claimed Lipinski pass (allowance 1,
    Lipinski's own "more than one violation" line). -/
def lipinskiCertified (c : Compound) : Bool :=
  decide (violations (lipinskiCriteria c) <= 1)

/-- The checker is sound: a certified compound really passes. -/
theorem lipinskiCertified_sound {c : Compound}
    (h : lipinskiCertified c = true) :
    passes (lipinskiCriteria c) 1 := by
  unfold lipinskiCertified at h
  show violations (lipinskiCriteria c) <= 1
  exact of_decide_eq_true h

/-- The checker is complete: every passing compound is certified. -/
theorem lipinskiCertified_complete {c : Compound}
    (h : passes (lipinskiCriteria c) 1) :
    lipinskiCertified c = true := by
  unfold lipinskiCertified
  unfold passes at h
  exact decide_eq_true h

/-! ## Examples -/

/-- An aspirin-like compound: small, moderately polar. -/
def aspirinLike : Compound :=
  ⟨180, 12, 1, 4, 3, 63⟩

/-- A compound with exactly one Lipinski violation (weight): it
    still passes at Lipinski's allowance of one. -/
def oneViolation : Compound :=
  ⟨520, 30, 2, 6, 5, 80⟩

/-- A large, lipophilic macrocycle-like compound, far beyond the
    rule of five: three Lipinski violations. -/
def macrocycleLike : Compound :=
  ⟨1202, 65, 5, 12, 15, 279⟩

/-- A compound inside Lipinski but outside lead-like on every
    descriptor: the stricter gate really is stricter. -/
def lipinskiOnly : Compound :=
  ⟨480, 45, 4, 9, 8, 120⟩

example : violations (lipinskiCriteria aspirinLike) = 0 := by decide
example : violations (drugLikeCriteria aspirinLike) = 0 := by decide
example : violations (leadLikeCriteria aspirinLike) = 0 := by decide
example : violations (lipinskiCriteria oneViolation) = 1 := by decide
example : passes (lipinskiCriteria oneViolation) 1 := by
  unfold passes
  decide
example : violations (lipinskiCriteria macrocycleLike) = 3 := by decide
example : ¬ passes (lipinskiCriteria macrocycleLike) 1 := by
  unfold passes
  decide
example : violations (lipinskiCriteria lipinskiOnly) = 0 := by decide
example : violations (leadLikeCriteria lipinskiOnly) = 4 := by decide
example :
    countPass lipinskiCriteria 1
      [aspirinLike, oneViolation, macrocycleLike, lipinskiOnly] = 3 := by
  decide
example :
    countPass leadLikeCriteria 1
      [aspirinLike, oneViolation, macrocycleLike, lipinskiOnly] = 2 := by
  decide
example : lipinskiCertified aspirinLike = true := by decide
example : lipinskiCertified macrocycleLike = false := by decide

#print axioms violations_eq_zero_iff
#print axioms violations_mono
#print axioms violations_append
#print axioms passes_lipinski_of_leadLike
#print axioms passes_drugLike_of_improves
#print axioms countPass_leadLike_le_lipinski
#print axioms lipinskiCertified_sound

end AIDrugDiscoveryADMET
