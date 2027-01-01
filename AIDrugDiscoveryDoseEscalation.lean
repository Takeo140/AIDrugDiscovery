/-!
# AI Drug Discovery: Phase I Dose Escalation and MTD Selection

An eleventh part of the proof-verified AI drug discovery line in this
repository. The earlier files screen a library, add selectivity and
certificates, optimize a lead, combine two compounds, cover
dose-response and the therapeutic window, pharmacokinetics, target
mutation and resistance, drug-likeness triage, structure--activity
relationships, and patient stratification. This file covers the first
step at which a drug meets patients: **Phase I dose escalation** --
choosing, cohort by cohort, whether the next patients are treated at a
higher dose, the same dose, or a lower one, and finally selecting the
**maximum tolerated dose** (MTD) to carry forward.

The decision rules of dose escalation are small tables with large
consequences. The classical **3+3 design** treats three patients at a
dose: escalate on 0 dose-limiting toxicities (DLTs), expand to six on
1 DLT, and stop escalating on 2 or more; after six patients, escalate
only on at most 1 DLT in 6. Modern **interval designs** (the skeleton
shared by BOIN, mTPI and keyboard designs) compare the observed DLT
count at the current dose with two pre-tabulated boundaries: escalate
at or below the lower boundary, de-escalate at or above the upper one,
and stay in between. This file formalizes both layers in core Lean,
with every rate comparison kept in cross-multiplied integer form so
that no division and no rounding ever enters.

Machine-checked properties (no `sorry` anywhere):

* `intervalDecision_escalate_iff` / `intervalDecision_deescalate_iff` /
  `intervalDecision_stay_iff`
    -- the interval rule is an exact trichotomy in the DLT count:
       escalate, stay and de-escalate regions are characterized
       without slack, and a stay region exists exactly when the two
       boundaries leave a gap. Adjacent boundaries (as in the 3+3 rule
       at six patients) leave no stay decision at all.
* `intervalDecision_rank_mono`
    -- coherence of the interval rule: more DLTs at the same dose can
       never move the decision upward. The decision rank
       (escalate < stay < de-escalate) is monotone in the DLT count,
       for arbitrary boundaries.
* `threePlusThree_escalate_iff` / `threePlusThree_deescalate_iff` /
  `threePlusThree_expand_iff`
    -- the exact 3+3 table: escalation happens exactly on 0/3 or at
       most 1/6, de-escalation exactly on at least 2/3 or at least
       2/6, and expansion (treating three more at the same dose)
       exactly on 1/3.
* `threePlusThree_escalate_rate_le` / `threePlusThree_deescalate_rate_ge`
    -- the implicit target of the 3+3 design, made explicit: it
       escalates only at an observed DLT rate of at most 1/6, and it
       de-escalates only at an observed rate of at least 1/3. The
       design's unstated target toxicity is bracketed by arithmetic,
       whatever the protocol says.
* `finalDecision_escalate_iff` / `finalDecision_deescalate_iff` /
  `patientsUsed_le_six`
    -- the two-cohort path at one dose: escalation after the full
       3+3 procedure happens exactly on 0 DLTs in the first cohort,
       or 1 in the first and 0 in the expansion cohort. At most six
       patients are ever treated at a dose before the decision.
* `nextDose_le_succ` / `le_nextDose_add_one` / `nextDose_le_max` and
  `runDoses_le_max` / `runDoses_le_start_add_length` /
  `le_runDoses_add_length`
    -- no dose skipping, ever: one cohort moves the dose by at most
       one level in either direction, the dose never exceeds the
       planned maximum, and over any sequence of cohorts the dose
       stays within one level per cohort of where it started. These
       are the safety invariants a protocol promises patients.
* `tolerable_of_le_of_tolerable` / `tooToxic_of_le_of_tooToxic`
    -- MTD selection under monotone observed toxicity rates: if the
       observed DLT rate does not decrease with dose, the tolerable
       doses (observed rate at most the target, cross-multiplied)
       form a downward-closed initial segment and the too-toxic doses
       are upward closed. Eliminating a dose for toxicity therefore
       eliminates every higher dose -- the dose-elimination rule of
       interval designs is forced by monotonicity, not an extra
       assumption.
* `pooled_rate_between` / `pooled_tolerable` / `pooled_tooToxic`
    -- isotonic pooling, the engine of MTD selection: the pooled DLT
       rate of two adjacent doses lies between their two observed
       rates (the mediant inequality), pooling two tolerable doses
       stays tolerable, and pooling two too-toxic doses stays too
       toxic. Smoothing the observed rates into a non-decreasing
       sequence cannot manufacture tolerability out of toxicity.
* `recordCertified_sound` / `recordCertified_complete` /
  `recordCertified_escalate_rate_le`
    -- a decidable certificate checker for one cohort's decision
       record: cohort size 3 or 6, DLTs not exceeding patients, the
       decision exactly the 3+3 decision, and the next dose exactly
       the no-skip successor. Passing the checker implies the
       escalation-rate bound above.

A web search (2027-01-01) found no Lean formalization of Phase I dose
escalation, the 3+3 rule, interval-design decision tables, or MTD
selection. The nearest neighbouring work found is an executable
specification of the 3+3 protocol in Prolog (Norris and Triska, 2024,
arXiv:2402.08334), which proves safety and liveness properties in a
logic-programming setting, and recent Lean work on type I error
control for adaptive and group-sequential designs, which does not
cover dose-escalation rules. That is a search result, not a proof of
non-existence. The need is as wide as first-in-human development
itself: every new drug that reaches patients passes through a dose
escalation, the decision table is applied to real cohorts under
regulatory scrutiny, and its safety invariants -- no skipping, no
escalation past a toxic dose, elimination upward -- are exactly the
kind of statement that should be machine-checked rather than
re-derived by eye for each protocol.

Honest note: this is a formal prototype of the decision arithmetic,
not a dose-finding methodology. The Bayesian derivation of BOIN's
optimal boundaries, the probability of correct MTD selection, and all
other operating characteristics are outside the model; nothing here
claims the 3+3 design selects the MTD well (the literature says it
does so poorly), only what its table does and does not permit. DLTs
are counts, rates are observed fractions compared by
cross-multiplication, and monotone observed rates are an assumption
of the MTD theorems, not a conclusion. What is proved (Q.E.D.) is
the arithmetic of the escalation table, its implicit target, the
no-skip safety invariants, and the closure properties of tolerability
under monotonicity and pooling, inside the model. Judgement of the
model itself is left to the reader.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AIDrugDiscoveryDoseEscalation

/-- The three decisions a dose-escalation rule can take after a cohort:
treat the next cohort at a higher dose, at the same dose (expansion or
stay), or at a lower dose. -/
inductive Decision where
  | escalate : Decision
  | stay : Decision
  | deescalate : Decision
deriving DecidableEq, Repr

/-- Decision rank: escalation is the most aggressive decision,
de-escalation the most cautious. Coherence of a rule is monotonicity
of this rank in the observed toxicity. -/
def rank : Decision → Nat
  | .escalate => 0
  | .stay => 1
  | .deescalate => 2

/-! ## The interval decision rule

The skeleton shared by interval designs: at the current dose, with `y`
DLTs observed, escalate if `y ≤ e`, de-escalate if `d ≤ y`, and stay
in between. The boundaries `e` and `d` are supplied by the design
(BOIN derives them from a target toxicity rate; that derivation is
outside this file). -/

def intervalDecision (e d y : Nat) : Decision :=
  if y ≤ e then .escalate
  else if d ≤ y then .deescalate
  else .stay

theorem intervalDecision_escalate_iff {e d y : Nat} :
    intervalDecision e d y = .escalate ↔ y ≤ e := by
  unfold intervalDecision
  split
  · exact ⟨fun _ => by assumption, fun _ => rfl⟩
  · constructor
    · intro h
      split at h <;> simp at h
    · intro h; omega

theorem intervalDecision_deescalate_iff {e d y : Nat} :
    intervalDecision e d y = .deescalate ↔ e < y ∧ d ≤ y := by
  unfold intervalDecision
  split
  · constructor
    · intro h; simp at h
    · intro h; omega
  · split
    · exact ⟨fun _ => ⟨by omega, by assumption⟩, fun _ => rfl⟩
    · constructor
      · intro h; simp at h
      · intro h; omega

theorem intervalDecision_stay_iff {e d y : Nat} :
    intervalDecision e d y = .stay ↔ e < y ∧ y < d := by
  unfold intervalDecision
  split
  · constructor
    · intro h; simp at h
    · intro h; omega
  · split
    · constructor
      · intro h; simp at h
      · intro h; omega
    · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩

/-- With adjacent boundaries there is no stay decision: every DLT
count escalates or de-escalates. The 3+3 rule at six patients
(`e = 1`, `d = 2`) is of this form. -/
theorem intervalDecision_ne_stay_of_adjacent {e d y : Nat}
    (h : d = e + 1) : intervalDecision e d y ≠ .stay := by
  intro hstay
  have := intervalDecision_stay_iff.mp hstay
  omega

/-- A stay region exists exactly when the boundaries leave a gap:
if `e + 1 < d`, the count `e + 1` stays. -/
theorem intervalDecision_stay_of_gap {e d : Nat} (h : e + 1 < d) :
    intervalDecision e d (e + 1) = .stay :=
  intervalDecision_stay_iff.mpr ⟨by omega, h⟩

/-- Coherence: more DLTs at the same dose never move the decision
upward. The rank is monotone in the DLT count for arbitrary
boundaries, so no interval table can reward toxicity with escalation. -/
theorem intervalDecision_rank_mono {e d y₁ y₂ : Nat} (h : y₁ ≤ y₂) :
    rank (intervalDecision e d y₁) ≤ rank (intervalDecision e d y₂) := by
  by_cases h1 : y₁ ≤ e <;> by_cases h2 : y₂ ≤ e <;>
    by_cases h3 : d ≤ y₁ <;> by_cases h4 : d ≤ y₂ <;>
    simp [intervalDecision, rank, h1, h2, h3, h4] <;> omega

/-! ## The 3+3 rule

The classical table, as two interval rules: after 3 patients,
escalate on 0 DLTs, expand on 1, de-escalate on 2 or more; after 6
patients, escalate on at most 1, de-escalate on 2 or more. Any other
cohort size is not a 3+3 decision point and stays. -/

def threePlusThree (n y : Nat) : Decision :=
  if n = 3 then intervalDecision 0 2 y
  else if n = 6 then intervalDecision 1 2 y
  else .stay

theorem threePlusThree_escalate_iff {n y : Nat} :
    threePlusThree n y = .escalate ↔
      (n = 3 ∧ y = 0) ∨ (n = 6 ∧ y ≤ 1) := by
  unfold threePlusThree
  split
  · rw [intervalDecision_escalate_iff]
    constructor
    · intro h; left; omega
    · intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · split
    · rw [intervalDecision_escalate_iff]
      constructor
      · intro h; right; omega
      · intro h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    · constructor
      · intro h; simp at h
      · intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem threePlusThree_deescalate_iff {n y : Nat} :
    threePlusThree n y = .deescalate ↔
      (n = 3 ∧ 2 ≤ y) ∨ (n = 6 ∧ 2 ≤ y) := by
  unfold threePlusThree
  split
  · rw [intervalDecision_deescalate_iff]
    constructor
    · intro h; left; omega
    · intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · split
    · rw [intervalDecision_deescalate_iff]
      constructor
      · intro h; right; omega
      · intro h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    · constructor
      · intro h; simp at h
      · intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Expansion -- treating three more patients at the same dose --
happens exactly on 1 DLT in the first 3. -/
theorem threePlusThree_expand_iff {y : Nat} :
    threePlusThree 3 y = .stay ↔ y = 1 := by
  show intervalDecision 0 2 y = .stay ↔ y = 1
  rw [intervalDecision_stay_iff]
  omega

/-- The implicit target, lower side: the 3+3 design escalates only at
an observed DLT rate of at most 1/6, in cross-multiplied form
`6 * y ≤ n`. -/
theorem threePlusThree_escalate_rate_le {n y : Nat}
    (h : threePlusThree n y = .escalate) : 6 * y ≤ n := by
  rcases threePlusThree_escalate_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- The implicit target, upper side: the 3+3 design de-escalates only
at an observed DLT rate of at least 1/3, in cross-multiplied form
`n ≤ 3 * y`. Together with the previous theorem, the design's
unstated target toxicity lies between 1/6 and 1/3. -/
theorem threePlusThree_deescalate_rate_ge {n y : Nat}
    (h : threePlusThree n y = .deescalate) : n ≤ 3 * y := by
  rcases threePlusThree_deescalate_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Coherence of the 3+3 table at each of its decision points:
more DLTs never move the decision upward. -/
theorem threePlusThree_rank_mono {n y₁ y₂ : Nat} (h : y₁ ≤ y₂) :
    rank (threePlusThree n y₁) ≤ rank (threePlusThree n y₂) := by
  unfold threePlusThree
  split
  · exact intervalDecision_rank_mono h
  · split
    · exact intervalDecision_rank_mono h
    · exact Nat.le_refl _

/-! ## The two-cohort path at one dose

A dose is first tried in 3 patients; on exactly 1 DLT, 3 more are
treated and the decision is taken on the total of 6. -/

/-- The final decision at a dose, given the DLT counts of the first
cohort of 3 and of the possible expansion cohort of 3. -/
def finalDecision (y₁ y₂ : Nat) : Decision :=
  if threePlusThree 3 y₁ = .stay then threePlusThree 6 (y₁ + y₂)
  else threePlusThree 3 y₁

/-- Escalation after the full procedure happens exactly on 0 DLTs in
the first cohort, or 1 in the first and 0 in the expansion cohort.
A single DLT anywhere after an expansion blocks escalation. -/
theorem finalDecision_escalate_iff {y₁ y₂ : Nat} :
    finalDecision y₁ y₂ = .escalate ↔
      y₁ = 0 ∨ (y₁ = 1 ∧ y₂ = 0) := by
  unfold finalDecision
  by_cases h₁ : y₁ = 0
  · subst h₁
    have : threePlusThree 3 0 = .escalate := rfl
    simp only [this, reduceCtorEq, ↓reduceIte]
    simp
  · by_cases h₂ : y₁ = 1
    · subst h₂
      have hstay : threePlusThree 3 1 = .stay := rfl
      simp only [hstay, ↓reduceIte]
      constructor
      · intro h
        rcases threePlusThree_escalate_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
        · exfalso; omega
        · right; exact ⟨trivial, by omega⟩
      · intro h
        rcases h with h | ⟨_, h⟩
        · omega
        · subst h; rfl
    · have hdec : threePlusThree 3 y₁ = .deescalate :=
        threePlusThree_deescalate_iff.mpr (Or.inl ⟨rfl, by omega⟩)
      simp only [hdec, reduceCtorEq, ↓reduceIte]
      constructor
      · intro h; simp at h
      · intro h; rcases h with h | ⟨h, _⟩ <;> omega

/-- De-escalation after the full procedure happens exactly on 2 or
more DLTs in the first cohort, or 1 in the first and at least 1 more
in the expansion cohort. -/
theorem finalDecision_deescalate_iff {y₁ y₂ : Nat} :
    finalDecision y₁ y₂ = .deescalate ↔
      2 ≤ y₁ ∨ (y₁ = 1 ∧ 1 ≤ y₂) := by
  unfold finalDecision
  by_cases h₁ : y₁ = 0
  · subst h₁
    have : threePlusThree 3 0 = .escalate := rfl
    simp only [this, reduceCtorEq, ↓reduceIte]
    constructor
    · intro h; simp at h
    · intro h; rcases h with h | ⟨h, _⟩ <;> omega
  · by_cases h₂ : y₁ = 1
    · subst h₂
      have hstay : threePlusThree 3 1 = .stay := rfl
      simp only [hstay, ↓reduceIte]
      constructor
      · intro h
        rcases threePlusThree_deescalate_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
        · exfalso; omega
        · right; exact ⟨trivial, by omega⟩
      · intro h
        rcases h with h | ⟨_, h⟩
        · exfalso; omega
        · exact threePlusThree_deescalate_iff.mpr (Or.inr ⟨rfl, by omega⟩)
    · have hdec : threePlusThree 3 y₁ = .deescalate :=
        threePlusThree_deescalate_iff.mpr (Or.inl ⟨rfl, by omega⟩)
      simp only [hdec, reduceCtorEq, ↓reduceIte]
      constructor
      · intro _; left; omega
      · intro _; trivial

/-- Patients treated at one dose before the decision: 3, or 6 after
an expansion. -/
def patientsUsed (y₁ : Nat) : Nat :=
  if y₁ = 1 then 6 else 3

theorem patientsUsed_le_six (y₁ : Nat) : patientsUsed y₁ ≤ 6 := by
  unfold patientsUsed
  split <;> omega

theorem patientsUsed_eq_six_iff {y₁ : Nat} :
    patientsUsed y₁ = 6 ↔ y₁ = 1 := by
  unfold patientsUsed
  split <;> omega

/-! ## No dose skipping

The next dose after a cohort moves by at most one level, and never
past the planned maximum. Over a whole escalation, the dose stays
within one level per cohort of the starting dose. -/

def nextDose (current maxDose : Nat) : Decision → Nat
  | .escalate => min (current + 1) maxDose
  | .stay => current
  | .deescalate => current - 1

theorem nextDose_le_succ (current maxDose : Nat) (dec : Decision) :
    nextDose current maxDose dec ≤ current + 1 := by
  cases dec <;> simp [nextDose] <;> omega

theorem le_nextDose_add_one {current maxDose : Nat}
    (h : current ≤ maxDose) (dec : Decision) :
    current ≤ nextDose current maxDose dec + 1 := by
  cases dec <;> simp [nextDose] <;> omega

theorem nextDose_le_max {current maxDose : Nat}
    (h : current ≤ maxDose) (dec : Decision) :
    nextDose current maxDose dec ≤ maxDose := by
  cases dec <;> simp [nextDose] <;> omega

theorem nextDose_escalate_eq {current maxDose : Nat}
    (h : current < maxDose) :
    nextDose current maxDose .escalate = current + 1 := by
  simp [nextDose]
  omega

theorem nextDose_deescalate_lt {current maxDose : Nat}
    (h : 0 < current) :
    nextDose current maxDose .deescalate < current := by
  simp [nextDose]
  omega

/-- The dose after a sequence of cohorts, each recorded as
(patients treated, DLTs) and decided by the 3+3 rule. -/
def runDoses (maxDose : Nat) : Nat → List (Nat × Nat) → Nat
  | current, [] => current
  | current, (n, y) :: rest =>
      runDoses maxDose (nextDose current maxDose (threePlusThree n y)) rest

theorem runDoses_le_max {maxDose start : Nat} (h : start ≤ maxDose)
    (cohorts : List (Nat × Nat)) :
    runDoses maxDose start cohorts ≤ maxDose := by
  induction cohorts generalizing start with
  | nil => exact h
  | cons c rest ih =>
    obtain ⟨n, y⟩ := c
    exact ih (nextDose_le_max h _)

theorem runDoses_le_start_add_length (maxDose start : Nat)
    (cohorts : List (Nat × Nat)) :
    runDoses maxDose start cohorts ≤ start + cohorts.length := by
  induction cohorts generalizing start with
  | nil => simp [runDoses]
  | cons c rest ih =>
    obtain ⟨n, y⟩ := c
    have h1 := ih (start := nextDose start maxDose (threePlusThree n y))
    have h2 := nextDose_le_succ start maxDose (threePlusThree n y)
    simp only [runDoses, List.length_cons]
    omega

theorem le_runDoses_add_length {maxDose start : Nat}
    (h : start ≤ maxDose) (cohorts : List (Nat × Nat)) :
    start ≤ runDoses maxDose start cohorts + cohorts.length := by
  induction cohorts generalizing start with
  | nil => simp [runDoses]
  | cons c rest ih =>
    obtain ⟨n, y⟩ := c
    have hmax : nextDose start maxDose (threePlusThree n y) ≤ maxDose :=
      nextDose_le_max h _
    have h1 := ih hmax
    have h2 := le_nextDose_add_one h (threePlusThree n y)
    simp only [runDoses, List.length_cons]
    omega

/-! ## MTD selection: tolerability, monotonicity, pooling

A dose with `y` DLTs in `n` patients is tolerable at target toxicity
`a / b` when the observed rate does not exceed the target, written
cross-multiplied as `b * y ≤ a * n`. -/

def tolerable (a b n y : Nat) : Prop := b * y ≤ a * n

def tooToxic (a b n y : Nat) : Prop := a * n < b * y

theorem tolerable_or_tooToxic (a b n y : Nat) :
    tolerable a b n y ∨ tooToxic a b n y := by
  unfold tolerable tooToxic
  omega

theorem not_tolerable_and_tooToxic {a b n y : Nat} :
    ¬ (tolerable a b n y ∧ tooToxic a b n y) := by
  unfold tolerable tooToxic
  omega

/-- Downward closure of tolerability. If the observed DLT rate is
non-decreasing in dose (`y i / n i ≤ y j / n j` for `i ≤ j`, in
cross-multiplied form) and dose `j` is tolerable at the target, then
every lower dose `i` is tolerable. The tolerable doses form an
initial segment, which is what makes "the highest tolerable dose" a
well-defined MTD candidate. -/
theorem tolerable_of_le_of_tolerable {a b : Nat} {n y : Nat → Nat}
    (hn : ∀ i, 0 < n i)
    (hmono : ∀ i j, i ≤ j → y i * n j ≤ y j * n i)
    {i j : Nat} (hij : i ≤ j)
    (hj : tolerable a b (n j) (y j)) :
    tolerable a b (n i) (y i) := by
  unfold tolerable at hj ⊢
  have h1 : b * (y i * n j) ≤ b * (y j * n i) :=
    Nat.mul_le_mul_left b (hmono i j hij)
  have h2 : (b * y j) * n i ≤ (a * n j) * n i :=
    Nat.mul_le_mul_right (n i) hj
  have h3 : (b * y i) * n j ≤ (a * n i) * n j := by
    have e1 : b * (y i * n j) = (b * y i) * n j := by
      rw [Nat.mul_assoc]
    have e2 : b * (y j * n i) = (b * y j) * n i := by
      rw [Nat.mul_assoc]
    have e3 : (a * n j) * n i = (a * n i) * n j :=
      Nat.mul_right_comm a (n j) (n i)
    omega
  exact Nat.le_of_mul_le_mul_right h3 (hn j)

/-- Upward closure of excessive toxicity, the dose-elimination rule:
under monotone observed rates, if dose `i` is too toxic at the
target, every higher dose `j` is too toxic. Eliminating a dose
eliminates all doses above it. -/
theorem tooToxic_of_le_of_tooToxic {a b : Nat} {n y : Nat → Nat}
    (hn : ∀ i, 0 < n i)
    (hmono : ∀ i j, i ≤ j → y i * n j ≤ y j * n i)
    {i j : Nat} (hij : i ≤ j)
    (hi : tooToxic a b (n i) (y i)) :
    tooToxic a b (n j) (y j) := by
  unfold tooToxic at hi ⊢
  by_cases hcon : a * n j < b * y j
  · exact hcon
  · exfalso
    have hcon' : b * y j ≤ a * n j := by omega
    have h1 : b * (y i * n j) ≤ b * (y j * n i) :=
      Nat.mul_le_mul_left b (hmono i j hij)
    have h2 : (b * y j) * n i ≤ (a * n j) * n i :=
      Nat.mul_le_mul_right (n i) hcon'
    have h3 : (b * y i) * n j ≤ (a * n i) * n j := by
      have e1 : b * (y i * n j) = (b * y i) * n j := by
        rw [Nat.mul_assoc]
      have e2 : b * (y j * n i) = (b * y j) * n i := by
        rw [Nat.mul_assoc]
      have e3 : (a * n j) * n i = (a * n i) * n j :=
        Nat.mul_right_comm a (n j) (n i)
      omega
    have h4 : b * y i ≤ a * n i := Nat.le_of_mul_le_mul_right h3 (hn j)
    omega

/-- Observed data at one dose: patients treated and DLTs. -/
structure DoseData where
  n : Nat
  y : Nat
deriving DecidableEq, Repr

/-- Pooling two adjacent doses, as in isotonic regression for MTD
selection: patients and DLTs add. -/
def pooled (x z : DoseData) : DoseData :=
  ⟨x.n + z.n, x.y + z.y⟩

theorem pooled_n (x z : DoseData) : (pooled x z).n = x.n + z.n := rfl

theorem pooled_y (x z : DoseData) : (pooled x z).y = x.y + z.y := rfl

/-- The mediant inequality: the pooled DLT rate lies between the two
observed rates. In cross-multiplied form, if `y₁ / n₁ ≤ y₂ / n₂`
then `y₁ / n₁ ≤ (y₁ + y₂) / (n₁ + n₂) ≤ y₂ / n₂`. Pooling adjacent
doses to enforce a non-decreasing toxicity curve never moves a rate
outside the range of the data pooled. -/
theorem pooled_rate_between {n₁ y₁ n₂ y₂ : Nat}
    (h : y₁ * n₂ ≤ y₂ * n₁) :
    y₁ * (n₁ + n₂) ≤ (y₁ + y₂) * n₁ ∧
      (y₁ + y₂) * n₂ ≤ y₂ * (n₁ + n₂) := by
  constructor
  · rw [Nat.mul_add, Nat.add_mul]; omega
  · rw [Nat.add_mul, Nat.mul_add]; omega

/-- Pooling two tolerable doses stays tolerable at the same target:
isotonic smoothing cannot manufacture toxicity. -/
theorem pooled_tolerable {a b : Nat} {x z : DoseData}
    (hx : tolerable a b x.n x.y) (hz : tolerable a b z.n z.y) :
    tolerable a b (pooled x z).n (pooled x z).y := by
  unfold tolerable at hx hz
  show b * (x.y + z.y) ≤ a * (x.n + z.n)
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Pooling two too-toxic doses stays too toxic at the same target:
isotonic smoothing cannot manufacture tolerability either. -/
theorem pooled_tooToxic {a b : Nat} {x z : DoseData}
    (hx : tooToxic a b x.n x.y) (hz : tooToxic a b z.n z.y) :
    tooToxic a b (pooled x z).n (pooled x z).y := by
  unfold tooToxic at hx hz
  show a * (x.n + z.n) < b * (x.y + z.y)
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-! ## Certificate checker for one cohort record -/

/-- One cohort's decision record, as a protocol would log it. -/
structure CohortRecord where
  dose : Nat
  maxDose : Nat
  n : Nat
  y : Nat
  next : Nat
  decision : Decision
deriving DecidableEq, Repr

def recordConditions (r : CohortRecord) : Prop :=
  r.dose ≤ r.maxDose ∧ r.y ≤ r.n ∧ (r.n = 3 ∨ r.n = 6) ∧
    r.decision = threePlusThree r.n r.y ∧
    r.next = nextDose r.dose r.maxDose r.decision

def recordCertified (r : CohortRecord) : Bool :=
  decide (r.dose ≤ r.maxDose) && decide (r.y ≤ r.n) &&
    decide (r.n = 3 ∨ r.n = 6) &&
    decide (r.decision = threePlusThree r.n r.y) &&
    decide (r.next = nextDose r.dose r.maxDose r.decision)

theorem recordCertified_sound {r : CohortRecord}
    (h : recordCertified r = true) : recordConditions r := by
  unfold recordCertified at h
  unfold recordConditions
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem recordCertified_complete {r : CohortRecord}
    (h : recordConditions r) : recordCertified r = true := by
  unfold recordConditions at h
  unfold recordCertified
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

/-- A certified escalation record really did escalate at an observed
DLT rate of at most 1/6, and moved up by at most one dose level. -/
theorem recordCertified_escalate_rate_le {r : CohortRecord}
    (h : recordCertified r = true) (hdec : r.decision = .escalate) :
    6 * r.y ≤ r.n ∧ r.next ≤ r.dose + 1 := by
  have hc := recordCertified_sound h
  constructor
  · exact threePlusThree_escalate_rate_le (by rw [← hc.2.2.2.1, hdec])
  · rw [hc.2.2.2.2]
    exact nextDose_le_succ r.dose r.maxDose r.decision

/-! ## Worked example

Four dose levels with observed data at target toxicity 1/4
(`a = 1`, `b = 4`, tolerable iff `4 * y ≤ n`): dose 0 with 0/6 and
dose 1 with 1/6 are tolerable; dose 2 with 2/6 and dose 3 with 2/3
are too toxic. The MTD candidate is dose 1, the highest tolerable
dose, and by upward closure every dose above a too-toxic one is
eliminated. -/

def exampleData : List DoseData :=
  [⟨6, 0⟩, ⟨6, 1⟩, ⟨6, 2⟩, ⟨3, 2⟩]

example : tolerable 1 4 6 0 := by unfold tolerable; omega
example : tolerable 1 4 6 1 := by unfold tolerable; omega
example : tooToxic 1 4 6 2 := by unfold tooToxic; omega
example : tooToxic 1 4 3 2 := by unfold tooToxic; omega

/-- The 3+3 table in miniature: 0/3 escalates, 1/3 expands, 2/3
de-escalates; 1/6 escalates, 2/6 de-escalates. -/
example : threePlusThree 3 0 = .escalate := rfl
example : threePlusThree 3 1 = .stay := rfl
example : threePlusThree 3 2 = .deescalate := rfl
example : threePlusThree 6 1 = .escalate := rfl
example : threePlusThree 6 2 = .deescalate := rfl

/-- A certified cohort record: at dose 1 of at most 3, 1 DLT in 6
patients, escalate to dose 2. -/
example : recordCertified ⟨1, 3, 6, 1, 2, .escalate⟩ = true := rfl

/-- An uncertified record: escalating after 2 DLTs in 6 is not a
3+3 decision, and the checker rejects it. -/
example : recordCertified ⟨1, 3, 6, 2, 2, .escalate⟩ = false := rfl

/-- A short escalation history: start at dose 0 (maximum 3);
0/3 escalates to dose 1, 1/3 expands and stays, then 2/6
de-escalates back to dose 0. No level is ever skipped. -/
example : runDoses 3 0 [(3, 0), (3, 1), (6, 2)] = 0 := rfl

#print axioms intervalDecision_escalate_iff
#print axioms intervalDecision_deescalate_iff
#print axioms intervalDecision_stay_iff
#print axioms intervalDecision_ne_stay_of_adjacent
#print axioms intervalDecision_stay_of_gap
#print axioms intervalDecision_rank_mono
#print axioms threePlusThree_escalate_iff
#print axioms threePlusThree_deescalate_iff
#print axioms threePlusThree_expand_iff
#print axioms threePlusThree_escalate_rate_le
#print axioms threePlusThree_deescalate_rate_ge
#print axioms threePlusThree_rank_mono
#print axioms finalDecision_escalate_iff
#print axioms finalDecision_deescalate_iff
#print axioms patientsUsed_le_six
#print axioms nextDose_le_succ
#print axioms le_nextDose_add_one
#print axioms nextDose_le_max
#print axioms runDoses_le_max
#print axioms runDoses_le_start_add_length
#print axioms le_runDoses_add_length
#print axioms tolerable_of_le_of_tolerable
#print axioms tooToxic_of_le_of_tooToxic
#print axioms pooled_rate_between
#print axioms pooled_tolerable
#print axioms pooled_tooToxic
#print axioms recordCertified_sound
#print axioms recordCertified_complete
#print axioms recordCertified_escalate_rate_le

end AIDrugDiscoveryDoseEscalation
