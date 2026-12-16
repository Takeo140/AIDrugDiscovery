/-!
# AI Drug Discovery: Resistance by Target Mutation and Re-optimization

A seventh part of the proof-verified AI drug discovery line in this
repository. `AIDrugDiscovery` screens a library, `AIDrugDiscoveryExt`
adds selectivity and certificates, `AIDrugDiscoveryDescent` optimizes a
single lead, `AIDrugDiscoveryCombo` combines two compounds,
`AIDrugDiscoveryDose` covers dose-response and the therapeutic window,
and `AIDrugDiscoveryHalfLife` covers pharmacokinetics. This file covers
the step that undoes a finished drug: **resistance** -- the target
mutates, a drug that fitted the old target no longer fits, and the lead
must be re-optimized against the mutant.

The model keeps the bit-fingerprint idiom of the earlier files. A drug
and a target are lists of bits of the same length; the **defect** of a
drug against a target is the number of positions where they disagree.
A **mutation** is a mask of the same length: positions marked `true`
flip. A drug is **effective** against a target at a tolerance
`threshold` when its defect is at most `threshold`, and **resistant**
(the target has escaped it) when the defect exceeds `threshold`.

Machine-checked properties (no `sorry` anywhere):

* `mismatch_target_mutate`
    -- the defect between a target and its mutant is exactly the
       number of flipped positions: mutation moves the target by
       precisely its flip count, no more and no less.
* `defect_mutant_le` / `effective_of_close_variant`
    -- breadth: a drug's defect against a mutant is at most its
       defect against the wild type plus the flip count. So a drug
       with slack in its tolerance stays effective against every
       variant that mutates few enough positions.
* `resistant_of_many_flips`
    -- the converse, and the engine of resistance: if the flip count
       exceeds the tolerance plus the drug's defect against the wild
       type, the mutant is resistant to that drug, however the drug
       was chosen. In particular (`resistant_of_perfect_of_many_flips`)
       a drug that fitted the wild type perfectly is escaped by any
       mutation flipping more positions than the tolerance.
* `mismatch_evolve_le`
    -- under a sequence of mutations the target drifts from the wild
       type by at most the total flip count: drift accumulates at
       most additively.
* `reoptimize_eq_mutant` / `reoptimize_effective`
    -- re-optimization by descent (the `improve` step of
       `AIDrugDiscoveryDescent`, retargeted at the mutant) reaches
       the mutant profile itself within a budget of the initial
       defect many steps, so the re-optimized drug is effective at
       every tolerance, including zero.
* `adaptive_reset`
    -- the point of re-optimizing after each mutation: once the drug
       has been re-optimized to the current mutant, its defect
       against the *next* mutant is exactly the next mutation's flip
       count. Past drift is erased; only the newest mutation counts,
       instead of the accumulated total.
* `resistantCertified_sound` / `resistantCertified_complete`
    -- a decidable certificate checker for a claimed resistant
       mutant is both sound and complete.

A web search (2026-12-16) found no Lean formalization of drug
resistance by target mutation, of a tolerance threshold for escape, or
of re-optimization against a mutant; neighbouring Lean work concerns
the genetic code and mutation as sequence editing, not resistance as a
drug-discovery step. That is a search result, not a proof of
non-existence. Resistance is a daily practical problem -- in
antibiotics, antivirals and targeted cancer therapy a single target
mutation can retire a drug, and successor compounds are designed
against the mutant -- and what is placed here is the proof-verified
discrete form of that cycle: escape, and re-optimization that resets
the accumulated drift.

Honest note: this is a formal prototype. Every position counts
equally, mutation flips bits independently, and fitness, selection
pressure and population dynamics are not modelled; real resistance is
usually one key residue, not a count of flips. What is proved
(Q.E.D.) is the correctness of the escape bounds and of
re-optimization *inside the model*. Judgement of the model itself is
left to the reader.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AIDrugDiscoveryResistance

/-! ## Defect, mutation, effectiveness -/

/-- The defect of a drug fingerprint against a target profile: the
    number of positions where they disagree, plus the length
    difference. (Same definition as in `AIDrugDiscoveryDescent`.) -/
def mismatch : List Bool -> List Bool -> Nat
  | [], [] => 0
  | [], _ :: bs => bs.length + 1
  | _ :: as, [] => as.length + 1
  | a :: as, b :: bs => (if a = b then 0 else 1) + mismatch as bs

/-- A mutation applied to a target: positions where the mask is
    `true` flip, the rest stay. -/
def mutate : List Bool -> List Bool -> List Bool
  | [], _ => []
  | t :: ts, [] => t :: ts
  | t :: ts, m :: ms => (if m then !t else t) :: mutate ts ms

/-- The number of positions a mutation mask flips. -/
def flipCount : List Bool -> Nat
  | [] => 0
  | m :: ms => (if m then 1 else 0) + flipCount ms

/-- A drug is effective against a target at tolerance `threshold`
    when its defect does not exceed the tolerance. -/
def effective (drug target : List Bool) (threshold : Nat) : Prop :=
  mismatch drug target <= threshold

/-- A target is resistant to a drug at tolerance `threshold` when the
    defect exceeds the tolerance: the target has escaped. -/
def resistant (drug target : List Bool) (threshold : Nat) : Prop :=
  threshold < mismatch drug target

/-- Resistance and effectiveness are complementary. -/
theorem resistant_iff_not_effective {drug target : List Bool}
    {threshold : Nat} :
    resistant drug target threshold <-> ¬ effective drug target threshold := by
  unfold resistant effective
  omega

/-! ## The defect is a metric on equal-length profiles -/

/-- The defect is symmetric. -/
theorem mismatch_symm {a b : List Bool} (h : a.length = b.length) :
    mismatch a b = mismatch b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      by_cases hab : a = b
      · have e1 : mismatch (a :: as) (b :: bs) = mismatch as bs := by
          simp [mismatch, hab]
        have e2 : mismatch (b :: bs) (a :: as) = mismatch bs as := by
          simp [mismatch, hab.symm]
        rw [e1, e2, ih h']
      · have hba : ¬ b = a := fun hba => hab hba.symm
        have e1 : mismatch (a :: as) (b :: bs) = 1 + mismatch as bs := by
          simp [mismatch, hab]
        have e2 : mismatch (b :: bs) (a :: as) = 1 + mismatch bs as := by
          simp [mismatch, hba]
        rw [e1, e2, ih h']

/-- Triangle inequality for the defect: going through an intermediate
    profile never shortens the count of disagreements. -/
theorem mismatch_triangle {a b c : List Bool}
    (hab : a.length = b.length) (hbc : b.length = c.length) :
    mismatch a c <= mismatch a b + mismatch b c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil =>
      cases c with
      | nil => simp [mismatch]
      | cons c cs => simp at hbc
    | cons b bs => simp at hab
  | cons a as ih =>
    cases b with
    | nil => simp at hab
    | cons b bs =>
      cases c with
      | nil => simp at hbc
      | cons c cs =>
        have hab' : as.length = bs.length := by simpa using hab
        have hbc' : bs.length = cs.length := by simpa using hbc
        have ih' := ih hab' hbc'
        by_cases hac : a = c <;> by_cases hab2 : a = b <;>
          by_cases hbc2 : b = c <;>
          simp [mismatch, hac, hab2, hbc2] <;> omega

/-- A profile has zero defect against an equal-length profile only
    when the two are the same profile. -/
theorem mismatch_eq_zero {a b : List Bool} (h : a.length = b.length)
    (h0 : mismatch a b = 0) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      by_cases hab : a = b
      · have hm : mismatch as bs = 0 := by
          have e : mismatch (a :: as) (b :: bs) = mismatch as bs := by
            simp [mismatch, hab]
          rw [e] at h0
          exact h0
        simp [hab, ih h' hm]
      · exfalso
        have e : mismatch (a :: as) (b :: bs) = 1 + mismatch as bs := by
          simp [mismatch, hab]
        rw [e] at h0
        omega

/-- A profile has zero defect against itself. -/
theorem mismatch_self (a : List Bool) : mismatch a a = 0 := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [mismatch, ih]

/-! ## Mutation moves the target by exactly its flip count -/

/-- Mutation preserves the target's length. -/
theorem mutate_length (target mask : List Bool) :
    (mutate target mask).length = target.length := by
  induction target generalizing mask with
  | nil => rfl
  | cons t ts ih =>
    cases mask with
    | nil => rfl
    | cons m ms => simp [mutate, ih ms]

/-- The defect between a target and its mutant is exactly the number
    of flipped positions. -/
theorem mismatch_target_mutate {target mask : List Bool}
    (h : mask.length = target.length) :
    mismatch target (mutate target mask) = flipCount mask := by
  induction target generalizing mask with
  | nil =>
    cases mask with
    | nil => rfl
    | cons m ms => simp at h
  | cons t ts ih =>
    cases mask with
    | nil => simp at h
    | cons m ms =>
      have h' : ms.length = ts.length := by simpa using h
      cases t <;> cases m <;>
        simp [mutate, mismatch, flipCount, ih h']

/-! ## Breadth, and the engine of resistance -/

/-- Breadth bound: a drug's defect against a mutant is at most its
    defect against the wild type plus the flip count. -/
theorem defect_mutant_le {drug target mask : List Bool}
    (hdrug : drug.length = target.length)
    (hmask : mask.length = target.length) :
    mismatch drug (mutate target mask)
      <= mismatch drug target + flipCount mask := by
  have h1 := mismatch_triangle hdrug (a := drug) (b := target)
    (c := mutate target mask) (by rw [mutate_length])
  rw [mismatch_target_mutate hmask] at h1
  exact h1

/-- A drug with slack stays effective: if its wild-type defect plus
    the flip count fits in the tolerance, it is effective against the
    mutant. -/
theorem effective_of_close_variant {drug target mask : List Bool}
    {threshold : Nat}
    (hdrug : drug.length = target.length)
    (hmask : mask.length = target.length)
    (h : mismatch drug target + flipCount mask <= threshold) :
    effective drug (mutate target mask) threshold :=
  Nat.le_trans (defect_mutant_le hdrug hmask) h

/-- The engine of resistance: if the flip count exceeds the tolerance
    plus the drug's wild-type defect, the mutant is resistant to that
    drug. No choice of drug with that wild-type defect can help; the
    target has moved further than the tolerance allows. -/
theorem resistant_of_many_flips {drug target mask : List Bool}
    {threshold : Nat}
    (hdrug : drug.length = target.length)
    (hmask : mask.length = target.length)
    (h : threshold + mismatch drug target < flipCount mask) :
    resistant drug (mutate target mask) threshold := by
  have htri := mismatch_triangle (a := target) (b := drug)
    (c := mutate target mask) hdrug.symm (by rw [mutate_length, hdrug])
  rw [mismatch_target_mutate hmask, mismatch_symm hdrug.symm] at htri
  unfold resistant
  omega

/-- A drug that fitted the wild type perfectly is escaped by any
    mutation flipping more positions than the tolerance. -/
theorem resistant_of_perfect_of_many_flips {target mask : List Bool}
    {threshold : Nat}
    (hmask : mask.length = target.length)
    (h : threshold < flipCount mask) :
    resistant target (mutate target mask) threshold := by
  exact resistant_of_many_flips rfl hmask (by rw [mismatch_self]; omega)

/-! ## Drift under a sequence of mutations -/

/-- A target evolving under a sequence of mutation masks, one
    generation at a time. -/
def evolve (target : List Bool) : List (List Bool) -> List Bool
  | [] => target
  | mask :: masks => evolve (mutate target mask) masks

/-- The total number of flips over a sequence of mutations. -/
def totalFlips : List (List Bool) -> Nat
  | [] => 0
  | mask :: masks => flipCount mask + totalFlips masks

/-- Evolution preserves the target's length. -/
theorem evolve_length (target : List Bool) (masks : List (List Bool)) :
    (evolve target masks).length = target.length := by
  induction masks generalizing target with
  | nil => rfl
  | cons mask masks ih =>
    have e : evolve target (mask :: masks)
        = evolve (mutate target mask) masks := rfl
    rw [e, ih, mutate_length]

/-- Drift accumulates at most additively: after a sequence of
    mutations, the evolved target's defect from the wild type is at
    most the total flip count. -/
theorem mismatch_evolve_le :
    ∀ (masks : List (List Bool)) (target : List Bool),
      (∀ mask, mask ∈ masks -> mask.length = target.length) ->
      mismatch target (evolve target masks) <= totalFlips masks := by
  intro masks
  induction masks with
  | nil =>
    intro target _
    simp [evolve, totalFlips, mismatch_self]
  | cons mask masks ih =>
    intro target hlen
    have hmask : mask.length = target.length :=
      hlen mask List.mem_cons_self
    have hrest : ∀ m, m ∈ masks -> m.length = (mutate target mask).length := by
      intro m hm
      rw [mutate_length]
      exact hlen m (List.mem_cons_of_mem mask hm)
    have htri := mismatch_triangle (a := target) (b := mutate target mask)
      (c := evolve (mutate target mask) masks)
      (by rw [mutate_length]) (by rw [evolve_length])
    rw [mismatch_target_mutate hmask] at htri
    have ih' := ih (mutate target mask) hrest
    have e : evolve target (mask :: masks)
        = evolve (mutate target mask) masks := rfl
    rw [e]
    unfold totalFlips
    omega

/-! ## Re-optimization against the mutant -/

/-- One repair step toward a target: fix the first disagreeing
    position. (The `improve` step of `AIDrugDiscoveryDescent`.) -/
def improve : List Bool -> List Bool -> List Bool
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => if a = b then a :: improve as bs else b :: as

/-- Re-optimization by descent, with `fuel` as the step budget. -/
def optimize : Nat -> List Bool -> List Bool -> List Bool
  | 0, f, _ => f
  | fuel + 1, f, t =>
      if mismatch f t = 0 then f else optimize fuel (improve f t) t

/-- Re-optimize a drug against a (mutant) target, with the initial
    defect as the step budget. -/
def reoptimize (drug target : List Bool) : List Bool :=
  optimize (mismatch drug target) drug target

theorem improve_length {f t : List Bool} (h : f.length = t.length) :
    (improve f t).length = f.length := by
  induction f generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases t with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      by_cases hab : a = b
      · simp [improve, hab, ih h']
      · simp [improve, hab]

theorem mismatch_improve_lt {f t : List Bool} (h : f.length = t.length)
    (hne : mismatch f t ≠ 0) :
    mismatch (improve f t) t < mismatch f t := by
  induction f generalizing t with
  | nil =>
    cases t with
    | nil => simp [mismatch] at hne
    | cons b bs => simp at h
  | cons a as ih =>
    cases t with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      by_cases hab : a = b
      · have hne' : mismatch as bs ≠ 0 := by
          have e : mismatch (a :: as) (b :: bs) = mismatch as bs := by
            simp [mismatch, hab]
          rw [e] at hne
          exact hne
        have ih' := ih h' hne'
        have e1 : improve (a :: as) (b :: bs) = a :: improve as bs := by
          simp [improve, hab]
        have e2 : mismatch (a :: improve as bs) (b :: bs)
            = mismatch (improve as bs) bs := by
          simp [mismatch, hab]
        have e3 : mismatch (a :: as) (b :: bs) = mismatch as bs := by
          simp [mismatch, hab]
        rw [e1, e2, e3]
        exact ih'
      · have e1 : improve (a :: as) (b :: bs) = b :: as := by
          simp [improve, hab]
        have e2 : mismatch (b :: as) (b :: bs) = mismatch as bs := by
          simp [mismatch]
        have e3 : mismatch (a :: as) (b :: bs) = 1 + mismatch as bs := by
          simp [mismatch, hab]
        rw [e1, e2, e3]
        omega

theorem optimize_length {fuel : Nat} {f t : List Bool}
    (h : f.length = t.length) :
    (optimize fuel f t).length = f.length := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    by_cases h0 : mismatch f t = 0
    · simp [optimize, h0]
    · have e : optimize (fuel + 1) f t = optimize fuel (improve f t) t := by
        simp [optimize, h0]
      rw [e, ih ((improve_length h).trans h)]
      exact improve_length h

theorem optimize_mismatch_aux {t : List Bool} :
    ∀ (fuel : Nat) {f : List Bool}, f.length = t.length ->
      mismatch f t <= fuel -> mismatch (optimize fuel f t) t = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro f h hle
    have h0 : mismatch f t = 0 := Nat.eq_zero_of_le_zero hle
    simp [optimize, h0]
  | succ fuel ih =>
    intro f h hle
    by_cases h0 : mismatch f t = 0
    · simp [optimize, h0]
    · have e : optimize (fuel + 1) f t = optimize fuel (improve f t) t := by
        simp [optimize, h0]
      have hlt : mismatch (improve f t) t < mismatch f t :=
        mismatch_improve_lt h h0
      rw [e]
      exact ih ((improve_length h).trans h) (by omega)

/-- Re-optimization reaches the mutant profile itself, within a
    budget of the initial defect many steps. -/
theorem reoptimize_eq_mutant {drug target : List Bool}
    (h : drug.length = target.length) :
    reoptimize drug target = target := by
  unfold reoptimize
  have hlen : (optimize (mismatch drug target) drug target).length
      = target.length := by
    rw [optimize_length h, h]
  exact mismatch_eq_zero hlen
    (optimize_mismatch_aux (mismatch drug target) h (Nat.le_refl _))

/-- The re-optimized drug is effective against the mutant at every
    tolerance, including zero. -/
theorem reoptimize_effective {drug target : List Bool} {threshold : Nat}
    (h : drug.length = target.length) :
    effective (reoptimize drug target) target threshold := by
  rw [reoptimize_eq_mutant h]
  unfold effective
  rw [mismatch_self]
  exact Nat.zero_le _

/-- The point of re-optimizing after each mutation: once the drug has
    been re-optimized to the current mutant, its defect against the
    next mutant is exactly the next mutation's flip count. Past drift
    is erased; only the newest mutation counts. -/
theorem adaptive_reset {drug target mask : List Bool}
    (hdrug : drug.length = target.length)
    (hmask : mask.length = target.length) :
    mismatch (reoptimize drug target) (mutate target mask)
      = flipCount mask := by
  rw [reoptimize_eq_mutant hdrug]
  exact mismatch_target_mutate hmask

/-! ## A certificate checker for resistance -/

/-- Decidable checker: is this mutant certified resistant to the drug
    at this tolerance? -/
def resistantCertified (drug target : List Bool) (threshold : Nat) : Bool :=
  decide (threshold < mismatch drug target)

/-- The checker is sound: a certified mutant really is resistant. -/
theorem resistantCertified_sound {drug target : List Bool}
    {threshold : Nat}
    (h : resistantCertified drug target threshold = true) :
    resistant drug target threshold := by
  unfold resistant
  exact of_decide_eq_true h

/-- The checker is complete: a resistant mutant is certified. -/
theorem resistantCertified_complete {drug target : List Bool}
    {threshold : Nat}
    (h : resistant drug target threshold) :
    resistantCertified drug target threshold = true := by
  unfold resistant at h
  exact decide_eq_true h

/-! ## A concrete escape and recovery

Wild type `[true, false, true, false]`, a drug that fits it exactly,
tolerance 1. A mutation flipping the first two positions escapes the
drug (defect 2 > 1); re-optimization recovers the mutant exactly, and
the next single flip then costs defect exactly 1, inside tolerance. -/

example :
    resistant [true, false, true, false]
      (mutate [true, false, true, false] [true, true, false, false]) 1 := by
  unfold resistant
  decide

example :
    reoptimize [true, false, true, false]
        (mutate [true, false, true, false] [true, true, false, false])
      = [false, true, true, false] := by
  decide

example :
    effective
      (reoptimize [true, false, true, false]
        (mutate [true, false, true, false] [true, true, false, false]))
      (mutate (mutate [true, false, true, false] [true, true, false, false])
        [false, false, true, false]) 1 := by
  unfold effective
  decide

#print axioms mismatch_target_mutate
#print axioms defect_mutant_le
#print axioms resistant_of_many_flips
#print axioms mismatch_evolve_le
#print axioms reoptimize_eq_mutant
#print axioms adaptive_reset
#print axioms resistantCertified_sound

end AIDrugDiscoveryResistance
