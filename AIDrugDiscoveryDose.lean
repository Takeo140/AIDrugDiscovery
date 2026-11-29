/-!
# AI Drug Discovery: Dose–Response and the Therapeutic Window

A fifth part of the proof-verified AI drug discovery line in this
repository. `AIDrugDiscovery` screens a library, `AIDrugDiscoveryExt`
adds selectivity and certificates, `AIDrugDiscoveryDescent` optimizes a
single lead, and `AIDrugDiscoveryCombo` combines two compounds. This
file covers the next step of a discovery pipeline: **dose–response** —
how the effect and the toxicity of a compound grow with the dose — and
the **therapeutic window** and **therapeutic index** that follow from it.

The model is deliberately abstract and discrete (doses are natural
numbers, as in the earlier files):

* A **graded response** `graded emax slope d = min emax (slope * d)`
  grows linearly with the dose and saturates at `emax`. Its
  monotonicity and its saturation are proved.
* A **quantal response** counts, in a population of subjects, how many
  respond at a dose and how many show toxicity. Each subject has an
  individual minimum effective dose (`effThresh`) and minimum toxic
  dose (`toxThresh`); both counts are monotone in the dose.
* **ED50** is the least dose at which at least half the population
  responds; **TD50** is the least dose at which at least half shows
  toxicity. Both are computed by a bounded first-dose search
  (`firstFrom`, via `halfDose`) and their least-dose properties are
  proved.
* The **therapeutic window** is the set of doses that are effective for
  at least half the population while toxic for fewer than half. It is
  non-empty exactly when ED50 < TD50, and then ED50 itself lies in it.
* The **therapeutic index** `TI = TD50 / ED50` is at least 1 whenever
  the window is non-empty (and ED50 > 0).

Machine-checked properties (no `sorry` anywhere):

* `graded_mono` / `graded_le_emax` / `graded_attained`
    — the graded response is monotone, bounded by `emax`, and reaches
      `emax` when the slope is at least 1.
* `responders_mono` / `toxicCases_mono`
    — both quantal curves are monotone in the dose.
* `ed50_spec` / `ed50_min` / `td50_spec` / `td50_min`
    — ED50 and TD50 are the least doses reaching the half-population
      mark for effect and for toxicity.
* `window_of_lt` / `window_exists`
    — ED50 < TD50 gives a dose in the therapeutic window.
* `window_bounds`
    — every dose in the window lies between ED50 and TD50.
* `therapeuticIndex_ge_one`
    — a non-empty window (with ED50 > 0) means TI ≥ 1.

Nearby prior work: Chuyao Gong, "A single discriminant partitions
non-monotonic dose-response into two exhaustive regimes" (Zenodo record
20576492), formalizes in Lean 4 a classification of *non-monotonic*
dose-response curves (substrate inhibition, hormesis, and others) by a
discriminant. That work does not define ED50 / TD50, the therapeutic
window, or the therapeutic index, and its curves are non-monotonic by
design. This file covers the complementary, monotone side: ED50 / TD50
as least doses, the window, and the index. A web search (2026-11-30)
found no Lean formalization of ED50, TD50, the therapeutic window, or
the therapeutic index; that is a search result, not a proof of
non-existence.

Honest note: this is a formal prototype. Doses are natural numbers, the
graded curve is a saturating line rather than a Hill curve (real powers
are out of reach in core Lean without imports), and the quantal curves
count subjects rather than modelling pharmacokinetics. What is proved
(Q.E.D.) is the correctness of the dose–response rules *inside the
model*. Judgement of the model itself is left to the reader.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AIDrugDiscoveryDose

/-! ## A bounded first-dose search -/

/-- The first dose `d` in `[lo, lo + n]` with `p d = true`, or
    `lo + n + 1` if there is none. -/
def firstFrom (p : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => if p lo then lo else lo + 1
  | n + 1 => if p lo then lo else firstFrom p (lo + 1) n

/-- If the predicate holds at some dose `d` above `lo`, the search
    never returns a dose above `d`. -/
theorem firstFrom_le {p : Nat → Bool} {lo d : Nat} (hd : p d = true) (hlo : lo ≤ d) :
    ∀ n : Nat, firstFrom p lo n ≤ d := by
  intro n
  induction n generalizing lo with
  | zero =>
    simp only [firstFrom]
    by_cases hp : p lo = true
    · rw [ite_eq_left hp]; exact hlo
    · rw [ite_eq_right hp]
      have hne : d ≠ lo := by
        intro h; rw [h] at hd; exact hp hd
      omega
  | succ n ih =>
    simp only [firstFrom]
    by_cases hp : p lo = true
    · rw [ite_eq_left hp]; exact hlo
    · rw [ite_eq_right hp]
      have hne : d ≠ lo := by
        intro h; rw [h] at hd; exact hp hd
      have h1 : lo + 1 ≤ d := by omega
      exact ih h1

/-- If the predicate holds at some dose `d` in `[lo, lo + n]`, the
    search finds a dose where it holds, within the same range. -/
theorem firstFrom_spec {p : Nat → Bool} {lo d : Nat} (hd : p d = true)
    (hlo : lo ≤ d) : ∀ n : Nat, d ≤ lo + n →
      p (firstFrom p lo n) = true ∧ firstFrom p lo n ≤ lo + n := by
  intro n
  induction n generalizing lo with
  | zero =>
    intro hle
    simp only [firstFrom]
    have hd0 : d = lo := by omega
    rw [hd0] at hd
    rw [ite_eq_left hd]
    exact ⟨hd, by omega⟩
  | succ n ih =>
    intro hle
    simp only [firstFrom]
    by_cases hp : p lo = true
    · rw [ite_eq_left hp]
      exact ⟨hp, by omega⟩
    · rw [ite_eq_right hp]
      have hne : d ≠ lo := by
        intro h; rw [h] at hd; exact hp hd
      have h1 : lo + 1 ≤ d := by omega
      have h2 : d ≤ lo + 1 + n := by omega
      have hih := ih h1 h2
      refine ⟨hih.1, ?_⟩
      omega

/-! ## The half-population dose -/

/-- The least dose at which a count `count` reaches at least half of
    `n`, searched over doses `0` to `bound`. -/
def halfDose (n : Nat) (count : Nat → Nat) (bound : Nat) : Nat :=
  firstFrom (fun d => decide (n ≤ 2 * count d)) 0 bound

/-- The half-population dose really reaches the half mark. -/
theorem halfDose_spec {n : Nat} {count : Nat → Nat} {bound : Nat}
    (h : n ≤ 2 * count bound) : n ≤ 2 * count (halfDose n count bound) := by
  have hwit : decide (n ≤ 2 * count bound) = true := by
    rw [decide_eq_true_eq]; exact h
  have hspec := (firstFrom_spec (p := fun d => decide (n ≤ 2 * count d))
    hwit (Nat.zero_le bound) bound (by omega)).1
  exact of_decide_eq_true hspec

/-- The half-population dose is within the searched range. -/
theorem halfDose_le {n : Nat} {count : Nat → Nat} {bound : Nat}
    (h : n ≤ 2 * count bound) : halfDose n count bound ≤ bound := by
  have hwit : decide (n ≤ 2 * count bound) = true := by
    rw [decide_eq_true_eq]; exact h
  have h2 := (firstFrom_spec (p := fun d => decide (n ≤ 2 * count d))
    hwit (Nat.zero_le bound) bound (by omega)).2
  rw [Nat.zero_add] at h2
  exact h2

/-- No smaller dose reaches the half mark. -/
theorem halfDose_min {n : Nat} {count : Nat → Nat} {bound : Nat} {d : Nat}
    (hd : d < halfDose n count bound) : ¬ (n ≤ 2 * count d) := by
  intro hle
  have hwit : decide (n ≤ 2 * count d) = true := by
    rw [decide_eq_true_eq]; exact hle
  have hle2 : halfDose n count bound ≤ d :=
    firstFrom_le (p := fun d => decide (n ≤ 2 * count d))
      hwit (Nat.zero_le d) bound
  omega

/-- Any dose reaching the half mark is at least the half-population dose. -/
theorem halfDose_le_of {n : Nat} {count : Nat → Nat} {bound : Nat} {d : Nat}
    (h : n ≤ 2 * count d) : halfDose n count bound ≤ d := by
  have hwit : decide (n ≤ 2 * count d) = true := by
    rw [decide_eq_true_eq]; exact h
  exact firstFrom_le (p := fun d => decide (n ≤ 2 * count d))
    hwit (Nat.zero_le d) bound

/-! ## The graded (Emax-type) response -/

/-- Graded response: the effect grows linearly with the dose and
    saturates at `emax`. -/
def graded (emax slope : Nat) (d : Nat) : Nat := min emax (slope * d)

/-- The graded response is monotone in the dose. -/
theorem graded_mono {emax slope d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    graded emax slope d₁ ≤ graded emax slope d₂ := by
  have hmul : slope * d₁ ≤ slope * d₂ := Nat.mul_le_mul_left slope h
  simp only [graded]
  omega

/-- The graded response never exceeds `emax`. -/
theorem graded_le_emax (emax slope d : Nat) : graded emax slope d ≤ emax := by
  simp only [graded]
  omega

/-- Once the dose is high enough, the graded response equals `emax`. -/
theorem graded_eq_emax {emax slope d : Nat} (h : emax ≤ slope * d) :
    graded emax slope d = emax := by
  simp only [graded]
  omega

/-- With slope at least 1, the graded response reaches `emax` by dose
    `emax` at the latest. -/
theorem graded_attained {emax slope : Nat} (h : 1 ≤ slope) :
    graded emax slope emax = emax := by
  apply graded_eq_emax
  calc emax = 1 * emax := (Nat.one_mul emax).symm
    _ ≤ slope * emax := Nat.mul_le_mul_right emax h

/-! ## The quantal response: counting subjects -/

/-- A subject in a dose–response population: the least dose that is
    effective for them and the least dose that is toxic for them. -/
structure Subject where
  effThresh : Nat
  toxThresh : Nat
deriving DecidableEq, Repr

/-- The number of subjects who respond at dose `d`: those whose
    minimum effective dose is at most `d`. -/
def responders : List Subject → Nat → Nat
  | [], _ => 0
  | s :: ss, d => (if s.effThresh ≤ d then 1 else 0) + responders ss d

/-- The number of subjects who show toxicity at dose `d`. -/
def toxicCases : List Subject → Nat → Nat
  | [], _ => 0
  | s :: ss, d => (if s.toxThresh ≤ d then 1 else 0) + toxicCases ss d

/-- The response curve is monotone in the dose. -/
theorem responders_mono {pop : List Subject} {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    responders pop d₁ ≤ responders pop d₂ := by
  induction pop with
  | nil => simp [responders]
  | cons s ss ih =>
    simp only [responders]
    by_cases h1 : s.effThresh ≤ d₁
    · have h2 : s.effThresh ≤ d₂ := Nat.le_trans h1 h
      rw [ite_eq_left h1, ite_eq_left h2]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : s.effThresh ≤ d₂
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]; omega

/-- The toxicity curve is monotone in the dose. -/
theorem toxicCases_mono {pop : List Subject} {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    toxicCases pop d₁ ≤ toxicCases pop d₂ := by
  induction pop with
  | nil => simp [toxicCases]
  | cons s ss ih =>
    simp only [toxicCases]
    by_cases h1 : s.toxThresh ≤ d₁
    · have h2 : s.toxThresh ≤ d₂ := Nat.le_trans h1 h
      rw [ite_eq_left h1, ite_eq_left h2]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : s.toxThresh ≤ d₂
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]; omega

/-- The largest minimum effective dose in the population. -/
def effMax : List Subject → Nat
  | [] => 0
  | s :: ss => max s.effThresh (effMax ss)

/-- The largest minimum toxic dose in the population. -/
def toxMax : List Subject → Nat
  | [] => 0
  | s :: ss => max s.toxThresh (toxMax ss)

theorem mem_effThresh_le_effMax {s : Subject} {pop : List Subject}
    (h : s ∈ pop) : s.effThresh ≤ effMax pop := by
  induction pop with
  | nil => cases h
  | cons x xs ih =>
    simp only [effMax]
    rcases List.mem_cons.mp h with h1 | h'
    · rw [h1]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem mem_toxThresh_le_toxMax {s : Subject} {pop : List Subject}
    (h : s ∈ pop) : s.toxThresh ≤ toxMax pop := by
  induction pop with
  | nil => cases h
  | cons x xs ih =>
    simp only [toxMax]
    rcases List.mem_cons.mp h with h1 | h'
    · rw [h1]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- If every subject responds by dose `d`, the response count is the
    whole population. -/
theorem responders_eq_length_of_le {pop : List Subject} {d : Nat}
    (h : ∀ s ∈ pop, s.effThresh ≤ d) : responders pop d = pop.length := by
  induction pop with
  | nil => rfl
  | cons s ss ih =>
    have hs : s.effThresh ≤ d := h s List.mem_cons_self
    have ih' : responders ss d = ss.length :=
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [responders, List.length_cons]
    rw [ite_eq_left hs, ih']
    omega

/-- If every subject shows toxicity by dose `d`, the toxicity count is
    the whole population. -/
theorem toxicCases_eq_length_of_le {pop : List Subject} {d : Nat}
    (h : ∀ s ∈ pop, s.toxThresh ≤ d) : toxicCases pop d = pop.length := by
  induction pop with
  | nil => rfl
  | cons s ss ih =>
    have hs : s.toxThresh ≤ d := h s List.mem_cons_self
    have ih' : toxicCases ss d = ss.length :=
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [toxicCases, List.length_cons]
    rw [ite_eq_left hs, ih']
    omega

/-- At the largest minimum effective dose, everyone responds. -/
theorem responders_at_effMax (pop : List Subject) :
    responders pop (effMax pop) = pop.length :=
  responders_eq_length_of_le (fun _s hs => mem_effThresh_le_effMax hs)

/-- At the largest minimum toxic dose, everyone shows toxicity. -/
theorem toxicCases_at_toxMax (pop : List Subject) :
    toxicCases pop (toxMax pop) = pop.length :=
  toxicCases_eq_length_of_le (fun _s hs => mem_toxThresh_le_toxMax hs)

/-! ## ED50 and TD50 -/

/-- ED50: the least dose at which at least half the population responds. -/
def ed50 (pop : List Subject) : Nat :=
  halfDose pop.length (responders pop) (effMax pop)

/-- TD50: the least dose at which at least half the population shows
    toxicity. -/
def td50 (pop : List Subject) : Nat :=
  halfDose pop.length (toxicCases pop) (toxMax pop)

/-- At ED50, at least half the population responds. -/
theorem ed50_spec (pop : List Subject) :
    pop.length ≤ 2 * responders pop (ed50 pop) := by
  have h : pop.length ≤ 2 * responders pop (effMax pop) := by
    rw [responders_at_effMax]; omega
  exact halfDose_spec h

/-- At TD50, at least half the population shows toxicity. -/
theorem td50_spec (pop : List Subject) :
    pop.length ≤ 2 * toxicCases pop (td50 pop) := by
  have h : pop.length ≤ 2 * toxicCases pop (toxMax pop) := by
    rw [toxicCases_at_toxMax]; omega
  exact halfDose_spec h

/-- ED50 is within the searched range. -/
theorem ed50_le (pop : List Subject) : ed50 pop ≤ effMax pop := by
  have h : pop.length ≤ 2 * responders pop (effMax pop) := by
    rw [responders_at_effMax]; omega
  exact halfDose_le h

/-- TD50 is within the searched range. -/
theorem td50_le (pop : List Subject) : td50 pop ≤ toxMax pop := by
  have h : pop.length ≤ 2 * toxicCases pop (toxMax pop) := by
    rw [toxicCases_at_toxMax]; omega
  exact halfDose_le h

/-- No dose below ED50 reaches the half-population mark for effect. -/
theorem ed50_min {pop : List Subject} {d : Nat} (hd : d < ed50 pop) :
    ¬ (pop.length ≤ 2 * responders pop d) :=
  halfDose_min hd

/-- No dose below TD50 reaches the half-population mark for toxicity. -/
theorem td50_min {pop : List Subject} {d : Nat} (hd : d < td50 pop) :
    ¬ (pop.length ≤ 2 * toxicCases pop d) :=
  halfDose_min hd

/-- Any dose effective for at least half the population is at least ED50. -/
theorem ed50_le_of {pop : List Subject} {d : Nat}
    (h : pop.length ≤ 2 * responders pop d) : ed50 pop ≤ d :=
  halfDose_le_of h

/-! ## The therapeutic window and the therapeutic index -/

/-- A dose is in the therapeutic window when at least half the
    population responds and fewer than half show toxicity. -/
def inWindow (pop : List Subject) (d : Nat) : Prop :=
  pop.length ≤ 2 * responders pop d ∧ 2 * toxicCases pop d < pop.length

/-- If ED50 < TD50, then ED50 itself lies in the therapeutic window. -/
theorem window_of_lt {pop : List Subject} (h : ed50 pop < td50 pop) :
    inWindow pop (ed50 pop) := by
  refine ⟨ed50_spec pop, ?_⟩
  have hnot := td50_min h
  omega

/-- If ED50 < TD50, the therapeutic window is non-empty. -/
theorem window_exists {pop : List Subject} (h : ed50 pop < td50 pop) :
    ∃ d, inWindow pop d :=
  ⟨ed50 pop, window_of_lt h⟩

/-- Every dose in the window lies between ED50 and TD50. -/
theorem window_bounds {pop : List Subject} {d : Nat} (h : inWindow pop d) :
    ed50 pop ≤ d ∧ d < td50 pop := by
  obtain ⟨heff, htox⟩ := h
  refine ⟨ed50_le_of heff, ?_⟩
  by_cases hlt : d < td50 pop
  · exact hlt
  · exfalso
    have hge : td50 pop ≤ d := by omega
    have hmono := toxicCases_mono (pop := pop) hge
    have hspec := td50_spec pop
    omega

/-- Therapeutic index: TD50 / ED50. -/
def therapeuticIndex (pop : List Subject) : Nat := td50 pop / ed50 pop

/-- A non-empty window (with ED50 > 0) means the therapeutic index is
    at least 1: the toxic dose is at least the effective dose. -/
theorem therapeuticIndex_ge_one {pop : List Subject}
    (h0 : 0 < ed50 pop) (h : ed50 pop < td50 pop) :
    1 ≤ therapeuticIndex pop := by
  show 0 < td50 pop / ed50 pop
  exact Nat.div_pos (Nat.le_of_lt h) h0

/-! ## A worked example

Four subjects. Minimum effective doses 1, 2, 3, 4; minimum toxic
doses 3, 4, 5, 6. Then ED50 = 2, TD50 = 4, the therapeutic index is 2,
and doses 2 and 3 lie in the therapeutic window. -/

/-- Toy population of four subjects. -/
def demoPop : List Subject :=
  [⟨1, 3⟩, ⟨2, 4⟩, ⟨3, 5⟩, ⟨4, 6⟩]

/-- At dose 2, two of the four subjects respond. -/
example : responders demoPop 2 = 2 := by decide

/-- At dose 1, only one subject responds — not yet half. -/
example : responders demoPop 1 = 1 := by decide

/-- At dose 2, nobody shows toxicity yet. -/
example : toxicCases demoPop 2 = 0 := by decide

/-- At dose 4, two of the four subjects show toxicity. -/
example : toxicCases demoPop 4 = 2 := by decide

/-- ED50 is 2. -/
example : ed50 demoPop = 2 := by decide

/-- TD50 is 4. -/
example : td50 demoPop = 4 := by decide

/-- The therapeutic index is 4 / 2 = 2. -/
example : therapeuticIndex demoPop = 2 := by decide

/-- Dose 2 is in the therapeutic window. -/
example : inWindow demoPop 2 := ⟨by decide, by decide⟩

/-- Dose 1 is not: fewer than half respond. -/
example : ¬ inWindow demoPop 1 := by
  intro h
  obtain ⟨h1, -⟩ := h
  have hl : demoPop.length = 4 := by decide
  have hr : responders demoPop 1 = 1 := by decide
  omega

/-- The graded response grows with the dose and saturates at `emax`. -/
example : graded 100 30 2 = 60 := by decide

example : graded 100 30 4 = 100 := by decide

end AIDrugDiscoveryDose

/-! ## Axiom check

The main theorems must depend only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — in particular,
no `sorryAx`. -/

#print axioms AIDrugDiscoveryDose.graded_mono
#print axioms AIDrugDiscoveryDose.graded_attained
#print axioms AIDrugDiscoveryDose.responders_mono
#print axioms AIDrugDiscoveryDose.toxicCases_mono
#print axioms AIDrugDiscoveryDose.ed50_spec
#print axioms AIDrugDiscoveryDose.ed50_min
#print axioms AIDrugDiscoveryDose.td50_spec
#print axioms AIDrugDiscoveryDose.td50_min
#print axioms AIDrugDiscoveryDose.window_of_lt
#print axioms AIDrugDiscoveryDose.window_exists
#print axioms AIDrugDiscoveryDose.window_bounds
#print axioms AIDrugDiscoveryDose.therapeuticIndex_ge_one
