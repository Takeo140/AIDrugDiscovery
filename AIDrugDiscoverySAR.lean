/-!
# AI Drug Discovery: Structure--Activity Relationships and Additivity

A ninth part of the proof-verified AI drug discovery line in this
repository. `AIDrugDiscovery` screens a library, `AIDrugDiscoveryExt`
adds selectivity and certificates, `AIDrugDiscoveryDescent` optimizes a
single lead, `AIDrugDiscoveryCombo` combines two compounds,
`AIDrugDiscoveryDose` covers dose-response and the therapeutic window,
`AIDrugDiscoveryHalfLife` covers pharmacokinetics,
`AIDrugDiscoveryResistance` covers target mutation and re-optimization,
and `AIDrugDiscoveryADMET` covers drug-likeness triage. This file covers
the reasoning step that connects screening to optimization: the
**structure--activity relationship (SAR)** -- how a structural change
moves biological activity, and when what was learned from one compound
may be carried over to another.

The working tool of SAR is the **matched molecular pair**: two compounds
differing by one well-defined structural change, whose activity
difference is read as the effect of that change. The question every
medicinal chemist asks of such a pair is whether the effect transfers:
does the same substitution help (or hurt) by the same amount on a
different scaffold context? Two substitutions at two positions give
four compounds -- the **matched-pair square**

```
        y            y'
  x     f x y        f x y'
  x'    f x' y       f x' y'
```

and the **additivity residual**

  `residual = f x' y' - f x' y - f x y' + f x y`

measures exactly the failure of transfer: it is the effect of the
`x -> x'` change in context `y'` minus its effect in context `y` (and
symmetrically for `y -> y'`). The classical additive model behind
Free--Wilson and Hansch-style QSAR says activity decomposes as a sum of
per-position contributions, `f x y = u x + v y`. This file proves, in
core Lean, that the two views are the same statement, and what follows
from approximate versions of it.

Machine-checked properties (no `sorry` anywhere):

* `residual_eq_deltaX_sub` / `residual_eq_zero_iff_deltaX_eq`
    -- the residual is the change in a substitution's effect between
       contexts; it vanishes exactly when the effect is the same in
       both contexts. Transferability is residual zero, by definition
       made theorem.
* `additive_iff_contextFree`
    -- the characterization theorem. Activity is a sum of
       per-position contributions (`f x y = u x + v y`, the
       Free--Wilson form) if and only if every matched-pair square
       has residual zero. Neither direction is assumed: the
       contributions are constructed from one row and one column of
       the table.
* `predict_fourth_corner`
    -- under additivity the untested fourth corner of a square is
       determined by the other three: `f x' y' = f x' y + f x y' -
       f x y`. This is the prediction a chemist actually makes when
       combining two substitutions that each helped separately.
* `prediction_error_eq_residual` / `abs_prediction_error_le`
    -- without assuming additivity, the error of that prediction is
       exactly the residual, so a bound on non-additivity is a bound
       on prediction error, with no slack hidden anywhere.
* `transfer_improvement_of_margin`
    -- the usable form of a design rule. If a substitution improves
       activity by more than the non-additivity bound `e` in one
       context, it still improves activity in the other context.
       A margin larger than the interaction is what makes a rule
       transferable; a margin smaller than it is not.
* `sign_reversal_of_large_negative_residual`
    -- the failure mode, also as a theorem: if the residual is
       negative and larger in magnitude than a positive effect, the
       same substitution reverses sign in the other context -- the
       activity-cliff / strong-nonadditivity phenomenon, stated
       exactly instead of anecdotally.
* `global_optimum_of_coordinate_optima` /
  `coordinate_optimum_of_global`
    -- under additivity, optimizing each position separately gives
       the global optimum, and a global optimum is optimal at each
       position. Coordinate-wise lead optimization is justified
       exactly where additivity holds, and the file says so in both
       directions.
* `squaresWithin_sound` / `squaresWithin_complete`
    -- a decidable certificate checker: given a list of measured
       squares and a tolerance, it decides whether every square is
       additive within tolerance, soundly and completely. A SAR table
       can be audited by computation, and the audit means what it
       says.

A web search (2026-12-23) found no Lean formalization of
structure--activity relationships, matched molecular pairs, or the
additivity residual; SAR lives in medicinal-chemistry practice and in
cheminformatics toolkits as unproved code and convention. That is a
search result, not a proof of non-existence. The need is as wide as
lead optimization itself: essentially every optimization campaign reads
matched pairs and extrapolates substitution effects to new contexts,
and whether that extrapolation is licensed -- exactly, approximately,
or not at all -- is the residual arithmetic proved here.

Honest note: this is a formal prototype. Activity is an integer (read
it as pIC50 scaled by ten, so 80 is pIC50 8.0); real assays carry
measurement error, and real SAR is only approximately additive, with
genuine interactions the residual exists to expose. Two positions are
modelled; a real series varies more, though every pair of positions in
it forms squares of this shape. What is proved (Q.E.D.) is the
arithmetic of effects, residuals, prediction and transfer *inside the
model*. Judgement of the model itself is left to the reader.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AIDrugDiscoverySAR

/-! ## Activity, substitution effects, and the residual

A compound is a pair of choices: a substituent `x` at the first
position and `y` at the second. Activity `f x y` is an integer, read
as pIC50 scaled by ten. The types of the two positions are arbitrary:
the theorems are about the arithmetic of the table, not about any
particular chemistry. -/

variable {α β : Type}

/-- The effect of the substitution `x -> x'` in context `y`: the
    matched-pair activity difference. Positive means the substitution
    helps in that context. -/
def deltaX (f : α -> β -> Int) (x x' : α) (y : β) : Int :=
  f x' y - f x y

/-- The effect of the substitution `y -> y'` in context `x`. -/
def deltaY (f : α -> β -> Int) (x : α) (y y' : β) : Int :=
  f x y' - f x y

/-- The additivity residual of the matched-pair square with corners
    `(x, y)`, `(x', y)`, `(x, y')`, `(x', y')`: the double difference
    of the four activities. Zero is exact additivity on this square;
    nonzero is interaction between the two positions. -/
def residual (f : α -> β -> Int) (x x' : α) (y y' : β) : Int :=
  f x' y' - f x' y - f x y' + f x y

/-- Absolute value on integers, defined here because core Lean has no
    `|·|` notation without imports. -/
def absInt (a : Int) : Int :=
  if 0 <= a then a else -a

theorem absInt_le_iff {a e : Int} :
    absInt a <= e <-> -e <= a ∧ a <= e := by
  unfold absInt
  split <;> omega

theorem absInt_nonneg (a : Int) : 0 <= absInt a := by
  unfold absInt
  split <;> omega

theorem absInt_eq_zero_iff {a : Int} : absInt a = 0 <-> a = 0 := by
  unfold absInt
  split <;> omega

/-! ## The residual is the failure of transfer -/

/-- The residual is the effect of `x -> x'` in context `y'` minus its
    effect in context `y`. -/
theorem residual_eq_deltaX_sub (f : α -> β -> Int) (x x' : α)
    (y y' : β) :
    residual f x x' y y' = deltaX f x x' y' - deltaX f x x' y := by
  unfold residual deltaX
  omega

/-- Symmetrically, the residual is the effect of `y -> y'` in context
    `x'` minus its effect in context `x`. The two readings of
    interaction -- "the first substitution's effect depends on the
    second position" and vice versa -- are the same number. -/
theorem residual_eq_deltaY_sub (f : α -> β -> Int) (x x' : α)
    (y y' : β) :
    residual f x x' y y' = deltaY f x' y y' - deltaY f x y y' := by
  unfold residual deltaY
  omega

/-- Residual zero is exactly context-independence of the substitution
    effect: the matched pair teaches the same lesson in both
    contexts. -/
theorem residual_eq_zero_iff_deltaX_eq (f : α -> β -> Int) (x x' : α)
    (y y' : β) :
    residual f x x' y y' = 0 <-> deltaX f x x' y' = deltaX f x x' y := by
  rw [residual_eq_deltaX_sub]
  omega

/-- A substitution of a position by itself has no effect and no
    interaction. -/
theorem residual_self_left (f : α -> β -> Int) (x : α) (y y' : β) :
    residual f x x y y' = 0 := by
  unfold residual
  omega

theorem residual_self_right (f : α -> β -> Int) (x x' : α) (y : β) :
    residual f x x' y y = 0 := by
  unfold residual
  omega

/-- Reading the square from the opposite corner gives the same
    residual. -/
theorem residual_opposite_corner (f : α -> β -> Int) (x x' : α)
    (y y' : β) :
    residual f x' x y' y = residual f x x' y y' := by
  unfold residual
  omega

/-- Swapping one axis flips the sign: the residual is an oriented
    quantity, and its magnitude -- not its sign convention -- is the
    interaction. -/
theorem residual_swap_left (f : α -> β -> Int) (x x' : α) (y y' : β) :
    residual f x' x y y' = -residual f x x' y y' := by
  unfold residual
  omega

/-! ## Additivity: the Free--Wilson form and its characterization -/

/-- Activity is additive when it is a sum of per-position
    contributions: the Free--Wilson form of a SAR model. -/
def Additive (f : α -> β -> Int) : Prop :=
  ∃ u : α -> Int, ∃ v : β -> Int, ∀ x y, f x y = u x + v y

/-- Activity is context-free when every matched-pair square has
    residual zero: every substitution effect is the same in every
    context. -/
def ContextFree (f : α -> β -> Int) : Prop :=
  ∀ x x' y y', residual f x x' y y' = 0

/-- Under additivity every square has residual zero: contributions
    cancel in the double difference. -/
theorem contextFree_of_additive {f : α -> β -> Int}
    (h : Additive f) : ContextFree f := by
  obtain ⟨u, v, hf⟩ := h
  intro x x' y y'
  unfold residual
  rw [hf x' y', hf x' y, hf x y', hf x y]
  omega

/-- The characterization theorem: additivity and context-freedom are
    the same property. If every substitution effect transfers exactly
    between contexts, then activity decomposes into per-position
    contributions -- constructed here from one row and one column of
    the table through a base compound `(x0, y0)` -- and conversely.
    The Free--Wilson model is not an extra assumption on top of
    transferable matched pairs; it is exactly that assumption,
    restated. -/
theorem additive_iff_contextFree {f : α -> β -> Int} (x0 : α)
    (y0 : β) : Additive f <-> ContextFree f := by
  constructor
  · exact contextFree_of_additive
  · intro h
    refine ⟨fun x => f x y0, fun y => f x0 y - f x0 y0, ?_⟩
    intro x y
    have hr := h x0 x y0 y
    unfold residual at hr
    show f x y = f x y0 + (f x0 y - f x0 y0)
    omega

/-- Under context-freedom, a substitution effect measured in any one
    context is its effect in every context: one matched pair settles
    the question for the whole series. -/
theorem deltaX_context_independent {f : α -> β -> Int}
    (h : ContextFree f) (x x' : α) (y y' : β) :
    deltaX f x x' y' = deltaX f x x' y :=
  (residual_eq_zero_iff_deltaX_eq f x x' y y').mp (h x x' y y')

/-! ## Predicting the fourth corner -/

/-- The additive prediction of the untested combination from the three
    measured corners: start from `(x, y)`, add each substitution's
    effect. -/
def predict (f : α -> β -> Int) (x x' : α) (y y' : β) : Int :=
  f x' y + f x y' - f x y

/-- Under context-freedom the prediction is exact: combining two
    substitutions that each helped separately gives exactly the sum
    of their gains. -/
theorem predict_fourth_corner {f : α -> β -> Int}
    (h : ContextFree f) (x x' : α) (y y' : β) :
    f x' y' = predict f x x' y y' := by
  have hr := h x x' y y'
  unfold residual at hr
  unfold predict
  omega

/-- Without any assumption, the prediction error is exactly the
    residual. Non-additivity is not a vague caveat on the prediction;
    it is the error term, to the unit. -/
theorem prediction_error_eq_residual (f : α -> β -> Int) (x x' : α)
    (y y' : β) :
    f x' y' - predict f x x' y y' = residual f x x' y y' := by
  unfold predict residual
  omega

/-- A bound on non-additivity is a bound on prediction error: if the
    square is additive within `e`, the fourth corner is predicted
    within `e`. -/
theorem abs_prediction_error_le {f : α -> β -> Int} {e : Int}
    (x x' : α) (y y' : β)
    (h : absInt (residual f x x' y y') <= e) :
    absInt (f x' y' - predict f x x' y y') <= e := by
  rw [prediction_error_eq_residual]
  exact h

/-! ## Transfer with a margin, and its failure mode -/

/-- The usable design rule. If a substitution improves activity by
    more than the non-additivity bound `e` in context `y`, it still
    improves activity in context `y'`, however the interaction falls
    within its bound. Margin over interaction is what licenses
    carrying a matched-pair lesson to a new context. -/
theorem transfer_improvement_of_margin {f : α -> β -> Int} {e : Int}
    (x x' : α) (y y' : β)
    (hbound : absInt (residual f x x' y y') <= e)
    (hmargin : e < deltaX f x x' y) :
    0 < deltaX f x x' y' := by
  have hb := absInt_le_iff.mp hbound
  have hr := residual_eq_deltaX_sub f x x' y y'
  omega

/-- Quantitatively: the transferred effect is at least the original
    effect minus the non-additivity bound. -/
theorem deltaX_transfer_lower_bound {f : α -> β -> Int} {e : Int}
    (x x' : α) (y y' : β)
    (hbound : absInt (residual f x x' y y') <= e) :
    deltaX f x x' y - e <= deltaX f x x' y' := by
  have hb := absInt_le_iff.mp hbound
  have hr := residual_eq_deltaX_sub f x x' y y'
  omega

/-- The failure mode, stated exactly: a substitution that helps in
    context `y` hurts in context `y'` whenever the residual is
    negative and exceeds the original gain in magnitude. Strong
    non-additivity does not merely shrink a design rule; past this
    threshold it reverses it. -/
theorem sign_reversal_of_large_negative_residual
    {f : α -> β -> Int} (x x' : α) (y y' : β)
    (_hpos : 0 < deltaX f x x' y)
    (hrev : residual f x x' y y' < -deltaX f x x' y) :
    deltaX f x x' y' < 0 := by
  have hr := residual_eq_deltaX_sub f x x' y y'
  omega

/-! ## Coordinate-wise optimization under additivity -/

/-- If activity decomposes into per-position contributions and each
    chosen substituent maximizes its own contribution, the combination
    is the global optimum over the whole grid. Optimizing one
    position at a time -- the daily practice of lead optimization --
    is exactly justified where additivity holds. -/
theorem global_optimum_of_coordinate_optima {f : α -> β -> Int}
    {u : α -> Int} {v : β -> Int}
    (hf : ∀ x y, f x y = u x + v y) {xstar : α} {ystar : β}
    (hx : ∀ x, u x <= u xstar) (hy : ∀ y, v y <= v ystar) :
    ∀ x y, f x y <= f xstar ystar := by
  intro x y
  rw [hf x y, hf xstar ystar]
  have h1 := hx x
  have h2 := hy y
  omega

/-- Conversely, a global optimum is optimal at each position
    separately, for any additive decomposition: no single-position
    change from the optimum can gain, because each position's
    contribution is already maximal. (The decomposition is not
    unique -- a constant can move between `u` and `v` -- but this
    holds for every one of them.) -/
theorem coordinate_optimum_of_global {f : α -> β -> Int}
    {u : α -> Int} {v : β -> Int}
    (hf : ∀ x y, f x y = u x + v y) {xstar : α} {ystar : β}
    (hglob : ∀ x y, f x y <= f xstar ystar) :
    (∀ x, u x <= u xstar) ∧ (∀ y, v y <= v ystar) := by
  constructor
  · intro x
    have h := hglob x ystar
    rw [hf x ystar, hf xstar ystar] at h
    omega
  · intro y
    have h := hglob xstar y
    rw [hf xstar y, hf xstar ystar] at h
    omega

/-- Under additivity, improving one position's contribution improves
    the compound in every context: there are no surprises waiting at
    the other position. -/
theorem improvement_transfers_of_additive {f : α -> β -> Int}
    {u : α -> Int} {v : β -> Int}
    (hf : ∀ x y, f x y = u x + v y) {x x' : α}
    (h : u x <= u x') (y : β) :
    f x y <= f x' y := by
  rw [hf x y, hf x' y]
  omega

/-! ## Auditing a SAR table: the certificate checker

A measured square is recorded as its four activities. A table of
squares is additive within tolerance `e` when every residual is at
most `e` in magnitude; the checker decides this by computation. -/

/-- One measured matched-pair square: activities at `(x, y)`,
    `(x', y)`, `(x, y')`, `(x', y')`, in that order. -/
structure Square where
  /-- Activity of the parent compound `(x, y)`. -/
  a : Int
  /-- Activity after the first substitution, `(x', y)`. -/
  b : Int
  /-- Activity after the second substitution, `(x, y')`. -/
  c : Int
  /-- Activity of the combination, `(x', y')`. -/
  d : Int
deriving DecidableEq, Repr

/-- The residual of a measured square. -/
def Square.residualOf (s : Square) : Int :=
  s.d - s.b - s.c + s.a

/-- The additive prediction of the combination corner from the other
    three measured corners. -/
def Square.predicted (s : Square) : Int :=
  s.b + s.c - s.a

/-- The prediction error of a measured square is its residual: the
    abstract identity, in the form an auditor computes. -/
theorem Square.prediction_error (s : Square) :
    s.d - s.predicted = s.residualOf := by
  unfold Square.predicted Square.residualOf
  omega

/-- Decidable audit: every square in the table is additive within
    tolerance `e`. -/
def squaresWithin (e : Int) : List Square -> Bool
  | [] => true
  | s :: ss => decide (absInt s.residualOf <= e) && squaresWithin e ss

/-- Soundness of the audit: if the checker accepts, every square in
    the table really is additive within tolerance. -/
theorem squaresWithin_sound {e : Int} {ss : List Square}
    (h : squaresWithin e ss = true) :
    ∀ s ∈ ss, absInt s.residualOf <= e := by
  induction ss with
  | nil =>
    intro s hs
    cases hs
  | cons t ts ih =>
    intro s hs
    simp only [squaresWithin, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hs with
    | head => exact h.1
    | tail _ hmem => exact ih h.2 s hmem

/-- Completeness of the audit: if every square is additive within
    tolerance, the checker accepts. The audit neither passes a bad
    table nor fails a good one. -/
theorem squaresWithin_complete {e : Int} {ss : List Square}
    (h : ∀ s ∈ ss, absInt s.residualOf <= e) :
    squaresWithin e ss = true := by
  induction ss with
  | nil => rfl
  | cons t ts ih =>
    simp only [squaresWithin, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h t (List.Mem.head ts),
      ih (fun s hs => h s (List.Mem.tail t hs))⟩

/-! ## Examples

Activities are pIC50 scaled by ten. The first square is exactly
additive: each substitution gains 30 and 20 respectively, and the
combination gains the sum. The second is the sign-reversal pattern:
the first substitution gains 30 on the parent, but the combination
falls below either single -- a residual of -50, larger than the gain,
so by `sign_reversal_of_large_negative_residual` the substitution
hurts in the second context, and indeed `40 - 60 = -20 < 0`. -/

/-- An exactly additive square: 50, +30, +20, and the combination at
    exactly 100. -/
def additiveSquare : Square := ⟨50, 80, 70, 100⟩

/-- A strongly non-additive square: the first substitution gains 30
    alone, yet the combination is worse than either single
    substitution. -/
def cliffSquare : Square := ⟨50, 80, 60, 40⟩

example : additiveSquare.residualOf = 0 := by decide
example : additiveSquare.predicted = 100 := by decide
example : cliffSquare.residualOf = -50 := by decide
example : cliffSquare.predicted = 90 := by decide
example : squaresWithin 0 [additiveSquare] = true := by decide
example : squaresWithin 10 [additiveSquare, cliffSquare] = false := by
  decide
example : squaresWithin 50 [additiveSquare, cliffSquare] = true := by
  decide

/-- A concrete additive activity table over substituent indices:
    position one contributes twice its index, position two three
    times its index. The characterization theorem's left-hand side,
    exhibited. -/
example : Additive (fun x y : Nat => 2 * (x : Int) + 3 * (y : Int)) :=
  ⟨fun x => 2 * (x : Int), fun y => 3 * (y : Int), fun _ _ => rfl⟩

/-- The same table is context-free, by the characterization theorem:
    every substitution effect in it transfers exactly. -/
example :
    ContextFree (fun x y : Nat => 2 * (x : Int) + 3 * (y : Int)) :=
  contextFree_of_additive
    ⟨fun x => 2 * (x : Int), fun y => 3 * (y : Int), fun _ _ => rfl⟩

#print axioms residual_eq_zero_iff_deltaX_eq
#print axioms additive_iff_contextFree
#print axioms predict_fourth_corner
#print axioms abs_prediction_error_le
#print axioms transfer_improvement_of_margin
#print axioms sign_reversal_of_large_negative_residual
#print axioms global_optimum_of_coordinate_optima
#print axioms coordinate_optimum_of_global
#print axioms squaresWithin_sound
#print axioms squaresWithin_complete

end AIDrugDiscoverySAR
