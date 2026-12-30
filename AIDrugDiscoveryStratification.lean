/-!
# AI Drug Discovery: Patient Stratification and Biomarker Enrichment

A tenth part of the proof-verified AI drug discovery line in this
repository. `AIDrugDiscovery` screens a library, `AIDrugDiscoveryExt`
adds selectivity and certificates, `AIDrugDiscoveryDescent` optimizes a
single lead, `AIDrugDiscoveryCombo` combines two compounds,
`AIDrugDiscoveryDose` covers dose-response and the therapeutic window,
`AIDrugDiscoveryHalfLife` covers pharmacokinetics,
`AIDrugDiscoveryResistance` covers target mutation and re-optimization,
`AIDrugDiscoveryADMET` covers drug-likeness triage, and
`AIDrugDiscoverySAR` covers structure--activity relationships. This file
covers the step that decides *in whom* a drug is tested and used:
**patient stratification** -- splitting a population by a biomarker, and
**enrichment** -- restricting a trial (or a label) to the
biomarker-positive stratum where the benefit is expected to live.

The arithmetic underneath stratification is simple, and it is exactly
where real programmes go wrong. A drug that helps biomarker-positive
patients and does nothing, or harm, in biomarker-negative patients has
its measured effect **diluted** in an all-comer population; with enough
harm in the negative stratum the overall effect is **masked** to zero
or below even though the positive stratum genuinely benefits. And a
biomarker that merely predicts outcome under standard care
(**prognostic**) is routinely confused with one that predicts
*differential treatment benefit* (**predictive**); only the second
justifies enrichment. This file proves that arithmetic, in core Lean,
with per-capita comparisons kept in cross-multiplied integer form so
that no division and no rounding ever enters.

Machine-checked properties (no `sorry` anywhere):

* `length_positives_add_negatives` / `sumBenefit_positives_add_negatives`
    -- a threshold on the biomarker score partitions any patient list:
       stratum sizes add up to the population, and stratum benefit
       totals add up to the overall benefit total. Nothing is lost or
       double-counted by stratifying.
* `positives_length_antitone_threshold` / `mem_positives_of_le_threshold`
    -- raising the biomarker cutoff can only shrink the positive
       stratum. A stricter assay definition never enrolls more
       patients; the trade-off against purity is a real one, and the
       size side of it is monotone by theorem.
* `enriched_gt_overall_iff`
    -- the dilution identity. The per-capita benefit in the positive
       stratum exceeds the per-capita benefit in the whole population
       if and only if `nNeg * Bpos > nPos * Bneg`: enrichment helps
       exactly when the positive stratum's per-capita benefit exceeds
       the negative stratum's. The equivalence is exact, with no slack.
* `enriched_gt_overall_of_neg_nonpos`
    -- the usable form. If the positive stratum benefits in total
       (`Bpos > 0`), the negative stratum does not (`Bneg <= 0`), and
       both strata are nonempty, then the enriched per-capita benefit
       is strictly greater than the all-comer per-capita benefit.
       Dilution is not a metaphor; under these signs it is forced.
* `not_enriched_gt_of_neg_perCapita_ge`
    -- the converse discipline. If the negative stratum's per-capita
       benefit is at least the positive stratum's, enrichment does not
       raise the per-capita benefit. Restricting the label then only
       excludes patients; the biomarker is not doing predictive work.
* `overall_nonpos_iff_neg_harm` / `overall_pos_of_both_strata`
    -- masking, stated exactly: the overall benefit total is
       non-positive if and only if the negative stratum's harm is at
       least the positive stratum's benefit, however real that benefit
       is. Conversely, if both strata benefit, so does the whole.
* `interaction_pos_iff_enriched_gt`
    -- the treatment-by-biomarker interaction (scaled to integers) is
       positive exactly when enrichment raises the per-capita benefit.
       "Predictive biomarker", "positive interaction" and "enrichment
       helps" are one statement in three vocabularies.
* `interactionTotals_eq` / `interaction_zero_of_equal_benefit` and the
  two worked scenarios
    -- predictive is not prognostic. The interaction of stratum totals
       is the treatment-arm gap minus the control-arm gap; if both
       strata gain equally from treatment the interaction is zero no
       matter how large the prognostic gap is. The worked scenarios
       exhibit the same prognostic gap with interaction zero and with
       interaction positive, so no prognostic measurement alone can
       settle the predictive question.
* `repeatCohort_length` / `repeatCohort_positives_length` /
  `screening_lower_bound_of_found`
    -- the screening burden of enrichment. Repeating a screened cohort
       `t` times screens `t` times as many people and finds `t` times
       as many positives, exactly; and any plan that enrolls `K`
       positives from `S` screened at prevalence at most `k / N` must
       satisfy `K * N <= S * k`. Rare biomarkers make enrichment
       expensive by arithmetic, not by anecdote.
* `planCertified_sound` / `planCertified_complete`
    -- a decidable certificate checker for a stratification plan:
       positive stratum benefits, negative stratum does not, and the
       screening plan can actually deliver the target enrollment at
       the stated prevalence. Sound and complete: a plan passes the
       checker exactly when those conditions hold, and passing implies
       the enriched per-capita benefit strictly exceeds the all-comer
       one.

A web search (2026-12-30) found no Lean formalization of biomarker
enrichment, effect dilution under stratification, or the
predictive-versus-prognostic distinction. The nearest neighbouring Lean
work found concerns Markov bases for contingency tables arising in
stratified clinical trials -- algebraic statistics of the tables, not
the enrichment arithmetic proved here. That is a search result, not a
proof of non-existence. The need is as wide as precision medicine
itself: biomarker-stratified and enrichment designs are standard in
oncology and increasingly elsewhere, companion diagnostics gate real
labels, and the dilution/masking arithmetic above is what decides
whether an all-comer trial can see a real subgroup benefit at all.

Honest note: this is a formal prototype. A patient carries a biomarker
score and an integer benefit (read it as a scaled treatment-effect
contribution, which may be negative); real benefits are estimated with
uncertainty, real biomarkers are measured with error, and real strata
are not known in advance to have the signs assumed in the usable
theorems. What is proved (Q.E.D.) is the arithmetic of partition,
dilution, masking, interaction and screening burden *inside the
model*. Judgement of the model itself is left to the reader.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AIDrugDiscoveryStratification

/-! ## Patients, biomarker threshold, and the partition

A patient is a biomarker `score` together with a `benefit`: the
treatment-effect contribution attributed to that patient, scaled to an
integer and allowed to be negative (harm). A cutoff `t` calls a patient
biomarker-positive when `t <= score`. -/

structure Patient where
  score : Nat
  benefit : Int
deriving Repr, DecidableEq

/-- Biomarker positivity at cutoff `t`. -/
def positive (t : Nat) (p : Patient) : Bool :=
  decide (t ≤ p.score)

/-- The biomarker-positive stratum at cutoff `t`. -/
def positives (t : Nat) (ps : List Patient) : List Patient :=
  ps.filter (positive t)

/-- The biomarker-negative stratum at cutoff `t`. -/
def negatives (t : Nat) (ps : List Patient) : List Patient :=
  ps.filter (fun p => !positive t p)

/-- Total benefit of a patient list. -/
def sumBenefit : List Patient → Int
  | [] => 0
  | p :: ps => p.benefit + sumBenefit ps

theorem mem_positives_iff {t : Nat} {p : Patient} {ps : List Patient} :
    p ∈ positives t ps ↔ p ∈ ps ∧ t ≤ p.score := by
  simp [positives, positive]

theorem mem_negatives_iff {t : Nat} {p : Patient} {ps : List Patient} :
    p ∈ negatives t ps ↔ p ∈ ps ∧ p.score < t := by
  simp [negatives, positive, Nat.not_le]

/-- Stratification partitions the population: stratum sizes add up to
the whole. -/
theorem length_positives_add_negatives (t : Nat) (ps : List Patient) :
    (positives t ps).length + (negatives t ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' : (ps.filter (positive t)).length
        + (ps.filter (fun p => !positive t p)).length = ps.length := ih
    by_cases h : positive t p = true <;>
      simp [positives, negatives, h] <;> omega

/-- Stratification partitions the benefit: stratum benefit totals add
up to the overall benefit total. -/
theorem sumBenefit_positives_add_negatives (t : Nat) (ps : List Patient) :
    sumBenefit (positives t ps) + sumBenefit (negatives t ps)
      = sumBenefit ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' : sumBenefit (ps.filter (positive t))
        + sumBenefit (ps.filter (fun p => !positive t p))
        = sumBenefit ps := ih
    by_cases h : positive t p = true <;>
      simp [positives, negatives, sumBenefit, h] <;> omega

/-- A patient positive at a stricter cutoff is positive at any looser
cutoff. -/
theorem mem_positives_of_le_threshold {t₁ t₂ : Nat} {p : Patient}
    {ps : List Patient} (h : t₁ ≤ t₂) (hp : p ∈ positives t₂ ps) :
    p ∈ positives t₁ ps := by
  rw [mem_positives_iff] at hp ⊢
  exact ⟨hp.1, Nat.le_trans h hp.2⟩

/-- Raising the biomarker cutoff can only shrink the positive stratum. -/
theorem positives_length_antitone_threshold {t₁ t₂ : Nat}
    (h : t₁ ≤ t₂) (ps : List Patient) :
    (positives t₂ ps).length ≤ (positives t₁ ps).length := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have ih' : (ps.filter (positive t₂)).length
        ≤ (ps.filter (positive t₁)).length := ih
    by_cases h₂ : positive t₂ p = true
    · have h₁ : positive t₁ p = true := by
        simp [positive] at h₂ ⊢
        exact Nat.le_trans h h₂
      simp [positives, h₁, h₂]
      omega
    · by_cases h₁ : positive t₁ p = true <;>
        simp [positives, h₁, h₂] <;> omega

/-! ## Per-capita benefit, dilution, and masking

Stratum sizes `nPos`, `nNeg` and benefit totals `Bpos`, `Bneg` are
integers (sizes will be positive where it matters). Per-capita
comparisons are cross-multiplied: `B1 / n1 > B2 / n2` is written
`n2 * B1 > n1 * B2`, exact for positive sizes and free of division. -/

/-- Cross-multiplied per-capita comparison: the per-capita benefit
`B1 / n1` exceeds `B2 / n2` (for positive `n1`, `n2`). -/
def perCapitaGt (B1 n1 B2 n2 : Int) : Prop :=
  n2 * B1 > n1 * B2

/-- Cross-multiplied per-capita comparison, non-strict version. -/
def perCapitaGe (B1 n1 B2 n2 : Int) : Prop :=
  n2 * B1 ≥ n1 * B2

/-- The dilution identity: enrichment raises the per-capita benefit
exactly when the positive stratum's per-capita benefit exceeds the
negative stratum's, in cross-multiplied form `nNeg * Bpos > nPos *
Bneg`. -/
theorem enriched_gt_overall_iff (Bpos nPos Bneg nNeg : Int) :
    perCapitaGt Bpos nPos (Bpos + Bneg) (nPos + nNeg)
      ↔ nNeg * Bpos > nPos * Bneg := by
  unfold perCapitaGt
  rw [Int.add_mul, Int.mul_add]
  constructor <;> intro h <;> omega

/-- The usable dilution theorem: a benefiting positive stratum and a
non-benefiting negative stratum force the enriched per-capita benefit
strictly above the all-comer per-capita benefit. -/
theorem enriched_gt_overall_of_neg_nonpos {Bpos nPos Bneg nNeg : Int}
    (hnPos : 0 ≤ nPos) (hnNeg : 0 < nNeg)
    (hBpos : 0 < Bpos) (hBneg : Bneg ≤ 0) :
    perCapitaGt Bpos nPos (Bpos + Bneg) (nPos + nNeg) := by
  rw [enriched_gt_overall_iff]
  have h1 : 0 < nNeg * Bpos := Int.mul_pos hnNeg hBpos
  have h2 : nPos * Bneg ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos hnPos hBneg
  omega

/-- The converse discipline: if the negative stratum's per-capita
benefit is at least the positive stratum's, enrichment does not raise
the per-capita benefit. -/
theorem not_enriched_gt_of_neg_perCapita_ge {Bpos nPos Bneg nNeg : Int}
    (h : perCapitaGe Bneg nNeg Bpos nPos) :
    ¬ perCapitaGt Bpos nPos (Bpos + Bneg) (nPos + nNeg) := by
  rw [enriched_gt_overall_iff]
  unfold perCapitaGe at h
  omega

/-- Masking, exactly: the overall benefit total is non-positive if and
only if the negative stratum's harm is at least the positive stratum's
benefit. A real subgroup benefit can be invisible overall, and this is
the precise condition. -/
theorem overall_nonpos_iff_neg_harm (Bpos Bneg : Int) :
    Bpos + Bneg ≤ 0 ↔ Bneg ≤ -Bpos := by
  omega

/-- If both strata benefit (the negative one at least not harming),
the whole population benefits. -/
theorem overall_pos_of_both_strata {Bpos Bneg : Int}
    (hBpos : 0 < Bpos) (hBneg : 0 ≤ Bneg) :
    0 < Bpos + Bneg := by
  omega

/-- The scaled treatment-by-biomarker interaction: positive exactly
when the positive stratum's per-capita benefit exceeds the negative
stratum's. -/
def interaction (Bpos nPos Bneg nNeg : Int) : Int :=
  nNeg * Bpos - nPos * Bneg

/-- Positive interaction, predictive biomarker, and "enrichment helps"
are the same statement. -/
theorem interaction_pos_iff_enriched_gt (Bpos nPos Bneg nNeg : Int) :
    0 < interaction Bpos nPos Bneg nNeg
      ↔ perCapitaGt Bpos nPos (Bpos + Bneg) (nPos + nNeg) := by
  rw [enriched_gt_overall_iff]
  unfold interaction
  omega

/-! ## Predictive is not prognostic

For stratum *totals* under control and treatment (equal stratum sizes
in the worked scenarios, so totals compare directly), the interaction
is the treatment-arm gap between strata minus the control-arm
(prognostic) gap. Equal gains in both strata give interaction zero
however prognostic the biomarker is. -/

/-- Interaction of stratum totals: difference of treatment gains
between the positive and negative strata. -/
def interactionTotals (controlPos treatPos controlNeg treatNeg : Int) :
    Int :=
  (treatPos - controlPos) - (treatNeg - controlNeg)

/-- The interaction is the treatment-arm stratum gap minus the
control-arm (prognostic) stratum gap. -/
theorem interactionTotals_eq
    (controlPos treatPos controlNeg treatNeg : Int) :
    interactionTotals controlPos treatPos controlNeg treatNeg
      = (treatPos - treatNeg) - (controlPos - controlNeg) := by
  unfold interactionTotals
  omega

/-- If both strata gain equally from treatment, the interaction is
zero, whatever the prognostic gap: a purely prognostic biomarker
justifies no enrichment. -/
theorem interaction_zero_of_equal_benefit
    {controlPos treatPos controlNeg treatNeg : Int}
    (h : treatPos - controlPos = treatNeg - controlNeg) :
    interactionTotals controlPos treatPos controlNeg treatNeg = 0 := by
  unfold interactionTotals
  omega

/-- Worked scenario A: prognostic gap 10 (positive stratum does better
under control), equal treatment gains, interaction zero. -/
example : interactionTotals 30 50 20 40 = 0 := rfl

/-- Worked scenario B: the *same* prognostic gap 10, but the positive
stratum gains more from treatment; interaction 20. Prognosis alone
cannot distinguish A from B. -/
example : interactionTotals 30 70 20 40 = 20 := rfl

/-! ## The screening burden of enrichment

Enrichment must *find* its positives. Repeating a screened cohort
scales screening and yield exactly, and a prevalence cap bounds what
any screening plan can deliver. -/

/-- Screen the same cohort profile `t` times over. -/
def repeatCohort : Nat → List Patient → List Patient
  | 0, _ => []
  | t + 1, ps => ps ++ repeatCohort t ps

theorem positives_append (t : Nat) (ps qs : List Patient) :
    positives t (ps ++ qs) = positives t ps ++ positives t qs := by
  simp [positives, List.filter_append]

/-- Screening `t` cohorts screens `t` times as many people. -/
theorem repeatCohort_length (t : Nat) (ps : List Patient) :
    (repeatCohort t ps).length = t * ps.length := by
  induction t with
  | zero => simp [repeatCohort]
  | succ t ih =>
    simp [repeatCohort, List.length_append, ih, Nat.succ_mul]
    omega

/-- Screening `t` cohorts finds `t` times as many positives. Yield
scales exactly with screening; there is no economy of scale in the
arithmetic, only in the logistics. -/
theorem repeatCohort_positives_length (t c : Nat) (ps : List Patient) :
    (positives c (repeatCohort t ps)).length
      = t * (positives c ps).length := by
  induction t with
  | zero => simp [repeatCohort, positives]
  | succ t ih =>
    simp [repeatCohort, positives_append, List.length_append, ih,
      Nat.succ_mul]
    omega

/-- The screening lower bound in cross-multiplied form, from its two
real ingredients: the enrolled positives `K` do not exceed the
positives found, and the positives found respect the prevalence cap
`found * N <= S * k`. Then `K * N <= S * k`: halving the prevalence at
least doubles the screening, in the only form integers allow without
rounding. -/
theorem screening_lower_bound_of_found {K found S k N : Nat}
    (hEnroll : K ≤ found) (hCap : found * N ≤ S * k) :
    K * N ≤ S * k :=
  Nat.le_trans (Nat.mul_le_mul_right N hEnroll) hCap

/-! ## A certificate checker for a stratification plan

A plan states stratum sizes and benefit totals, a target enrollment of
positives, and how many people will be screened. It is certified when
the positive stratum benefits, the negative stratum does not, both
strata are nonempty, and the screening can deliver the target at the
plan's own prevalence (`target * (nPos + nNeg) <= screened * nPos`). -/

structure Plan where
  nPos : Int
  nNeg : Int
  Bpos : Int
  Bneg : Int
  target : Int
  screened : Int
deriving Repr, DecidableEq

/-- The conditions a certified plan must meet. -/
def planConditions (p : Plan) : Prop :=
  0 < p.nPos ∧ 0 < p.nNeg ∧ 0 < p.Bpos ∧ p.Bneg ≤ 0 ∧
    p.target * (p.nPos + p.nNeg) ≤ p.screened * p.nPos

/-- Decidable checker for `planConditions`, as a boolean conjunction
so that it computes on concrete plans. -/
def planCertified (p : Plan) : Bool :=
  decide (0 < p.nPos) && decide (0 < p.nNeg) && decide (0 < p.Bpos)
    && decide (p.Bneg ≤ 0)
    && decide (p.target * (p.nPos + p.nNeg) ≤ p.screened * p.nPos)

/-- Soundness: a certified plan meets the conditions, and therefore
its enriched per-capita benefit strictly exceeds the all-comer one. -/
theorem planCertified_sound {p : Plan} (h : planCertified p = true) :
    planConditions p
      ∧ perCapitaGt p.Bpos p.nPos (p.Bpos + p.Bneg) (p.nPos + p.nNeg) := by
  have hc : planConditions p := by
    simp [planCertified, planConditions] at h ⊢
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  refine ⟨hc, ?_⟩
  obtain ⟨hnPos, hnNeg, hBpos, hBneg, -⟩ := hc
  exact enriched_gt_overall_of_neg_nonpos
    (Int.le_of_lt hnPos) hnNeg hBpos hBneg

/-- Completeness: a plan meeting the conditions passes the checker. -/
theorem planCertified_complete {p : Plan} (h : planConditions p) :
    planCertified p = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [planCertified, h1, h2, h3, h4, h5]

/-! ## Worked example

Four patients, cutoff 50: two biomarker-positive patients with benefit
30 and 20, two biomarker-negative with benefit -10 and -5. The
positive stratum's benefit total is 50 over 2 patients; the overall
total is 35 over 4. Enrichment raises the per-capita benefit from
35/4 to 50/2, and the cross-multiplied check is `4 * 50 > 2 * 35`. -/

def exampleCohort : List Patient :=
  [⟨90, 30⟩, ⟨80, 20⟩, ⟨20, -10⟩, ⟨10, -5⟩]

example : (positives 50 exampleCohort).length = 2 := rfl
example : sumBenefit (positives 50 exampleCohort) = 50 := rfl
example : (negatives 50 exampleCohort).length = 2 := rfl
example : sumBenefit (negatives 50 exampleCohort) = -15 := rfl
example : sumBenefit exampleCohort = 35 := rfl

/-- The example is a certified plan when 2 positives are targeted from
4 screened: `2 * (2 + 2) <= 4 * 2`. -/
example :
    planCertified ⟨2, 2, 50, -15, 2, 4⟩ = true := rfl

/-- Masking in miniature: a positive-stratum benefit of 50 is exactly
cancelled overall by negative-stratum harm of -50, and overwhelmed by
-60. -/
example : (50 : Int) + (-60) ≤ 0 := by decide

#print axioms length_positives_add_negatives
#print axioms sumBenefit_positives_add_negatives
#print axioms positives_length_antitone_threshold
#print axioms enriched_gt_overall_iff
#print axioms enriched_gt_overall_of_neg_nonpos
#print axioms not_enriched_gt_of_neg_perCapita_ge
#print axioms overall_nonpos_iff_neg_harm
#print axioms interaction_pos_iff_enriched_gt
#print axioms interactionTotals_eq
#print axioms interaction_zero_of_equal_benefit
#print axioms repeatCohort_positives_length
#print axioms screening_lower_bound_of_found
#print axioms planCertified_sound
#print axioms planCertified_complete

end AIDrugDiscoveryStratification
