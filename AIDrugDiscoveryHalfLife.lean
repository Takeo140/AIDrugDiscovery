/-!
# AI Drug Discovery: Pharmacokinetics by Half-Life Descent

A sixth part of the proof-verified AI drug discovery line in this
repository. `AIDrugDiscovery` screens a library, `AIDrugDiscoveryExt`
adds selectivity and certificates, `AIDrugDiscoveryDescent` optimizes a
single lead, `AIDrugDiscoveryCombo` combines two compounds, and
`AIDrugDiscoveryDose` covers dose-response and the therapeutic window.
This file covers the next step of a discovery pipeline:
**pharmacokinetics** -- what happens to the amount of a drug in the
body over time, in the simplest first-order elimination model, where
the amount halves in each half-life.

The model is deliberately abstract and discrete (amounts and times are
natural numbers, as in the earlier files; one time step is one
half-life):

* `conc c0 n` is the amount remaining after `n` half-lives from an
  initial amount `c0`: each step replaces the amount `c` by `c / 2`
  (natural-number division).
* `peak dose n` is the amount just after the `(n+1)`-th dose when a
  fixed `dose` is given once per half-life: each step halves the
  previous peak and adds one fresh dose.

Machine-checked properties (no `sorry` anywhere):

* `conc_step_le` / `conc_antitone`
    -- the amount never rises under elimination alone, at any two
       times.
* `conc_step_lt_of_pos`
    -- while any drug remains, the next half-life strictly lowers the
       amount: elimination is a strict descent until zero.
* `conc_eq_zero_within`
    -- the amount reaches zero within `c0` half-lives. (This is the
       coarse descent bound; the next item is the sharp one.)
* `pow_two_mul_conc_le`
    -- after `n` half-lives, `2^n * conc c0 n <= c0`: the amount is at
       most the initial amount divided by `2^n`. In particular
       `five_half_lives`: after five half-lives at most one
       thirty-second of the initial amount remains, the usual
       "practically eliminated" rule of thumb, proved.
* `washout_exists` / `stays_below`
    -- for every positive threshold (an efficacy floor, a detection
       limit, a toxicity ceiling), the amount eventually falls below
       it -- within `c0` half-lives -- and once below, it stays below
       forever.
* `above_is_prefix`
    -- dually, the times at which the amount is still at or above a
       threshold form a prefix of time: if it is above at time `n`,
       it was above at every earlier time.
* `safe_forever_of_safe` / `window_entry_exists`
    -- connecting to `AIDrugDiscoveryDose`: once the amount is at or
       below a toxicity ceiling it stays there, and from any starting
       amount it eventually reaches that ceiling or below.
* `peak_le_two_dose` / `peak_mono` / `trough_le_dose`
    -- repeated dosing once per half-life accumulates but is bounded:
       the peak never exceeds twice a single dose, peaks rise
       monotonically toward that bound (accumulation without
       blow-up), and the trough just before a dose never exceeds one
       dose.
* `washoutCertified_sound`
    -- a decidable certificate checker for a claimed washout time is
       sound.

A web search (2026-12-09) found no Lean formalization of
pharmacokinetic half-life elimination, washout below a threshold, or
repeated-dose accumulation bounds; that is a search result, not a
proof of non-existence. Half-life and first-order elimination are
themselves standard pharmacology, and are used daily to set dosing
intervals and washout periods; what is placed here is the
proof-verified discrete form of those rules.

Honest note: this is a formal prototype. Amounts are natural numbers,
one step is exactly one half-life, and `c / 2` rounds down, so the
model reaches exact zero where the real exponential decay only
approaches it. Absorption, distribution between compartments, and
clearance as a continuous rate are not modelled. What is proved
(Q.E.D.) is the correctness of the half-life rules *inside the
model*. Judgement of the model itself is left to the reader.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AIDrugDiscoveryHalfLife

/-! ## Single-dose elimination by halving -/

/-- The amount remaining after `n` half-lives, from an initial
    amount `c0`. Each step halves the amount (rounding down). -/
def conc (c0 : Nat) : Nat -> Nat
  | 0 => c0
  | n + 1 => conc c0 n / 2

theorem conc_zero (c0 : Nat) : conc c0 0 = c0 := rfl

theorem conc_succ (c0 n : Nat) : conc c0 (n + 1) = conc c0 n / 2 := rfl

/-- One half-life never raises the amount. -/
theorem conc_step_le (c0 n : Nat) : conc c0 (n + 1) <= conc c0 n := by
  rw [conc_succ]
  exact Nat.div_le_self _ _

/-- Elimination is antitone in time: later amounts are at most
    earlier amounts. -/
theorem conc_antitone {c0 m n : Nat} (h : m <= n) :
    conc c0 n <= conc c0 m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  have aux : ∀ k : Nat, conc c0 (m + k) <= conc c0 m := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have h1 : conc c0 (m + k + 1) <= conc c0 (m + k) := conc_step_le c0 _
      have h2 : m + (k + 1) = m + k + 1 := by omega
      rw [h2]
      exact Nat.le_trans h1 ih
  exact aux k

/-- The amount never exceeds the initial amount. -/
theorem conc_le_initial (c0 n : Nat) : conc c0 n <= c0 := by
  have h := conc_antitone (c0 := c0) (m := 0) (n := n) (Nat.zero_le n)
  rwa [conc_zero] at h

/-- While any drug remains, one half-life strictly lowers the
    amount: strict descent until zero. -/
theorem conc_step_lt_of_pos {c0 n : Nat} (h : 0 < conc c0 n) :
    conc c0 (n + 1) < conc c0 n := by
  rw [conc_succ]
  exact Nat.div_lt_self h (by omega)

/-- One half-life at least halves, in the exact form
    `2 * (next amount) <= current amount`. -/
theorem two_mul_conc_succ_le (c0 n : Nat) :
    2 * conc c0 (n + 1) <= conc c0 n := by
  rw [conc_succ]
  omega

/-- The sharp half-life bound: after `n` half-lives, `2^n` times the
    remaining amount is at most the initial amount. -/
theorem pow_two_mul_conc_le (c0 n : Nat) :
    2 ^ n * conc c0 n <= c0 := by
  induction n with
  | zero => simp [conc_zero]
  | succ n ih =>
    have h1 : 2 ^ (n + 1) * conc c0 (n + 1)
        = 2 ^ n * (2 * conc c0 (n + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h1]
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (two_mul_conc_succ_le c0 n)) ih

/-- The "practically eliminated" rule: after five half-lives, at most
    one thirty-second of the initial amount remains. -/
theorem five_half_lives (c0 : Nat) : 32 * conc c0 5 <= c0 := by
  exact pow_two_mul_conc_le c0 5

/-- The coarse descent bound: the amount is zero, or it has fallen by
    at least one per half-life so far. -/
theorem conc_eq_zero_or_add_le (c0 n : Nat) :
    conc c0 n = 0 ∨ conc c0 n + n <= c0 := by
  induction n with
  | zero => right; simp [conc_zero]
  | succ n ih =>
    rcases ih with h0 | hle
    · left
      rw [conc_succ, h0]
    · by_cases hpos : 0 < conc c0 n
      · have hlt := conc_step_lt_of_pos (c0 := c0) (n := n) hpos
        by_cases hz : conc c0 (n + 1) = 0
        · left; exact hz
        · right; omega
      · left
        have h0 : conc c0 n = 0 := by omega
        rw [conc_succ, h0]

/-- The amount reaches zero within `c0` half-lives. -/
theorem conc_eq_zero_within (c0 : Nat) : conc c0 c0 = 0 := by
  rcases conc_eq_zero_or_add_le c0 c0 with h | h
  · exact h
  · have hle := conc_le_initial c0 c0
    omega

/-! ## Washout below a threshold -/

/-- Washout: for every positive threshold, the amount eventually
    falls below it, within `c0` half-lives. -/
theorem washout_exists {c0 thr : Nat} (hthr : 0 < thr) :
    ∃ n : Nat, n <= c0 ∧ conc c0 n < thr := by
  refine ⟨c0, Nat.le_refl c0, ?_⟩
  rw [conc_eq_zero_within]
  exact hthr

/-- Once below a threshold, the amount stays below it forever. -/
theorem stays_below {c0 thr m n : Nat} (h : conc c0 m < thr)
    (hmn : m <= n) : conc c0 n < thr :=
  Nat.lt_of_le_of_lt (conc_antitone hmn) h

/-- Once at or below a ceiling, the amount stays there forever.
    In particular, a safe amount stays safe under elimination. -/
theorem safe_forever_of_safe {c0 ceil m n : Nat}
    (h : conc c0 m <= ceil) (hmn : m <= n) : conc c0 n <= ceil :=
  Nat.le_trans (conc_antitone hmn) h

/-- From any starting amount, the amount eventually reaches any
    ceiling or below: entry into the safe side of a therapeutic
    window always happens. -/
theorem window_entry_exists (c0 ceil : Nat) :
    ∃ n : Nat, n <= c0 ∧ conc c0 n <= ceil := by
  refine ⟨c0, Nat.le_refl c0, ?_⟩
  rw [conc_eq_zero_within]
  exact Nat.zero_le ceil

/-- The times at which the amount is still at or above a threshold
    form a prefix of time. -/
theorem above_is_prefix {c0 thr m n : Nat} (h : thr <= conc c0 n)
    (hmn : m <= n) : thr <= conc c0 m :=
  Nat.le_trans h (conc_antitone hmn)

/-- A decidable certificate checker for a claimed washout time. -/
def washoutCertified (c0 thr n : Nat) : Bool :=
  decide (conc c0 n < thr)

/-- The certificate checker is sound: a certified washout time really
    is below the threshold, and so is every later time. -/
theorem washoutCertified_sound {c0 thr n : Nat}
    (h : washoutCertified c0 thr n = true) :
    conc c0 n < thr ∧ ∀ m : Nat, n <= m -> conc c0 m < thr := by
  have hlt : conc c0 n < thr := by
    unfold washoutCertified at h
    exact of_decide_eq_true h
  exact ⟨hlt, fun m hm => stays_below hlt hm⟩

/-! ## Repeated dosing: accumulation with a bound -/

/-- The peak amount just after the `(n+1)`-th dose, when a fixed
    `dose` is given once per half-life. -/
def peak (dose : Nat) : Nat -> Nat
  | 0 => dose
  | n + 1 => peak dose n / 2 + dose

theorem peak_zero (dose : Nat) : peak dose 0 = dose := rfl

theorem peak_succ (dose n : Nat) :
    peak dose (n + 1) = peak dose n / 2 + dose := rfl

/-- Accumulation is bounded: the peak never exceeds twice a single
    dose, however many doses are given. -/
theorem peak_le_two_dose (dose n : Nat) : peak dose n <= 2 * dose := by
  induction n with
  | zero => rw [peak_zero]; omega
  | succ n ih => rw [peak_succ]; omega

/-- Peaks rise monotonically: each dose accumulates on the residue of
    the previous ones, toward the bound above. -/
theorem peak_mono (dose n : Nat) : peak dose n <= peak dose (n + 1) := by
  have hbound := peak_le_two_dose dose n
  rw [peak_succ]
  omega

/-- The trough just before a dose -- half the previous peak -- never
    exceeds one dose. -/
theorem trough_le_dose (dose n : Nat) : peak dose n / 2 <= dose := by
  have hbound := peak_le_two_dose dose n
  omega

/-- A single dose is the floor for every peak: accumulation never
    drops below what one dose alone gives. -/
theorem dose_le_peak (dose n : Nat) : dose <= peak dose n := by
  cases n with
  | zero => exact Nat.le_refl dose
  | succ n => rw [peak_succ]; omega

/-! ## A concrete washout -/

/-- Example: from 80 units, five half-lives leave 2 units, below a
    threshold of 5; the certificate checker confirms it. -/
example : conc 80 5 = 2 := rfl

example : washoutCertified 80 5 5 = true := rfl

/-- Example: dosing 10 units once per half-life, the peaks are
    10, 15, 17, 18, 19, 19, ... approaching the bound of 20. -/
example : peak 10 4 = 19 := rfl

example : peak 10 5 = 19 := rfl

end AIDrugDiscoveryHalfLife

#print axioms AIDrugDiscoveryHalfLife.pow_two_mul_conc_le
#print axioms AIDrugDiscoveryHalfLife.washout_exists
#print axioms AIDrugDiscoveryHalfLife.stays_below
#print axioms AIDrugDiscoveryHalfLife.peak_le_two_dose
#print axioms AIDrugDiscoveryHalfLife.peak_mono
