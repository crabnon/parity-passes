import ParityPasses.Lower.Parameters
import ParityPasses.Upper.Success

/-!
# The three named lemmas and the collision bound

The first two lemmas substitute the parameters of the lower bound. The orbit
estimate depends only on the size of the set. In the collision estimate we
bound the probability that the guess is wrong and the rows satisfy G.
-/

namespace ParityPasses.Estimates

open Lower
open scoped Classical
noncomputable section

def R (r : ℕ) := (2 : ℝ)^r
def H (r : ℕ) := (R r)^16
def K (r : ℕ) := (R r)^80

private lemma two_le_R (r : ℕ) (hr : 64 ≤ r) : 2 ≤ R r := by
  simpa [R] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ r by omega)

private lemma state_error (r n i : ℕ) (hr : 64 ≤ r) (hn : 1024 * r ≤ n) (hi : i ≤ 2^r) :
    stateError (K r) (H r) r i (Mask n) ≤ 2 * (2 / H r)^r := by
  have card : R r ^ 1024 ≤ size (Mask n) := by
    rw [size_mask, R, ← pow_mul, mul_comm r]
    exact pow_le_pow_right₀ (by norm_num) hn
  have h := rate_pow_le_two (R r) (two_le_R r hr) i r rfl
    (by unfold R; exact_mod_cast hi) card
  unfold stateError
  apply (div_le_div_of_nonneg_right h (by unfold H R; positivity : 0 ≤ (H r / 2)^r)).trans
  rw [div_eq_mul_inv, ← inv_pow, inv_div]

variable {n : ℕ} {Z : Type} [Fintype Z]

/-- State lemma, with the starting state fixed. -/
theorem state (F : Program (Mask n × Bit) Z) (a : ℕ) (u z : Z) (r i : ℕ)
    (hr : 64 ≤ r) (hn : 1024 * r ≤ n) (hi : i ≤ 2^r)
    (large : H r ^ 4 ≤ fourth (L (parity n) F a u (K r) i z)) :
    Q F a u i z ≤ 2 * (2 / H r)^r := by
  have h : 1 ≤ R r := by linarith [two_le_R r hr]
  exact (state_bound (parity n) F a u (K r) i z r (H r) (one_le_pow₀ h) (one_le_pow₀ h)
    large).trans (state_error r n i hr hn hi)

/-- Interval lemma. The left and middle pieces have lengths a and b. -/
theorem interval (F : Machine (Mask n × Bit) Z) (u : Z) (P p S a b c r : ℕ)
    (hp : p ≤ P) (width : Fintype.card Z ≤ 2^S)
    (hr : 64 ≤ r) (hn : 1024 * r ≤ n) (hm : a + b + c ≤ 2^r) :
    pr (parity n) (a + b + c) (earlyAt (parity n) F u (K r) P p a b) ≤
      H r ^ 4 / K r + 2^(3 * P * S) * (2 * K r)^3 * 2 * (2 / H r)^r := by
  have h : 1 ≤ R r := by linarith [two_le_R r hr]
  have card : size (Ports Z P) ≤ (2 : ℝ)^(3 * P * S) := by
    have w : size Z ≤ (2 : ℝ)^S := by unfold size; exact_mod_cast width
    rw [ports_size, show 3 * P * S = S * P * 3 by ring, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by unfold size; positivity) P)
      (pow_le_pow_left₀ (by unfold size; positivity) w P) 3
  apply (interval_bound (parity n) F u (K r) p a b c hp (H r) r
    (one_le_pow₀ h) (one_le_pow₀ h)).trans
  unfold intervalError
  apply add_le_add le_rfl
  have pos : 0 ≤ (2 * K r)^3 := by unfold K R; positivity
  have ok := state_error r n (a + b + c) hr hn hm
  calc
    _ ≤ size (Ports Z P) * ((2 * K r)^3 * (2 * (2 / H r)^r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ok pos) (by unfold size; positivity)
    _ ≤ 2^(3 * P * S) * ((2 * K r)^3 * (2 * (2 / H r)^r)) :=
      mul_le_mul_of_nonneg_right card (by unfold K H R; positivity)
    _ = _ := by ring

/-- Orbit lemma. The size identity holds for any subspace of codimension k. -/
theorem orbit (W : Finset (Mask n)) (d k : ℕ) (hd : 1 ≤ d) (hk : 2 ≤ k)
    (card : W.card * 2^k = 2^n) :
    Krylov.frac (Krylov.bad d W) ≤ (2 : ℝ)^n / 2^(k * d) + 1 / (2^(k - 1) - 1) := by
  have density : (W.card : ℝ) / 2^n ≤ 1 / 2^k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast card.le
  apply (Krylov.orbit_of_density W d k hd hk density).trans
  apply add_le_add le_rfl
  have e : (2 : ℝ)^k - 2 = 2 * (2^(k - 1) - 1) := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one]
  rw [e, div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]

private lemma pairs (N : ℕ) :
    (N.choose 2 : ℝ) = N * ((N : ℝ) - 1) / 2 := by
  cases N with
  | zero => norm_num
  | succ i =>
    have h : (i + 1) * i = (i + 1).choose 2 * 2 := by
      simpa using Nat.succ_mul_choose_eq i 1
    have k : ((i : ℝ) + 1) * i = ((i + 1).choose 2 : ℝ) * 2 := by exact_mod_cast h
    rw [Nat.cast_succ, add_sub_cancel_right, k]
    ring

/-- The joint error bound of Section 3.1, for an arbitrary event on the rows. -/
theorem collisions (n e : ℕ) (G : List (Mask n) → Prop)
    (guess : List (Mask n × Bit) → Mask n)
    (fit : ∀ l : List (Mask n), l.length = n + e → G l → ∀ x,
      l.map (label (guess (l.map (label x)))) = l.map (label x)) :
    let bound := (Nat.choose (2^n) 2 : ℝ) / 2^n / 2^(n + e)
    (av fun x => tapes (n + e) fun l =>
      if G l ∧ guess (l.map (label x)) ≠ x then 1 else 0) ≤ bound ∧
    bound < 1 / 2^(e + 1) := by
  intro bound
  have formula : bound = 1 / 2 * ((2 : ℝ)^n - 1) * (1 / 2)^(n + e) := by
    unfold bound
    rw [pairs, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
    field_simp
  rw [formula]
  constructor
  · rw [← tapes_comm]
    calc
      _ ≤ tapes (n + e) (fun l => 1 / 2 * av (fun x => Krylov.conflict x l)) := by
        apply tapes_mono
        intro l hl
        by_cases g : G l
        · have q := Krylov.consistent_pairs l guess (fit l hl g)
          have point (x : Mask n) :
              (if G l ∧ guess (l.map (label x)) ≠ x then (1 : ℝ) else 0) =
              1 - (if guess (l.map (label x)) = x then 1 else 0) := by
            simp only [g, true_and, ne_eq]
            split_ifs <;> norm_num
          simp_rw [point]
          rw [ParityPasses.minus, ParityPasses.const]
          linarith
        · simp only [g, false_and, ite_false, ParityPasses.const]
          apply mul_nonneg (by norm_num)
          apply ParityPasses.pos
          intro x
          apply Finset.sum_nonneg
          intro y _
          unfold Krylov.agrees
          split_ifs <;> norm_num
      _ = _ := by
        rw [tapes_mul_left, tapes_comm]
        simp_rw [Krylov.expected_conflicts, ParityPasses.const]
        ring
  · rw [div_pow, one_pow, pow_add, pow_succ]
    field_simp
    linarith

end
end ParityPasses.Estimates
