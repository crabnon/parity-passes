import ParityPasses.Parity

/-!
# One fresh row and the growth of a high moment
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {Y W : Type} [Fintype Y] [Fintype W]

def gap (D : Channel W Y) (f : W → ℝ) (y : Y) :=
  av (fun w => f w * (D.d y w - 1))

lemma parseval (D : Channel W Y) (f : W → ℝ) :
    av (fun y => gap D f y ^ 2) = av (fun w => f w ^ 2) / size W := by
  have eq : ∀ y, gap D f y ^ 2 = av (fun v => av (fun w =>
      (f v * f w) * ((D.d y v - 1) * (D.d y w - 1)))) := by
    intro y
    rw [sq, gap, ← right]
    apply ext; intro v; rw [← scale]
    apply ext; intro w; ring
  simp_rw [eq]
  rw [commute]
  have t : ∀ v, av (fun y => av (fun w =>
      (f v * f w) * ((D.d y v - 1) * (D.d y w - 1)))) = f v ^ 2 / size W := by
    intro v; rw [commute]
    simp only [scale, D.orth, mul_ite, mul_one, mul_zero]
    rw [one v (fun w => f v * f w), sq]
  simp_rw [t]
  simp only [av, ← sum_div_const]

/-- For |u| ≤ 1 and j ≥ 2, the monomial u^j is at most u². -/
lemma binomial_bound (h : ℕ) (u : ℝ) (lo : -1 ≤ u) (hi : u ≤ 1) :
    (1 + u)^h ≤ 1 + h * u + (2 : ℝ)^h * u^2 := by
  suffices sharp : (1 + u)^h ≤ 1 + h * u + ((2 : ℝ)^h - 1 - h) * u^2 by
    nlinarith only [sharp, mul_nonneg (show 0 ≤ 1 + (h : ℝ) by positivity) (sq_nonneg u)]
  induction h with
  | zero => simp
  | succ h ih =>
    have coef : 0 ≤ (2 : ℝ)^h - 1 - h := by
      have : (h : ℝ) + 1 ≤ 2^h := by
        exact_mod_cast (show h + 1 ≤ 2^h from Nat.lt_two_pow_self)
      linarith
    rw [pow_succ, pow_succ (2 : ℝ), Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + u)).trans
    nlinarith only [mul_nonneg (mul_nonneg coef (sq_nonneg u)) (sub_nonneg.mpr hi)]

lemma pow_shift (h : ℕ) {a d : ℝ} (ha : 1 ≤ a) (lo : -a ≤ d) (hi : d ≤ a) :
    (a + d)^h ≤ (1 + h / a * d + (2 : ℝ)^h * d^2) * a^h := by
  have pa : 0 < a := by linarith
  have b := binomial_bound h (d / a) ((le_div_iff₀ pa).2 (by linarith))
    ((div_le_iff₀ pa).2 (by linarith))
  have small : (d / a)^2 ≤ d^2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ ha)
  calc
    _ = (1 + d / a)^h * a^h := by rw [← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ pa.ne']
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_right (b.trans _) (by positivity)
      gcongr

variable [Nonempty W] [Nonempty Y]

def rate (K : ℝ) (h : ℕ) (W : Type) [Fintype W] :=
  1 + (2 : ℝ)^h * ((2 * K)^8 / size W)

lemma one_le_rate (K : ℝ) (h : ℕ) (W : Type) [Fintype W] : 1 ≤ rate K h W := by
  unfold rate size
  exact le_add_of_nonneg_right (by positivity)

/-- Under the reference law the first-order term cancels. Parseval bounds the remainder. -/
theorem growth (D : Channel W Y) (f : W → ℝ) (K : ℝ) (h : ℕ)
    (lo : ∀ w, 0 ≤ f w) (hi : ∀ w, f w ≤ (2 * K)^4) :
    av (fun y => (1 + av (fun w => f w * D.d y w))^h) ≤
    rate K h W * (1 + av f)^h := by
  have hf := pos lo
  have centered : av (gap D f) = 0 := by
    unfold gap
    rw [commute]
    simp only [scale, minus, D.prob, const, sub_self, mul_zero]
  have g : av (fun y => gap D f y ^ 2) ≤ (2 * K)^8 / size W := by
    rw [parseval]
    apply div_le_div_of_nonneg_right _ (size_pos W).le
    apply upper
    intro w
    exact (pow_le_pow_left₀ (lo w) (hi w) 2).trans_eq (by ring)
  have point : ∀ y, (1 + av (fun w => f w * D.d y w))^h ≤
      (1 + h / (1 + av f) * gap D f y + 2^h * (gap D f y)^2) * (1 + av f)^h := by
    intro y
    have nn := pos (fun w => mul_nonneg (lo w) (D.lo y w))
    have lim : av (fun w => f w * D.d y w) ≤ 2 * av f := by
      rw [← scale]
      apply mono
      intro w
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (D.hi y w) (lo w)
    have eq : gap D f y = av (fun w => f w * D.d y w) - av f := by
      simp only [gap, mul_sub, mul_one, minus]
    rw [show 1 + av (fun w => f w * D.d y w) = 1 + av f + gap D f y by linarith]
    exact pow_shift h (by linarith) (by linarith) (by linarith)
  apply (mono point).trans
  rw [right, plus, plus, const, scale, centered, mul_zero, add_zero, scale, rate]
  gcongr

end
end ParityPasses.Lower
