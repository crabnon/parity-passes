import ParityPasses.Lower.Recovery

/-!
# Explicit estimates with R = 2^r, K = R^80 and H = R^16
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {W Z : Type} [Fintype W] [Fintype Z]

lemma one_add_pow_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : 2 * n * x ≤ 1) :
    (1 + x)^n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have t : 2 * (n : ℝ) * x ≤ 1 := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih t) (by linarith : 0 ≤ 1 + x)).trans
    nlinarith [mul_le_mul_of_nonneg_right t hx]

lemma pow_mono (R : ℝ) (h : 2 ≤ R) {a b : ℕ} (ab : a ≤ b) : R^a ≤ R^b :=
  pow_le_pow_right₀ (by linarith) ab

lemma rate_pow_le_two (R : ℝ) (h : 2 ≤ R) (m r : ℕ)
    (hr : (2 : ℝ)^r = R) (hm : (m : ℝ) ≤ R) (secret : R^1024 ≤ size W) :
    rate (R^80) r W ^ m ≤ 2 := by
  have rr : 0 < R := by linarith
  have sr := lt_of_lt_of_le (by positivity : 0 < R^1024) secret
  have b : rate (R^80) r W ≤ 1 + 1 / R^2 := by
    unfold rate
    rw [hr]
    apply add_le_add le_rfl
    rw [← mul_div_assoc, div_le_div_iff₀ sr (by positivity), one_mul]
    apply le_trans _ secret
    calc
      _ ≤ R * (R * R^80)^8 * R^2 := by gcongr
      _ = R^651 := by ring
      _ ≤ _ := pow_mono _ h (by decide)
  have c : 2 * (m : ℝ) * (1 / R^2) ≤ 1 := by
    field_simp
    nlinarith
  apply (pow_le_pow_left₀ (zero_le_one.trans (one_le_rate _ _ _)) b m).trans
  exact (one_add_pow_le m (1 / R^2) (by positivity) c).trans (by linarith)

lemma intervalError_le (r P m : ℕ) (R : ℝ) (h : 2 ≤ R) (hr : 64 ≤ r) (eq : (2 : ℝ)^r = R)
    (hm : (m : ℝ) ≤ R) (secret : R^1024 ≤ size W) (width : size (Ports Z P) ≤ R^(3 * r)) :
    intervalError W Z P m r (R^80) (R^16) ≤ 2 / R^16 := by
  have rr : 0 < R := by linarith
  have s : 0 < size W := lt_of_lt_of_le (by positivity) secret
  have d : R^(15 * r) ≤ (R^16 / 2)^r := by
    rw [pow_mul]; apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), show R^16 = R^15 * R by ring]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have e : (2 * R^80)^3 ≤ R^243 := by
    rw [mul_pow, ← pow_mul, show R^243 = R^3 * R^(80 * 3) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h _) (by positivity)
  have g : stateError (R^80) (R^16) r m W ≤ R / R^(15 * r) := by
    unfold stateError
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul ((rate_pow_le_two R h m r eq hm secret).trans h) d (by positivity) rr.le
  have j : size (Ports Z P) * ((2 * R^80)^3 * stateError (R^80) (R^16) r m W)
      ≤ 1 / R^16 := by
    apply le_trans (b := R^(3 * r) * (R^243 * (R / R^(15 * r))))
    · apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g (by positivity))
        (by unfold size; positivity) |>.trans
      exact mul_le_mul width (mul_le_mul_of_nonneg_right e (by positivity))
        (by positivity) (by positivity)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [← pow_succ, ← pow_add, ← pow_add]
    exact pow_mono R h (by omega)
  unfold intervalError
  rw [show 2 / R^16 = 1 / R^16 + 1 / R^16 by ring]
  exact add_le_add (by field_simp; exact le_rfl) j

lemma errors_le (r P m : ℕ) (R : ℝ) (h : 2 ≤ R) (hr : 64 ≤ r) (eq : (2 : ℝ)^r = R)
    (hm : (m : ℝ) ≤ R) (hp : (P : ℝ) ≤ R)
    (secret : R^1024 ≤ size W) (width : size (Ports Z P) ≤ R^(3 * r)) :
    size (Index P m) * intervalError W Z P m r (R^80) (R^16) + R^80 / size W ≤
      1 / R := by
  have rr : 0 < R := by linarith
  have s : 0 < size W := lt_of_lt_of_le (by positivity) secret
  have idx : size (Index P m) ≤ R^3 := by
    rw [index_size, show R^3 = R * R^2 by ring]
    gcongr
  have a := intervalError_le r P m R h hr eq hm secret width
  have b : R^80 / size W ≤ 1 / R^13 := by
    rw [div_le_div_iff₀ s (by positivity), one_mul, ← pow_add]
    exact (pow_mono _ h (by decide)).trans secret
  apply le_trans (b := R^3 * (2 / R^16) + 1 / R^13)
  · exact add_le_add ((mul_le_mul_of_nonneg_left a (by unfold size; positivity :
      0 ≤ size (Index P m))).trans (mul_le_mul_of_nonneg_right idx (by positivity))) b
  field_simp
  nlinarith [pow_mono R h (show 2 ≤ 12 by decide)]

variable {n : ℕ}

/-- A machine makes p + 1 passes over the same ordered tape.
The transition may depend on both the pass and the position. -/
theorem bounded_passes (F : Machine (Mask n × Bit) Z) (u : Z) (out : Z → Mask n)
    (p m S r : ℕ) (hr : 64 ≤ r) (secret : 1024 * r ≤ n)
    (samples : m ≤ 2^r) (passes : p + 1 ≤ 2^r) (width : Fintype.card Z ≤ 2^S)
    (budget : (p + 1) * S ≤ r * r) :
    success F u (p + 1) m out ≤ 1 / (2 : ℝ)^r := by
  let R := (2 : ℝ)^r
  have h : 2 ≤ R := by
    unfold R; simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ r by omega)
  have hh : 1 ≤ R := by linarith
  have key : R^1024 ≤ size (Mask n) := by
    rw [size_mask]
    unfold R
    rw [← pow_mul, mul_comm r]
    exact pow_le_pow_right₀ (by norm_num) secret
  have w : size (Ports Z (p + 1)) ≤ R^(3 * r) := by
    have b : size Z ≤ (2 : ℝ)^S := by unfold size; exact_mod_cast width
    rw [ports_size]
    apply le_trans (pow_le_pow_left₀ (pow_nonneg (by unfold size; positivity) (p + 1))
      (pow_le_pow_left₀ (by unfold size; positivity) b (p + 1)) 3)
    unfold R
    simp only [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  have small := errors_le r (p + 1) m R h hr rfl
    (by unfold R; exact_mod_cast samples) (by unfold R; exact_mod_cast passes) key w
  exact (parity_bound F u p m r out (R^80) (R^16)
    (one_le_pow₀ hh) (one_le_pow₀ hh)).trans small

end
end ParityPasses.Lower
