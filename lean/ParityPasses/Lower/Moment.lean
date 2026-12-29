import ParityPasses.Lower.Truncation

/-!
# Rare endpoints

Fix a test before the scan. To estimate one endpoint, take its cubed likelihood
as the test and compare the initial and final high moments.
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {X Y W Z : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]
variable (D : Channel W Y) (F : Program Y Z) (a : ℕ) (u : Z) (K : ℝ)

variable [Nonempty W] [Nonempty Y]

def moment (f : W → ℝ) (h n : ℕ) :=
  tapes n (fun l => (1 + av (fun w => f w * L D F a u K n (walk F a u l) w))^h)

lemma progress (f : W → ℝ) (h n : ℕ)
    (hk : 1 ≤ K) (hf : ∀ w, 0 ≤ f w) (cap : ∀ w, f w ≤ (2 * K)^3) :
    moment D F a u K f h (n + 1) ≤ rate K h W * moment D F a u K f h n := by
  unfold moment
  simp_rw [update]
  let g := fun x : Fin (n + 1) → Y => walk F a u (List.ofFn x)
  let v := fun x : Fin (n + 1) → Y => incoming D F a u K n (List.ofFn x)
  apply le_trans (merge g v f (fun _ _ =>
    mul_nonneg (B_nonneg D F a u K _ _ _) (D.lo _ _)) hf h)
  change tapes (n + 1) (fun l => (1 + av (fun w => f w * incoming D F a u K n l w))^h) ≤ _
  rw [snoc, ← tapes_mul_left]
  apply tapes_mono; intro l hl
  simp_rw [inc D F a u K n l hl, ← mul_assoc]
  let z := walk F a u l
  have bb : ∀ w, f w * B D F a u K n z w ≤ (2 * K)^4 := by
    intro w
    rw [show 4 = 3 + 1 by rfl, pow_succ]
    apply mul_le_mul (cap w) _ (B_nonneg _ _ _ _ _ _ _ _)
        (by have : 0 < K := (by linarith); positivity)
    exact (B_le D F a u K hk _ _ _).trans (by linarith)
  apply (growth D _ K h
    (fun w => mul_nonneg (hf w) (B_nonneg _ _ _ _ _ _ _ _)) bb).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (one_le_rate K h W))
  apply pow_le_pow_left₀ (add_nonneg zero_le_one
    (pos fun w => mul_nonneg (hf w) (B_nonneg _ _ _ _ _ _ _ _)))
  exact add_le_add_left (mono fun w => mul_le_mul_of_nonneg_left
    (B_le_L D F a u K n z w) (hf w)) _

theorem moment_bound (f : W → ℝ) (h n : ℕ)
    (hk : 1 ≤ K) (hf : ∀ w, 0 ≤ f w) (cap : ∀ w, f w ≤ (2 * K)^3) :
    moment D F a u K f h n ≤ (rate K h W)^n * (1 + av f)^h := by
  induction n with
  | zero =>
    rw [moment, empty, pow_zero, one_mul]
    apply pow_le_pow_left₀ (add_nonneg zero_le_one
      (pos fun w => mul_nonneg (hf w) (L_nonneg _ _ _ _ _ _ _ _)))
    apply add_le_add_left
    exact mono fun w => mul_le_of_le_one_right (hf w) (L_zero_le _ _ _ _ _ _ _)
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (progress D F a u K f h n hk hf cap).trans
      (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (one_le_rate K h W)))

def fourth (f : W → ℝ) := av fun w => f w ^ 4

lemma fourth_ratio_le (f : W → ℝ) (H : ℝ) (hh : 1 ≤ H) (large : H^4 ≤ fourth f) :
    H / 2 * (1 + av (fun w => f w ^ 3)) ≤ 1 + fourth f := by
  have e : av (fun w => 4 * H * f w^3) ≤ av (fun w => H^4 + 3 * f w^4) := by
    apply mono
    intro w
    nlinarith only [mul_nonneg (sq_nonneg (H - f w))
      (add_nonneg (sq_nonneg (H + f w)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (f w))))]
  rw [scale, plus, const, scale] at e
  have le : H ≤ H^4 := by simpa using pow_le_pow_right₀ hh (show 1 ≤ 4 by decide)
  unfold fourth at *
  linarith

omit [Fintype Z] [Nonempty W] in
lemma target (f : W → ℝ) (hf : ∀ w, 0 ≤ f w) (h n : ℕ) (z : Z) :
    Q F a u n z * (1 + av (fun w => f w * L D F a u K n z w))^h ≤
    moment D F a u K f h n := by
  unfold Q moment
  rw [← tapes_mul_right]
  apply tapes_mono; intro l _
  by_cases he : walk F a u l = z
  · rw [if_pos he, he, one_mul]
  rw [if_neg he, zero_mul]
  exact pow_nonneg (add_nonneg zero_le_one
    (pos fun w => mul_nonneg (hf w) (L_nonneg _ _ _ _ _ _ _ _))) _

def stateError (K H : ℝ) (h n : ℕ) (W : Type) [Fintype W] :=
  (rate K h W)^n / (H / 2)^h

/-- A large fourth moment forces a small reference probability for this fixed state. -/
theorem state_bound (n : ℕ) (z : Z) (h : ℕ) (H : ℝ)
    (hk : 1 ≤ K) (hh : 1 ≤ H)
    (bad : H^4 ≤ fourth (L D F a u K n z)) :
    Q F a u n z ≤ stateError K H h n W := by
  let f := fun w => L D F a u K n z w ^ 3
  have hf : ∀ w, 0 ≤ f w := fun _ => pow_nonneg (L_nonneg _ _ _ _ _ _ _ _) _
  have cap : ∀ w, f w ≤ (2 * K)^3 := fun w =>
    pow_le_pow_left₀ (L_nonneg _ _ _ _ _ _ _ _) (L_le D F a u K hk n z w) _
  have g := (target D F a u K f hf h n z).trans (moment_bound D F a u K f h n hk hf cap)
  have e : av (fun w => f w * L D F a u K n z w) = fourth (L D F a u K n z) := by
    apply ext; intro w; unfold f; ring
  rw [e] at g
  have hh' : 0 < H := by linarith
  have af := pos hf
  apply (le_div_iff₀ (by positivity : 0 < (H / 2)^h)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (1 + av f)^h by positivity)
  rw [mul_assoc, ← mul_pow]
  apply le_trans _ g
  apply mul_le_mul_of_nonneg_left _ (Q_nonneg _ _ _ _ _)
  exact pow_le_pow_left₀ (by positivity) (fourth_ratio_le _ H hh bad) _

end
end ParityPasses.Lower
