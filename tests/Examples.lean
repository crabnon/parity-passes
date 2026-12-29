import ParityPasses

/-!
# Endpoints of the examples on pages 1 and 2

Use the library at both ends of the sample range. Outside that range
we give an explicit sample count at which n bits suffice in one pass.
-/

open ParityPasses

set_option autoImplicit false

namespace Endpoints

theorem square_root (n : ℕ) (hn : 2^16 ≤ n) :
    let P := ⌈Real.sqrt n⌉₊
    (n : ℝ) ^ (3 / 2 : ℝ) / 8388610 ≤ space n P (2 ^ (n / 1024)) ∧
    (space n P (n + 1) : ℝ) ≤ 720 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h := Examples.sample_range n hn
  exact ⟨(Examples.square_root n _ hn h le_rfl).1, (Examples.square_root n _ hn le_rfl h).2⟩

theorem linear (n m : ℕ) (hn : 2^16 ≤ n) (lo : n < m) (hi : m ≤ 2 ^ (n / 1024)) :
    n ≤ space n n m ∧ space n n m ≤ 720 * n ∧
    ∀ P S C, 0 < P → feasible n P m S (2 / 3) → S ≤ C * n → n < 2^22 * C * P := by
  obtain ⟨a, b⟩ := Examples.linear n m hn lo hi
  exact ⟨a, b, fun P S C hp ok bits => Examples.many_passes n m P S C hn hp hi bits ok⟩

private lemma miss (n m : ℕ) (hm : 3 * n * 2^n ≤ m) :
    (n : ℝ) * (1 - 1 / (2 : ℝ)^n)^m ≤ 1 / 3 := by
  let u := 1 / (2 : ℝ)^n
  have h : 0 ≤ u := by unfold u; positivity
  have hu : u ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have hn : 3 * (n : ℝ) ≤ (m : ℝ) * u := by
    unfold u
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact_mod_cast hm
  have prod : 3 * (n : ℝ) * (1 - u)^m ≤ 1 := calc
    _ ≤ (1 + u)^m * (1 - u)^m := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hu) _)
      exact (hn.trans (le_add_of_nonneg_left zero_le_one)).trans
        (one_add_mul_le_pow (by linarith : -2 ≤ u) m)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg u])
  change (n : ℝ) * (1 - u)^m ≤ _
  linarith

/-- With enough samples, output counting gives the exact one-pass optimum. -/
theorem long_tape (n m : ℕ) (hm : 3 * n * 2^n ≤ m) :
    IsLeast {S | feasible n 1 m S (2 / 3)} n := by
  constructor
  · obtain ⟨Z, inst, F, u, out, width, ok⟩ := Examples.collect n m
    exact ⟨Z, inst, F, u, out, width, le_trans (by linarith [miss n m hm]) ok⟩
  · rintro S ⟨Z, _, F, u, out, width, ok⟩
    by_contra! h
    have a := ok.trans (Lower.output_bound F u out 1 m)
    rw [le_div_iff₀ (by positivity)] at a
    have b : size Z ≤ (2 : ℝ)^S := by unfold size; exact_mod_cast width
    have c := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show S + 1 ≤ n from h)
    rw [pow_succ] at c
    linarith [show (0 : ℝ) < 2^S by positivity]

#print axioms square_root
#print axioms linear
#print axioms long_tape

end Endpoints
