import ParityPasses.Lower.Parameters

/-!
# An unrestricted number of passes

When P exceeds 2^r, the product hypothesis forces so few output states
that counting alone suffices.
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {Z : Type} [Fintype Z] {n : ℕ}

omit [Fintype Z] in
lemma success_empty (F : Machine (Mask n × Bit) Z) (z : Z) (out : Z → Mask n) (P : ℕ) :
    success F z P 0 out = 1 / (2 : ℝ)^n := by
  simp only [success, empty, List.map_nil]
  simp [av, size_mask]

lemma output_bound (F : Machine (Mask n × Bit) Z) (z : Z) (out : Z → Mask n) (P m : ℕ) :
    success F z P m out ≤ size Z / (2 : ℝ)^n := by
  apply le_trans (b := av (fun v => ∑ i, if out i = v then (1 : ℝ) else 0))
  · apply mono; intro v
    rw [← tapes_const (Y := Mask n) m (∑ i, if out i = v then (1 : ℝ) else 0)]
    apply tapes_mono; intro l _
    exact single_le_sum (f := fun i => if out i = v then (1 : ℝ) else 0)
      (fun i _ => by dsimp; split <;> norm_num) (mem_univ _)
  rw [through]
  simp only [av, Finset.sum_ite_eq, mem_univ, ite_true, size_mask, sum_const,
    nsmul_eq_mul, card_univ]
  unfold size
  exact le_of_eq (by ring)

/-- Theorem 2. The restriction is on the product of passes and bits. -/
theorem success_bound (F : Machine (Mask n × Bit) Z) (z : Z) (out : Z → Mask n)
    (P m S r : ℕ) (hp : 0 < P) (hr : 64 ≤ r) (hn : 1024 * r ≤ n)
    (hm : m ≤ 2^r) (hw : Fintype.card Z ≤ 2^S) (budget : P * S ≤ r * r) :
    success F z P m out ≤ 1 / (2 : ℝ)^r := by
  by_cases h : P ≤ 2^r
  · obtain _|p := P
    · omega
    exact bounded_passes F z out p m S r hr hn hm h hw budget
  have small : S < r := by
    by_contra! wide
    have large : r < P := Nat.lt_two_pow_self.trans (lt_of_not_ge h)
    exact (not_lt_of_ge budget) (Nat.mul_lt_mul_of_lt_of_le large wide (by omega))
  refine (output_bound F z out P m).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have count : size Z ≤ (2 : ℝ)^S := by unfold size; exact_mod_cast hw
  apply (mul_le_mul_of_nonneg_right count (by positivity : (0 : ℝ) ≤ 2^r)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem necessary (F : Machine (Mask n × Bit) Z) (z : Z) (out : Z → Mask n)
    (P m S r : ℕ) (hp : 0 < P) (hr : 64 ≤ r) (hn : 1024 * r ≤ n)
    (hm : m ≤ 2^r) (hw : Fintype.card Z ≤ 2^S) (ok : 1 / 2 < success F z P m out) :
    n ≤ S ∧ r * r < P * S := by
  have wide : n ≤ S := by
    by_contra! h
    have a := ok.trans_le (output_bound F z out P m)
    rw [lt_div_iff₀ (by positivity)] at a
    have b : size Z ≤ (2 : ℝ)^S := by unfold size; exact_mod_cast hw
    have c := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show S + 1 ≤ n from h)
    rw [pow_succ] at c; linarith
  refine ⟨wide, ?_⟩
  by_contra! b
  have a := ok.trans_le (success_bound F z out P m S r hp hr hn hm hw b)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at a
  have e := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ r by omega)
  norm_num at e
  linarith

end
end ParityPasses.Lower
