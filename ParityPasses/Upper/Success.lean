import Mathlib.Algebra.Ring.GeomSum
import ParityPasses.Upper.Stream
import ParityPasses.Upper.Collisions

/-!
# From two rank bounds and a collision count to success

Bound each rank failure separately. Average the collision count over all
row lists, including those on which a rank test fails.
-/

namespace ParityPasses.Krylov

open Finset Matrix
open scoped Classical
noncomputable section

variable {n r d k : ℕ}
variable {e : ℕ}
variable (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n)

def rawRows := List.ofFn (fun i => A i) ++ List.ofFn (fun i => C i)

def flag (S : Finset (Mat n)) (B : Mat n) : ℝ := if B ∈ S then 1 else 0

lemma mean_flag (S : Finset (Mat n)) : av (flag S) = frac S := by
  rw [av, frac, size, show Fintype.card (Mat n) = (2^n)^n from card_matrix _ _]
  simp only [flag, ← sum_filter]
  have eq : univ.filter (fun B => B ∈ S) = S := by ext; simp
  simp [eq]

lemma mean_transpose (S : Finset (Mat n)) : av (fun B => flag S Bᵀ) = frac S := by
  let E : Mat n ≃ Mat n := ⟨transpose, transpose, transpose_transpose, transpose_transpose⟩
  exact (ParityPasses.equiv E (flag S)).symm.trans (mean_flag _)

lemma average_rows (n e : ℕ) (f : List (Mask n) → ℝ) :
    tapes (n + e) f = av (fun B : Mat n => av (fun D : Obs n e => f (rawRows B D))) := by
  rw [concat]
  unfold tapes
  rw [ParityPasses.equiv Matrix.of.symm]
  apply ParityPasses.ext; intro B
  rw [ParityPasses.equiv Matrix.of.symm]
  rfl

def hit (d e : ℕ) (l : List (Mask n)) : ℝ :=
  if output (ParityPasses.origin (online U d e) (initial U d e) (l.map (label x)) (2 * d + d)) = x
    then 1 else 0

lemma certified (d : ℕ) (hd : 0 < d) (he : 0 < n + e) :
    1 ≤ av (fun x => hit U x d e (rawRows A C)) +
      (1 / 2) * av (fun x => conflict x (rawRows A C)) +
      flag (bad d (kernel U)) A + flag (bad d (kernel U)) Aᵀ := by
  have g : 0 ≤ av (fun x => conflict x (rawRows A C)) := by
    apply ParityPasses.pos; intro x
    apply sum_nonneg; intro i _; unfold agrees; split_ifs <;> norm_num
  have j : 0 ≤ av (fun x => hit U x d e (rawRows A C)) := by
    apply ParityPasses.pos; intro x; unfold hit; split <;> norm_num
  unfold flag
  split_ifs <;> try linarith
  rw [add_zero, add_zero]
  let f := fun x => output
    (origin (online U d e) (initial U d e) (tape A C x) (2 * d + d))
  have fit (x : Mask n) (b : Mask n) (hb : b ∈ rawRows A C) : b ⬝ᵥ f x = b ⬝ᵥ x := by
    have z := result U A C x d hd he (by assumption) (by assumption)
    simp only [rawRows, List.mem_append, List.mem_ofFn] at hb
    rcases hb with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact congrFun z.1 i
    · exact congrFun z.2 i
  apply consistent_pairs (rawRows A C)
    (fun l => output (origin (online U d e) (initial U d e) l (2 * d + d)))
  intro x
  apply List.map_congr_left
  intro b hb
  change label (f x) b = label x b
  rw [label_eq, label_eq, fit x b hb]

theorem success_of_rank (d e : ℕ) (hd : 0 < d) (he : 0 < n + e) :
    1 - 1 / 2 * (1 / (2 : ℝ)^e) - 2 * frac (bad d (kernel U)) ≤
    success (online U d e) (initial U d e) (2 * d + d) (n + e) output := by
  have j := ParityPasses.mono (fun B : Mat n => ParityPasses.mono
      (fun D : Obs n e => certified U B D d hd he))
  have w := ParityPasses.upper (fun x : Mask n => ambiguous x e)
  change _ ≤ av (fun y : Mask n => tapes (n + e) (hit U y d e))
  rw [← tapes_comm, average_rows] at w ⊢
  simp only [ParityPasses.const, ParityPasses.plus, ParityPasses.scale, mean_flag,
    mean_transpose] at j
  linarith

lemma geometric_bound (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : a ≤ b) (one : b < 1)
    (d : ℕ) (hd : 1 ≤ d) :
    ∑ r ∈ Ico 1 d, a^r ≤ b / (1 - b) := by
  apply le_trans (b := ∑ r ∈ Ico 1 d, b^r)
  · exact sum_le_sum fun i _ => pow_le_pow_left₀ ha hb i
  rw [sum_Ico_eq_sub _ hd, le_div_iff₀ (by linarith), sub_mul, geom_sum_mul_neg]
  simp only [range_one, sum_singleton, pow_zero]
  linarith [pow_nonneg (ha.trans hb) d]

/-- The orbit estimate uses only the density bound on W. -/
theorem orbit_of_density (W : Finset (Mask n)) (d k : ℕ) (hd : 1 ≤ d) (hk : 2 ≤ k)
    (rate : (W.card : ℝ) / 2^n ≤ 1 / 2^k) :
    frac (bad d W) ≤ (2 : ℝ)^n / 2^(k * d) + 2 / (2^k - 2) := by
  apply (orbit_bound d W).trans
  have a : (4 : ℝ) ≤ 2^k := by
    have t := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    norm_num at t; exact t
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) rate d) (by positivity))
    rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul]
  · simp only [← mul_pow]
    have z := mul_le_mul_of_nonneg_right rate (by norm_num : (0 : ℝ) ≤ 2)
    rw [div_mul_eq_mul_div 1, one_mul] at z
    apply le_trans (geometric_bound _ (by positivity) _ z
        (by rw [div_lt_iff₀ (by positivity)]; linarith) d hd)
    apply le_of_eq
    have h : 2^k - (2 : ℝ) ≠ 0 := by linarith
    have g : 1 - 2 / (2 : ℝ)^k ≠ 0 := by
      apply ne_of_gt; rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
    field_simp

theorem success_lower_bound (d e : ℕ) (hd : 0 < d) (he : 0 < n + e) (hk : 2 ≤ k)
    (hs : Function.Surjective U.mulVec) :
    1 - 1 / 2 * (1 / (2 : ℝ)^e) - 2 * ((2 : ℝ)^n / 2^(k * d) + 2 / (2^k - 2)) ≤
    success (online U d e) (initial U d e) (2 * d + d) (n + e) output := by
  apply le_trans _ (success_of_rank U d e hd he)
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact orbit_of_density _ d k hd hk (kernel_density U hs)

theorem success_tuned (e : ℕ) (h : k ≤ n) (hk : 8 ≤ k) (d : ℕ) (hd : 2 * n ≤ k * d) :
    39 / 40 - 1 / 2 * (1 / (2 : ℝ)^e) ≤
      success (online (selectRows h) d e) (initial (selectRows h) d e)
        (2 * d + d) (n + e) output := by
  have dpos : 0 < d := Nat.pos_of_ne_zero (fun z => by rw [z, mul_zero] at hd; omega)
  apply le_trans _ (success_lower_bound (selectRows h) d e dpos (by omega) (by omega) (selects h))
  have a : (256 : ℝ) ≤ 2^k := by
    have t := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    norm_num at t; exact t
  have b : (2 : ℝ)^n / 2^(k * d) ≤ 1 / 256 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have g := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show n + 8 ≤ k * d by omega)
    rw [pow_add] at g; norm_num at g; exact g
  have c : (2 : ℝ) / (2^k - 2) ≤ 2 / 254 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

end
end ParityPasses.Krylov
