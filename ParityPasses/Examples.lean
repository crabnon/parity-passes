import ParityPasses.Tradeoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Examples from the introduction

We check that the sample range is nonempty and specialize the space bound
to square-root and linear pass counts. The last example uses one pass
with no upper bound on the number of samples.
-/

namespace ParityPasses.Examples

open Finset Matrix
open scoped Classical
noncomputable section

/-- The sample range in Theorem 1 is nonempty. -/
lemma sample_range (n : ℕ) (hn : 65536 ≤ n) : n + 1 ≤ 2 ^ (n / 1024) := by
  have grow (r : ℕ) (hr : 64 ≤ r) : 1024 * (r + 1) ≤ 2 ^ r := by
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r _ ih =>
      rw [pow_succ]
      omega
  exact le_trans (by omega) (grow (n / 1024) (by omega))

/-- Taking the ceiling of √n passes gives space of order n^(3/2). -/
theorem square_root (n m : ℕ) (hn : 65536 ≤ n) (lo : n + 1 ≤ m) (hi : m ≤ 2 ^ (n / 1024)) :
    let P := ⌈Real.sqrt n⌉₊
    (n : ℝ) ^ (3 / 2 : ℝ) / 8388610 ≤ space n P m ∧
    (space n P m : ℝ) ≤ 720 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  intro P
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have u := Real.one_le_sqrt.mpr h
  have sq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)
  have lower : Real.sqrt n ≤ (P : ℝ) := Nat.le_ceil _
  have upper : (P : ℝ) ≤ 2 * Real.sqrt n := by
    have a : (P : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hp : 0 < (P : ℝ) := by linarith
  have power : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by linarith : (0 : ℝ) < n), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have mid : (n : ℝ) * Real.sqrt n * Real.sqrt n = (n : ℝ)^2 := by
    rw [mul_assoc, ← pow_two, sq, pow_two]
  have low : (n : ℝ) * Real.sqrt n / 2 ≤ (n : ℝ)^2 / P := by
    rw [le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ (n : ℝ) * Real.sqrt n), mid]
  have high : (n : ℝ)^2 / P ≤ (n : ℝ) * Real.sqrt n := by
    rw [div_le_iff₀ hp, ← mid]
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  obtain ⟨a, b⟩ := tradeoff n P m hn (Nat.cast_pos.mp hp) lo hi
  rw [power]
  constructor
  · linarith
  · nlinarith

/-- With as many passes as coordinates, the minimum is linear. -/
theorem linear (n m : ℕ) (hn : 65536 ≤ n) (lo : n + 1 ≤ m) (hi : m ≤ 2 ^ (n / 1024)) :
    n ≤ space n n m ∧ space n n m ≤ 720 * n := by
  have hn' : 0 < n := by omega
  obtain ⟨least, cost⟩ := space_spec n n m (by omega) hn' lo
  refine ⟨(necessary hn hn' hi (by norm_num) least.1).1, ?_⟩
  apply le_of_mul_le_mul_left _ hn'
  nlinarith

/-- Linear storage in the theorem's range requires linearly many passes. -/
theorem many_passes (n m P S C : ℕ) (hn : 65536 ≤ n) (hp : 0 < P)
    (hi : m ≤ 2 ^ (n / 1024)) (bits : S ≤ C * n) (ok : feasible n P m S (2 / 3)) :
    n < 4194304 * C * P := by
  have q := (necessary hn hp hi (by norm_num) ok).2
  by_contra! h
  nlinarith only [q, Nat.mul_le_mul_left P bits, Nat.mul_le_mul_right n h]

variable {n : ℕ}

private def missed (a : Mask n) (rows : List (Mask n)) : ℝ := if a ∈ rows then 0 else 1

private lemma miss_probability (a : Mask n) (m : ℕ) :
    tapes m (missed a) = (1 - 1 / (2 : ℝ)^n)^m := by
  have one_row : av (fun y => missed a [y]) = 1 - 1 / (2 : ℝ)^n := by
    have eq : ∀ y, missed a [y] = 1 - (if a = y then (1 : ℝ) else 0) := by
      intro y
      simp only [missed, List.mem_singleton]
      split <;> norm_num
    simp only [eq, ParityPasses.minus, ParityPasses.const]
    rw [← size_mask]
    congr 1
    simp [av]
  induction m with
  | zero => simp [empty, missed]
  | succ m ih =>
    rw [snoc]
    have eq : ∀ l y, missed a (l ++ [y]) = missed a l * missed a [y] := by
      intro l y
      simp only [missed, List.mem_append, List.mem_singleton]
      split_ifs <;> simp_all
    simp only [eq, scale, one_row, tapes_mul_right, ih, pow_succ]

private def units (n : ℕ) : Machine (Mask n × Bit) (Mask n) :=
  fun _ _ z y i => if y.1 = Pi.single i 1 then y.2 else z i

private lemma stored (x z : Mask n) (i : Fin n) (rows : List (Mask n)) (j : ℕ)
    (h : Pi.single i 1 ∈ rows ∨ z i = x i) :
    walk (units n 0) j z (rows.map (label x)) i = x i := by
  induction rows generalizing j z with
  | nil => simpa [walk] using h
  | cons a l ih =>
    rw [List.map_cons, walk]
    apply ih
    by_cases ha : a = Pi.single i 1
    · right
      simp [units, label, ha, dotProduct_single]
    · simpa [units, label, ha, Ne.symm ha] using h

/-- The unit-vector strategy uses n state bits on a single pass. -/
theorem collect (n m : ℕ) : feasible n 1 m n (1 - n * (1 - 1 / (2 : ℝ)^n)^m) := by
  refine ⟨Mask n, inferInstance, units n, 0, id, ?_, ?_⟩
  · simp [Mask, Bit, ZMod.card]
  unfold success
  rw [← ParityPasses.const (X := Mask n) (1 - n * (1 - 1 / (2 : ℝ)^n)^m)]
  apply ParityPasses.mono
  intro x
  let miss := fun (l : List (Mask n)) => ∑ i : Fin n, missed (Pi.single i 1) l
  have total : tapes m miss = n * (1 - 1 / (2 : ℝ)^n)^m := by
    unfold miss
    rw [tapes_sum]
    simp [miss_probability]
  have bound : 1 - n * (1 - 1 / (2 : ℝ)^n)^m = tapes m (fun l => 1 - miss l) := by
    rw [← total, tapes, tapes, ParityPasses.minus, ParityPasses.const]
  rw [bound]
  apply tapes_mono
  intro rows _
  have nn : ∀ i : Fin n, 0 ≤ missed (Pi.single i 1) rows := by
    intro i
    unfold missed
    split <;> norm_num
  split
  · have h : 0 ≤ miss rows := sum_nonneg (fun i _ => nn i)
    linarith
  · rename_i bad
    have absent : ∃ i : Fin n, (Pi.single i 1 : Mask n) ∉ rows := by
      by_contra! all
      apply bad
      funext i
      exact stored x 0 i _ 0 (Or.inl (all i))
    obtain ⟨i, hi⟩ := absent
    have q : missed (Pi.single i 1) rows ≤ miss rows :=
      single_le_sum (fun k _ => nn k) (mem_univ i)
    rw [missed, if_neg hi] at q
    linarith

end
end ParityPasses.Examples
