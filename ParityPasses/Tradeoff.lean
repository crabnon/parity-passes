import ParityPasses.Samples
import ParityPasses.Lower.Bound
import ParityPasses.Upper.Bounds
import Mathlib.Data.Nat.Lattice

/-!
# The minimum number of bits

The upper bound first supplies a witness, so the infimum in the definition of
`space` is attained. Only the last step divides by the number of passes.
-/

namespace ParityPasses

open Finset

/-- Fixing the random choices. A finite mixture cannot outperform its best program. -/
theorem fix_coins {ι : Type} [Fintype ι] [Nonempty ι] {n P m S : ℕ}
    (weight score : ι → ℝ) (nonneg : ∀ i, 0 ≤ weight i)
    (total : ∑ i, weight i = 1) (program : ∀ i, feasible n P m S (score i)) :
    feasible n P m S (∑ i, weight i * score i) := by
  obtain ⟨j, _, best⟩ := univ.exists_max_image score univ_nonempty
  obtain ⟨Z, inst, F, z, out, width, ok⟩ := program j
  refine ⟨Z, inst, F, z, out, width, le_trans ?_ ok⟩
  calc
    _ ≤ ∑ i, weight i * score j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (best i hi) (nonneg i)
    _ = score j := by rw [← sum_mul, total, one_mul]

/-- The minimum is attained whenever we have at least n + 1 examples. -/
theorem space_spec (n P m : ℕ) (hn : 16 ≤ n) (hp : 0 < P) (hm : n + 1 ≤ m) :
    IsLeast {S | feasible n P m S (2 / 3)} (space n P m) ∧
    P * space n P m ≤ 360 * (P * n + n * n) := by
  obtain ⟨S, cost, Z, inst, F, z, out, width, ok⟩ := Krylov.all_passes n P m 1 hn (by decide) hp hm
  let A := {T | feasible n P m T (2 / 3)}
  have mem : S ∈ A :=
    ⟨Z, inst, F, z, out, width, le_trans (by norm_num) ok⟩
  exact ⟨⟨Nat.sInf_mem ⟨S, mem⟩, fun _ h => Nat.sInf_le h⟩,
    (Nat.mul_le_mul_left P (Nat.sInf_le mem)).trans cost⟩

/-- At the stated success threshold, one extra sample is necessary and sufficient. -/
theorem sample_threshold (n P m : ℕ) (hn : 3 ≤ n) (hp : 0 < P) :
    (∃ S, feasible n P m S (2 / 3)) ↔ n + 1 ≤ m := by
  constructor
  · rintro ⟨S, ok⟩
    exact Samples.necessary hn ok
  · intro hm
    obtain ⟨Z, inst, F, z, out, width, ok⟩ := Krylov.one_pass P m 1 hp hm
    exact ⟨_, Z, inst, F, z, out, width, le_trans (by norm_num) ok⟩

/-- The two lower bounds hold for every program with success above one half.
The factor 4194304 is 2048², from replacing ⌊n/1024⌋ by n/2048. -/
theorem necessary {n P m S : ℕ} {q : ℝ} (hn : 65536 ≤ n) (hp : 0 < P)
    (hm : m ≤ 2^(n / 1024)) (hq : 1 / 2 < q) (ok : feasible n P m S q) :
    n ≤ S ∧ n * n < 4194304 * (P * S) := by
  obtain ⟨Z, inst, F, z, out, width, prob⟩ := ok
  obtain ⟨wide, product⟩ := Lower.necessary F z out P m S (n / 1024) hp
    (by omega) (by omega) hm width (hq.trans_le prob)
  have scale : n ≤ 2048 * (n / 1024) := by omega
  exact ⟨wide, by nlinarith [Nat.mul_le_mul scale scale]⟩

/-- Theorem 1. Both comparison constants are independent of P and m. -/
theorem tradeoff (n P m : ℕ) (hn : 65536 ≤ n) (hp : 0 < P)
    (hl : n + 1 ≤ m) (hu : m ≤ 2^(n / 1024)) :
    ((n : ℝ) + (n : ℝ)^2 / P) / 4194305 ≤ space n P m ∧
    (space n P m : ℝ) ≤ 360 * ((n : ℝ) + (n : ℝ)^2 / P) := by
  obtain ⟨least, upper⟩ := space_spec n P m (by omega) hp hl
  obtain ⟨wide, product⟩ := necessary hn hp hu (by norm_num) least.1
  have lower : P * n + n * n ≤ 4194305 * (P * space n P m) := by
    nlinarith [Nat.mul_le_mul_left P wide]
  have hP : (0 : ℝ) < P := by exact_mod_cast hp
  have lo : (P : ℝ) * n + n * (n : ℝ) ≤ 4194305 * (P * (space n P m : ℝ)) := by
    exact_mod_cast lower
  have hi : (P : ℝ) * space n P m ≤ 360 * (P * (n : ℝ) + n * (n : ℝ)) := by
    exact_mod_cast upper
  constructor <;> field_simp <;> linarith

end ParityPasses
