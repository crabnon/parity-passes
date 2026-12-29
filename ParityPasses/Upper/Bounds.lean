import ParityPasses.Upper.Success

/-!
# Padding, a short tape for small pass counts, and the choice of block size
-/

namespace ParityPasses

open scoped Classical
noncomputable section

variable {Y Z : Type} {n : ℕ}

def pad (F : Machine Y Z) (P m : ℕ) : Machine Y Z :=
  fun i j z y => if i < P ∧ j < m then F i j z y else z

lemma walk_pad_skip (F : Machine Y Z) (i j a b : ℕ) (z : Z) (l : List Y) (h : a ≤ i ∨ b ≤ j) :
    walk (pad F a b i) j z l = z := by
  induction l generalizing j z with
  | nil => rfl
  | cons y l ih =>
    rw [walk, ih _ _ (by omega)]
    exact if_neg (by omega)

lemma walk_pad_take (F : Machine Y Z) (i j a b : ℕ) (z : Z) (l : List Y)
    (h : i < a) (g : j + l.length ≤ b) : walk (pad F a b i) j z l = walk (F i) j z l := by
  induction l generalizing j z with
  | nil => rfl
  | cons y l ih =>
    rw [List.length_cons] at g
    rw [walk, walk, ih _ _ (by omega)]
    simp only [pad, if_pos (show i < a ∧ j < b by omega)]

lemma origin_pad (F : Machine Y Z) (z : Z) (p m P : ℕ) (l r : List Y) (g : l.length = m) :
    origin (pad F p m) z (l ++ r) P = origin F z l (min P p) := by
  induction P with
  | zero => simp [origin_zero]
  | succ i ih =>
    rw [origin_succ, ih]
    by_cases h : i < p
    · rw [min_eq_left h.le, min_eq_left h, origin, walk_append,
        walk_pad_skip _ _ _ _ _ _ _ (Or.inr (by omega)),
        walk_pad_take _ _ _ _ _ _ _ h (by omega)]
    rw [walk_pad_skip _ _ _ _ _ _ _ (Or.inl (by omega)),
        min_eq_right (by omega), min_eq_right (by omega)]

lemma padded (F : Machine (Mask n × Bit) Z) (z : Z) (out : Z → Mask n) (p m P M : ℕ)
    (hp : p ≤ P) (hm : m ≤ M) :
    success (pad F p m) z P M out = success F z p m out := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  apply ParityPasses.ext; intro x
  rw [concat]
  apply tapes_congr; intro l hl
  simp only [List.map_append, origin_pad F z p m P (l.map (label x)) _
      (by rw [List.length_map, hl]), min_eq_right hp, tapes_const]

def record (m : ℕ) : Machine Y (Fin m → Y) :=
  fun _ j z y i => if i.val = j then y else z i

lemma snapshot (m : ℕ) (z : Fin m → Y) (l : List Y) (h : l.length = m) :
    List.ofFn (origin (record m) z l 1) = l := by
  have s (j : ℕ) (hj : j ≤ m) :
      walk (record m 0) 0 z (l.take j) =
        fun i => if t : i.val < j then l[i.val]'(by omega) else z i := by
    induction j with
    | zero => simp [walk]
    | succ j ih =>
      rw [List.take_succ_eq_append_getElem (by omega), walk_append, ih (by omega)]
      rw [List.length_take, min_eq_left (by omega), Nat.zero_add, walk, walk]
      funext i
      by_cases e : i.val = j
      · simp [record, e]
      simp only [record, if_neg e]
      split_ifs <;> first | rfl | omega
  have a := s m le_rfl
  rw [List.take_of_length_le (by omega)] at a
  rw [origin, origin, a]
  apply List.ext_getElem
  · simp [h]
  intro i h1 h2
  simp [List.getElem_ofFn]
end

open Finset Matrix
namespace Krylov
open scoped Classical
noncomputable section

variable {n d k : ℕ}

theorem space_bound (hn : 16 ≤ n) (hk : 8 ≤ k) (kle : k ≤ n) (hd : k * d ≤ 3 * n) :
    bits n d k 8 ≤ 30 * n * k := by
  have w : k * k + 8 * k + k + 8 ≤ 4 * k * k := by nlinarith
  have x := Nat.mul_le_mul_left (2 * d) w
  have y := Nat.mul_le_mul_right (8 * k) hd
  unfold bits
  nlinarith

lemma tuning (P : ℕ) (hn : 16 ≤ n) (hp : 24 ≤ P) :
    ∃ k d, 8 ≤ k ∧ k ≤ n ∧ 2 * n ≤ k * d ∧ 2 * d + d ≤ P ∧
      P * bits n d k 8 ≤ 360 * (P * n + n * n) := by
  let k := 8 + 12 * n / P
  have lo : 8 ≤ k := Nat.le_add_right _ _
  have hi : k ≤ n := by
    have g : 24 * (12 * n / P) ≤ 12 * n :=
      (Nat.mul_le_mul_right _ hp).trans (Nat.mul_div_le _ _)
    unfold k; omega
  let d := 2 * n / k + 1
  have pos : 0 < k := by omega
  have length : 2 * n ≤ k * d := (Nat.lt_mul_div_succ _ pos).le
  have large : 12 * n ≤ k * P := by
    unfold k
    nlinarith [Nat.lt_mul_div_succ (12 * n) (show 0 < P by omega)]
  have small : k * P ≤ 8 * P + 12 * n := by
    unfold k
    nlinarith [Nat.div_mul_le_self (12 * n) P]
  have fit : k * d ≤ 3 * n := by unfold d; nlinarith [Nat.mul_div_le (2 * n) k]
  refine ⟨k, d, lo, hi, length, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ pos
    nlinarith
  apply (Nat.mul_le_mul_left _ (space_bound hn lo hi fit)).trans
  nlinarith [Nat.mul_le_mul_left n small]

/-- Store the labelled prefix and solve its equations in the output function. -/
theorem one_pass (P m e : ℕ) (hp : 0 < P) (hm : n + e ≤ m) :
    feasible n P m ((n + 1) * (n + e)) (1 - 1 / 2 * (1 / (2 : ℝ)^e)) := by
  let F := record (Y := Mask n × Bit) (n + e)
  let z : Fin (n + e) → Mask n × Bit := fun _ => (0, 0)
  let out := fun w : Fin (n + e) → Mask n × Bit => solve (List.ofFn w)
  refine ⟨_, inferInstance, pad F 1 (n + e), z, out, ?_, ?_⟩
  · simp [Mask, Bit, ZMod.card, pow_add, pow_mul]
  rw [padded F z out _ _ _ _ hp hm]
  apply le_trans (solve_success n e)
  apply ParityPasses.mono
  intro x
  apply tapes_mono
  intro l hl
  unfold out F
  rw [snapshot _ _ _ (by rw [List.length_map, hl])]

/-- An explicit space budget with the same success guarantee for every pass count. -/
theorem all_passes (n P m e : ℕ) (hn : 16 ≤ n) (he : e ≤ 8) (hp : 0 < P) (hm : n + e ≤ m) :
    ∃ S, P * S ≤ 360 * (P * n + n * n) ∧ feasible n P m S (39 / 40 - 1 / 2 * (1 / (2 : ℝ)^e)) := by
  by_cases hl : 24 ≤ P
  · obtain ⟨k, d, hk, le, hd, within, b⟩ := tuning P hn hl
    let V := selectRows le
    have cap : bits n d k e ≤ bits n d k 8 := by unfold bits; gcongr
    refine ⟨_, (Nat.mul_le_mul_left P cap).trans b, _, inferInstance,
      pad (online V d e) (2 * d + d) (n + e), initial V d e, output,
      (width _ _ _ _).le, ?_⟩
    rw [padded _ _ _ _ _ _ _ within hm]
    exact success_tuned e le hk d hd
  obtain ⟨Z, inst, F, z, out, width, ok⟩ := one_pass P m e hp hm
  refine ⟨_, ?_, Z, inst, F, z, out, width, le_trans (by linarith) ok⟩
  apply le_trans (Nat.mul_le_mul (show P ≤ 24 by omega)
    (Nat.mul_le_mul_left (n + 1) (Nat.add_le_add_left he n)))
  nlinarith
end
end Krylov

end ParityPasses
