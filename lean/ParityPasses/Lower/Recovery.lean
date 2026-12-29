import ParityPasses.Lower.Overflow

/-!
# Decoding with no overflow and specializing to parity
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {Y W Z : Type} [Fintype Y] [Fintype W] [Fintype Z]
variable {P : ℕ} [Nonempty Y]
variable (D : Channel W Y) (F : Machine Y Z) (u : Z) (K : ℝ)

def fine (P m : ℕ) (z : Ports Z P) (w : W) :=
  tapes m fun x => if ports F u P P 0 m x = z ∧ ¬ spill D F u K P x w
    then wt D w x else 0

omit [Fintype Z] in
lemma clean_mass_le (m : ℕ) (hk : 1 ≤ K) (z : Ports Z P) (w : W) :
    fine D F u K P m z w ≤ joint F u P 0 m 0 z * K := by
  let B := middlePiece F P 0 m z
  by_cases ok : ∃ x : List Y, x.length = m ∧ ports F u P P 0 m x = z ∧ ¬ spill D F u K P x w
  · obtain ⟨x, hx, he, ns⟩ := ok
    have bd : B.like D K w ≤ K := by
      unfold B; rw [← he]
      exact le_of_not_gt fun h => ns ⟨P, le_rfl, 0, m, by omega, h⟩
    have eq : joint F u P 0 m 0 z = B.base := by
      have hl : linked u P z := he ▸ ports_linked F u P P 0 m x
      have hw : wires F P 0 m z [] x [] := by
        rw [← he, ← hx]; simpa using ports_wired F u P le_rfl [] x []
      rw [joint_eq_product F u _ _ _ _ le_rfl z hl]
      have a : (leftPiece F P 0 z).base = 1 := by
        simp only [Piece.base, leftPiece, Q, empty, hw.1, ite_true]
      have c : (rightPiece F P 0 m 0 z).base = 1 := by
        simp only [Piece.base, rightPiece, Q, empty, hw.2.2, ite_true]
      rw [a, c, one_mul, mul_one]
    rw [eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left bd B.base_nonneg)
    rw [← B.integral]
    change tapes m _ ≤ tapes m _
    apply tapes_mono; intro y hy
    split
    · rename_i hit
      have k := hit.2
      have good : ∀ i < y.length,
          score D F u K P P ([] : List Y).length i ([] ++ y ++ []) w ≤ K := by
        intro i hi
        simp only [List.nil_append, List.append_nil]
        exact le_of_not_gt fun h => k ⟨P, le_rfl, 0, i, by simp; omega, h⟩
      have keepY := kept D F u K P P [] y [] w good
      simp only [List.nil_append, List.append_nil, List.length_nil, hy] at keepY
      have accept : B.accepts y := by
        unfold B; rw [← hit.1, ← hy]
        simpa [Piece.accepts, middlePiece] using (ports_wired F u P le_rfl [] y []).2.1
      rw [Piece.localWt, if_pos accept]
      unfold B
      rw [← hit.1]
      exact le_of_eq keepY.symm
    · exact B.localWt_nonneg _ _ _ _
  · have p : 0 ≤ joint F u P 0 m 0 z := by
      apply pos; intro x; dsimp only; split <;> norm_num
    apply le_trans _ (mul_nonneg p (by linarith : 0 ≤ K))
    apply le_trans _ (tapes_const (Y := Y) m 0).le
    apply tapes_mono; intro x hx; split
    · rename_i h; exact False.elim (ok ⟨x, hx, h⟩)
    · exact le_rfl

variable [Nonempty W]

lemma clean_success_le (P m : ℕ) (hk : 1 ≤ K) (out : Ports Z P → W) :
    pr D m (fun x w => out (ports F u P P 0 m x) = w ∧ ¬spill D F u K P x w) ≤
      K / size W := by
  have eq : pr D m (fun x w => out (ports F u P P 0 m x) = w ∧ ¬spill D F u K P x w) =
      ∑ z : Ports Z P, av (fun w => if out z = w then fine D F u K P m z w else 0) := by
    unfold pr; rw [← through]
    apply ext; intro w
    have red : ∀ z, (if out z = w then fine D F u K P m z w else 0) =
        tapes m (fun x => if out z = w then
          if ports F u P P 0 m x = z ∧ ¬spill D F u K P x w then wt D w x else 0 else 0) := by
      intro z; by_cases e : out z = w <;> simp only [e, ite_false, ite_true, tapes_const, fine]
    simp_rw [red]
    rw [← tapes_sum]
    apply tapes_congr; intro x _
    rw [sum_eq_single (ports F u P P 0 m x)]
    · simp only [true_and]; split_ifs <;> tauto
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  rw [eq]
  simp_rw [one]
  rw [← sum_div_const]
  apply div_le_div_of_nonneg_right _ (size_pos W).le
  apply (sum_le_sum (fun z _ => clean_mass_le D F u K m hk z (out z))).trans
  rw [← sum_mul, sum_joint, one_mul]
end

noncomputable section

variable {Y W Z : Type} [Fintype Y] [Fintype W] [Fintype Z]
variable {P : ℕ} [Nonempty Y]
variable (D : Channel W Y) (F : Machine Y Z) (u : Z) (K : ℝ)

variable [Nonempty W]

theorem repeated (P m h : ℕ) (H : ℝ) (hk : 1 ≤ K) (hh : 1 ≤ H)
    (out : Ports Z P → W) :
    pr D m (fun x w => out (ports F u P P 0 m x) = w) ≤
      size (Index P m) * intervalError W Z P m h K H + K / size W := by
  apply le_trans _ (add_le_add (spill_bound D F u K P m h H hk hh)
    (clean_success_le D F u K P m hk out))
  unfold pr
  rw [← plus]; apply mono; intro w
  unfold tapes; rw [← plus]; apply mono; intro x
  dsimp only
  split_ifs <;> simp_all only [zero_add, add_zero, le_refl, wt_nonneg] <;> tauto

omit [Fintype Z] [Fintype Y] [Nonempty Y] in
lemma endState (p : ℕ) (x : List Y) :
    (ports F u (p + 1) (p + 1) 0 x.length x).2.2 (Fin.last p) = origin F u x (p + 1) := by
  simp [ports, states, origin]

theorem repeated_end (p m h : ℕ) (H : ℝ) (hk : 1 ≤ K) (hh : 1 ≤ H)
    (out : Z → W) :
    pr D m (fun x w => out (origin F u x (p + 1)) = w) ≤
      size (Index (p + 1) m) * intervalError W Z (p + 1) m h K H + K / size W := by
  apply le_trans _ (repeated D F u K (p + 1) m h H hk hh
    (fun z => out (z.2.2 (Fin.last p))))
  unfold pr; apply mono; intro w
  apply tapes_mono; intro l hl
  subst m; simp only [endState, le_refl]
end

noncomputable section

variable {Y W Z : Type} [Fintype Y] [Fintype W] [Fintype Z]

variable {n : ℕ}

theorem parity_bound (F : Machine (Mask n × Bit) Z) (u : Z) (p m h : ℕ)
    (out : Z → Mask n) (K H : ℝ) (hk : 1 ≤ K) (hh : 1 ≤ H) :
    success F u (p + 1) m out ≤
      size (Index (p + 1) m) * intervalError (Mask n) Z (p + 1) m h K H + K / size (Mask n) := by
  apply le_trans _ (repeated_end (parity n) F u K p m h H hk hh out)
  unfold success pr
  apply mono; intro v
  rw [← planted v m (fun l => if out (origin F u l (p + 1)) = v then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  apply tapes_mono; intro l _; split_ifs <;> simp_all

lemma index_size (P m : ℕ) :
    size (Index P m) = (P : ℝ) * m^2 := by
  simp [Index, size, sq]

lemma ports_size (Z : Type) [Fintype Z] (P : ℕ) :
    size (Ports Z P) = ((size Z)^P)^3 := by
  simp [size, Ports, Bundle]; ring

end
end ParityPasses.Lower
