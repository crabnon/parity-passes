import ParityPasses.Parity

/-!
# Errors and pairs of secrets with identical labels
-/

namespace ParityPasses.Krylov

open Finset Matrix
open scoped Classical
noncomputable section

variable {n : ℕ} (x : Mask n)

def agrees (x y : Mask n) (l : List (Mask n)) : ℝ :=
    if ∀ a ∈ l, a ⬝ᵥ y = a ⬝ᵥ x then 1 else 0

lemma agree_probability (y : Mask n) (h : y ≠ x) :
    av (fun a => agrees x y [a]) = 1 / 2 := by
  have q := flip x y h.symm
  have eq : ∀ a, law (label x a) y = 2 * agrees x y [a] := by
    intro a; simp [agrees, law, label, dotProduct_comm a]
  simp only [eq, scale] at q
  linarith

lemma same (y : Mask n) (h : y ≠ x) (m : ℕ) :
    tapes m (agrees x y) = (1 / 2 : ℝ)^m := by
  induction m with
  | zero => simp [empty, agrees]
  | succ m ih =>
    rw [snoc]
    have eq : ∀ l a, agrees x y (l ++ [a]) = agrees x y l * agrees x y [a] := by
      intro l a
      have g : (∀ b ∈ l ++ [a], b ⬝ᵥ y = b ⬝ᵥ x) ↔
          (∀ b ∈ l, b ⬝ᵥ y = b ⬝ᵥ x) ∧ a ⬝ᵥ y = a ⬝ᵥ x := by simp; aesop
      simp only [agrees, g, List.mem_singleton, forall_eq]
      split_ifs <;> norm_num
      all_goals tauto
    simp only [eq, scale, agree_probability x y h, tapes_mul_right, ih, pow_succ]

def conflict (x : Mask n) (l : List (Mask n)) : ℝ :=
  ∑ y : Mask n, if y = x then 0 else agrees x y l

lemma expected_conflicts (m : ℕ) :
    tapes m (conflict x) = ((2 : ℝ)^n - 1) * (1 / 2)^m := by
  unfold conflict
  rw [tapes_sum]
  have point (y : Mask n) :
      tapes m (fun l => if y = x then 0 else agrees x y l) =
        (1 / 2 : ℝ)^m - (if y = x then (1 / 2 : ℝ)^m else 0) := by
    by_cases h : y = x
    · simp [h, tapes_const]
    · simp only [h, ite_false, same x y h, sub_zero]
  simp_rw [point]
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, nsmul_eq_mul, card_univ]
  change size (Mask n) * _ - _ = _
  rw [size_mask, sub_mul, one_mul]

lemma ambiguous (e : ℕ) : tapes (n + e) (conflict x) ≤ 1 / (2 : ℝ)^e := by
  rw [expected_conflicts]
  apply le_trans (b := (2 : ℝ)^n * (1 / 2)^(n + e))
  · gcongr
    exact sub_le_self _ zero_le_one
  rw [div_pow, one_pow, pow_add]
  exact le_of_eq (by field_simp)

/-- An error x ↦ y gives two ordered collisions. The reverse edge is impossible
because the consistent decoder already returns y on those labels. -/
lemma errors_le_pairs (l : List (Mask n)) (f : Mask n → Mask n)
    (fit : ∀ x, agrees x (f x) l = 1) (idem : ∀ x, f (f x) = f x) :
    1 ≤ av (fun x => if f x = x then 1 else 0) + (1 / 2) * av (fun x => conflict x l) := by
  let edge := fun x y => if f x = y then (if y = x then (0 : ℝ) else 1) else 0
  have point (x y : Mask n) :
      edge x y + edge y x ≤ if y = x then 0 else agrees x y l := by
    by_cases eq : y = x
    · simp [eq, edge]
    by_cases h : f x = y
    · have fixed : f y = y := by rw [← h, idem]
      have s := fit x
      rw [h] at s
      simp [edge, h, fixed, eq, s]
    by_cases g : f y = x
    · have s := fit y
      rw [g] at s
      have rev : agrees x y l = 1 := by
        have e : (∀ a ∈ l, a ⬝ᵥ y = a ⬝ᵥ x) ↔ (∀ a ∈ l, a ⬝ᵥ x = a ⬝ᵥ y) :=
          forall_congr' (fun _ => forall_congr' (fun _ => eq_comm))
        simpa only [agrees, e] using (show agrees y x l = 1 from s)
      simp [edge, h, g, eq, Ne.symm eq, rev]
    simp only [edge, if_neg eq, if_neg h, if_neg g, add_zero]
    unfold agrees; split <;> norm_num
  have total := ParityPasses.mono fun x => sum_le_sum (s := univ) fun y _ => point x y
  simp only [sum_add_distrib] at total
  have reverse : av (fun x => ∑ y, edge y x) = av (fun x => ∑ y, edge x y) := by
    unfold av; rw [sum_comm]
  have out (x : Mask n) : (∑ y, edge x y) = 1 - (if f x = x then 1 else 0) := by
    simp only [edge, sum_ite_eq, mem_univ, ite_true]
    split <;> norm_num
  rw [ParityPasses.plus, reverse] at total
  simp only [out, ParityPasses.minus, ParityPasses.const] at total
  unfold conflict
  linarith

/-- A consistent decoder charges each error to a distinct unordered pair
of secrets with the same labels. -/
lemma consistent_pairs (l : List (Mask n)) (guess : List (Mask n × Bit) → Mask n)
    (fit : ∀ x, l.map (label (guess (l.map (label x)))) = l.map (label x)) :
    1 ≤ av (fun x => if guess (l.map (label x)) = x then 1 else 0) +
      (1 / 2) * av (fun x => conflict x l) := by
  apply errors_le_pairs l (fun x => guess (l.map (label x)))
  · intro x
    apply if_pos
    intro a ha
    have h := List.map_inj_left.mp (fit x) a ha
    simpa only [label_eq, Prod.mk.injEq, true_and] using h
  · intro x
    exact congrArg guess (fit x)

/-- Return any secret giving the observed labels, with a default on inconsistent data. -/
def solve (l : List (Mask n × Bit)) : Mask n :=
  if h : ∃ y, (l.map Prod.fst).map (label y) = l then h.choose else 0

lemma solve_correct (l : List (Mask n)) (x : Mask n) :
    l.map (label (solve (l.map (label x)))) = l.map (label x) := by
  have rows : (l.map (label x)).map Prod.fst = l := by simp [List.map_map, Function.comp_def, label]
  have h : ∃ y, ((l.map (label x)).map Prod.fst).map (label y) = l.map (label x) :=
    ⟨x, by rw [rows]⟩
  rw [solve, dif_pos h]
  simpa only [rows] using h.choose_spec

theorem solve_success (n e : ℕ) :
    1 - 1 / 2 * (1 / (2 : ℝ)^e) ≤
      av (fun x : Mask n => tapes (n + e) (fun l =>
        if solve (l.map (label x)) = x then 1 else 0)) := by
  have pairs := ParityPasses.mono fun rows : Fin (n + e) → Mask n =>
    consistent_pairs (List.ofFn rows) solve (solve_correct _)
  rw [ParityPasses.const, ParityPasses.plus, ParityPasses.scale] at pairs
  have w := ParityPasses.upper (fun x : Mask n => ambiguous x e)
  rw [← tapes_comm] at w ⊢
  unfold tapes at w ⊢
  linarith

end
end ParityPasses.Krylov
