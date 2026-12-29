import ParityPasses.Tape
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Counting binary sample matrices and their fibres

We use the sizes of fibres to control orbit probabilities, and count
invertible square matrices to bound success from n rows. Translation by a
nonzero kernel element preserves the labels and changes the secret.
-/

namespace ParityPasses

open Finset Matrix
open scoped Classical
noncomputable section

variable {n j : ℕ}

abbrev Obs (n k : ℕ) := Matrix (Fin k) (Fin n) Bit
abbrev Mat (n : ℕ) := Obs n n

lemma card_matrix (n k : ℕ) : Fintype.card (Obs n k) = (2^n)^k := by
  change Fintype.card (Fin k → Fin n → Bit) = _
  simp [Bit, ZMod.card]

/-- The fibres of a surjective linear map have equal size. Translating a fixed
fibre by one preimage of each output gives disjoint sets. -/
lemma fibre_bound (A : Matrix (Fin j) (Fin n) Bit) (hs : Function.Surjective A.mulVec)
    (z : Mask j) :
    (univ.filter (fun x : Mask n => A *ᵥ x = z)).card * 2^j ≤ 2^n := by
  choose s hs using hs
  let D := univ.filter (fun x : Mask n => A *ᵥ x = z)
  have bound : (D ×ˢ (univ : Finset (Mask j))).card ≤ (univ : Finset (Mask n)).card := by
    apply card_le_card_of_injOn (fun a => a.1 + s a.2) (fun _ _ => mem_univ _)
    intro a ha b hb h
    have same := congrArg A.mulVec h
    change A *ᵥ (a.1 + s a.2) = A *ᵥ (b.1 + s b.2) at same
    rw [mulVec_add, mulVec_add, (mem_filter.mp (mem_product.mp ha).1).2,
      (mem_filter.mp (mem_product.mp hb).1).2, hs, hs] at same
    have e := add_left_cancel same
    change a.1 + s a.2 = b.1 + s b.2 at h
    rw [e] at h
    exact Prod.ext (add_right_cancel h) e
  simpa [D, Mask, Bit, ZMod.card] using bound

namespace Samples

private lemma last_three (j : ℕ) :
    (∏ i ∈ range (j + 3), (2^(j + 3) - 2^i : ℕ)) * 64 ≤ 21 * (2^(j + 3))^(j + 3) := by
  have first : (∏ i ∈ range j, (2^(j + 3) - 2^i : ℕ)) ≤ (2^(j + 3))^j := by
    apply le_trans (b := ∏ _i ∈ range j, (2^(j + 3) : ℕ))
    · exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
    simp
  rw [prod_range_add]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ first))
  have factor (i : ℕ) : (2^(j + 3) - 2^(j + i) : ℕ) = 2^j * (8 - 2^i) := by
    rw [pow_add, pow_add, Nat.mul_sub]; rfl
  simp_rw [factor]
  rw [prod_mul_distrib, prod_const, card_range, pow_add (2^(j + 3) : ℕ)]
  have value : (∏ i ∈ range 3, (8 - 2^i : ℕ)) = 168 := by decide
  rw [value, pow_add 2 j 3]
  exact le_of_eq (by ring)

private lemma count_units (n : ℕ) :
    (univ.filter (fun A : Mat n => IsUnit A)).card ≤
      Nat.card (GL (Fin n) Bit) := by
  let T := Mat n
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective (fun a : {A : T // IsUnit A} => a.property.unit)
  intro a b h
  exact Subtype.ext (congrArg Units.val h)

private lemma gl_bound (hn : 3 ≤ n) :
    Nat.card (GL (Fin n) Bit) * 64 ≤ 21 * (2^n)^n := by
  rw [card_GL_field, show Fintype.card Bit = 2 from ZMod.card 2]
  rw [Fin.prod_univ_eq_prod_range (fun i => (2^n - 2^i : ℕ))]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 j]
  exact last_three j

lemma invertible_mass (hn : 3 ≤ n) :
    av (fun A : Mat n => if IsUnit A then 1 else 0) ≤ 21 / 64 := by
  let T := Mat n
  have count : size T = ((2 : ℝ)^n)^n := by
    unfold size
    exact_mod_cast card_matrix n n
  rw [av, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, count]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have lift (c : ℕ) (hc : c * 64 ≤ 21 * (2^n)^n) :
      (c : ℝ) * 64 ≤ 21 * ((2 : ℝ)^n)^n := by exact_mod_cast hc
  exact lift _ ((Nat.mul_le_mul_right 64 (count_units n)).trans (gl_bound hn))

private lemma singular (A : Mat n) (h : ¬ IsUnit A)
    (f : Mask n → Mask n) (hf : ∀ x y, A *ᵥ x = A *ᵥ y → f x = f y) :
    av (fun x => if f x = x then 1 else 0) ≤ 1 / 2 := by
  obtain ⟨a, b, hab, ne⟩ := Function.not_injective_iff.mp (mulVec_injective_iff_isUnit.not.mpr h)
  let v := a - b
  have zero : A *ᵥ v = 0 := by rw [show v = a - b from rfl, mulVec_sub, hab, sub_self]
  let hit := fun x => if f x = x then (1 : ℝ) else 0
  have two : ∀ x, hit x + hit (x + v) ≤ 1 := by
    intro x
    have same : f (x + v) = f x := hf _ _ (by rw [mulVec_add, zero, add_zero])
    have distinct : x + v ≠ x := fun e => ne (sub_eq_zero.mp (add_eq_left.mp e))
    unfold hit
    rw [same]
    by_cases eq : f x = x
    · simp [eq, Ne.symm distinct]
    · simp only [if_neg eq]; split <;> norm_num
  have bnd := upper two
  rw [plus, ← show av hit = av (fun x => hit (x + v)) from
    ParityPasses.equiv (Equiv.addRight v) hit] at bnd
  change av hit ≤ 1 / 2
  linarith

private lemma tapes_take {Y : Type} [Fintype Y] [Nonempty Y] {m : ℕ}
    (hm : m ≤ n) (g : List Y → ℝ) :
    tapes m g = tapes n (fun l => g (l.take m)) := by
  conv_rhs => rw [← Nat.add_sub_of_le hm, concat]
  apply tapes_congr
  intro l h
  simp only [List.take_left' h, tapes_const]

/-- For n ≥ 3, even a decoder given all m ≤ n rows has success below 2/3. -/
theorem insufficient {m : ℕ} (hn : 3 ≤ n) (hm : m ≤ n)
    (guess : List (Mask n × Bit) → Mask n) :
    av (fun x => tapes m (fun l => if guess (l.map (label x)) = x then 1 else 0)) < 2 / 3 := by
  let f := fun (A : Mat n) (x : Mask n) =>
    guess (((List.ofFn (fun i => A i)).take m).map (label x))
  let h := fun (A : Mat n) =>
    av fun x => if f A x = x then (1 : ℝ) else 0
  have half (A : Mat n) :
      h A ≤ 1 / 2 + (1 / 2) * (if IsUnit A then 1 else 0) := by
    split
    · norm_num
      exact upper (fun x => by split <;> norm_num)
    · rename_i hs
      rw [mul_zero, add_zero]
      apply singular A hs (f A)
      intro x y eq
      unfold f
      congr 1
      apply List.map_congr_left
      intro row hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hr)
      rw [label_eq, label_eq, show (A i) ⬝ᵥ x = (A i) ⬝ᵥ y from congrFun eq i]
  have bnd := mono half
  rw [plus, ParityPasses.const, scale] at bnd
  have cap : av h < 2 / 3 := by
    have s := invertible_mass hn
    linarith
  rw [← tapes_comm, tapes_take hm]
  unfold tapes
  rw [ParityPasses.equiv Matrix.of.symm]
  exact cap

theorem necessary {m P S : ℕ} (hn : 3 ≤ n) (ok : feasible n P m S (2 / 3)) :
    n + 1 ≤ m := by
  obtain ⟨Z, _, F, u, out, _, hs⟩ := ok
  by_contra! hm
  exact (insufficient hn (show m ≤ n by omega) (fun l => out (origin F u l P))).not_ge hs

end Samples
end
end ParityPasses
