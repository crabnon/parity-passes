import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform averages on finite spaces

A cell has its original mass even when we later discard part of its numerator.
-/

namespace ParityPasses

open Finset
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def size (X : Type) [Fintype X] : ℝ := Fintype.card X

def av (f : X → ℝ) := (∑ x, f x) / size X

lemma size_pos (X : Type) [Fintype X] [Nonempty X] : 0 < size X := by
  unfold size; exact_mod_cast Fintype.card_pos

lemma ext {f g : X → ℝ} (e : ∀ x, f x = g x) : av f = av g := congrArg av (funext e)

lemma mono {f g : X → ℝ} (e : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => e x) (by unfold size; positivity)

lemma pos {f : X → ℝ} (e : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun x _ => e x) (by unfold size; positivity)

@[simp] lemma const [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by
  rw [av, sum_const, nsmul_eq_mul, card_univ]
  exact mul_div_cancel_left₀ c (size_pos X).ne'

lemma upper [Nonempty X] {f : X → ℝ} {c : ℝ} (e : ∀ x, f x ≤ c) : av f ≤ c :=
  (mono e).trans_eq (const c)

lemma plus (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]

lemma minus (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp only [av, sum_sub_distrib, sub_div]

lemma scale (a : ℝ) (f : X → ℝ) : av (fun x => a * f x) = a * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]

lemma right (a : ℝ) (f : X → ℝ) : av (fun x => f x * a) = av f * a := by
  simp only [av, ← sum_mul, div_mul_eq_mul_div]

omit [Fintype X] in
lemma sum_div_const (A : Finset X) (f : X → ℝ) (c : ℝ) :
    (∑ i ∈ A, f i) / c = ∑ i ∈ A, f i / c := by simp only [div_eq_mul_inv, sum_mul]

lemma commute (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  simp only [av, ← sum_div_const]; rw [sum_comm, div_right_comm]

lemma through (f : X → Y → ℝ) :
    av (fun x => ∑ y, f x y) = ∑ y, av (fun x => f x y) := by
  simp only [av, ← sum_div_const]; rw [sum_comm]

lemma one (x : X) (f : X → ℝ) :
    av (fun y => if x = y then f y else 0) = f x / size X := by simp [av]

def cell (p : X → Prop) (f : X → ℝ) := av (fun x => if p x then f x else 0)

def mass (p : X → Prop) := cell p (fun _ => 1)

lemma raw (p : X → Prop) (f : X → ℝ) :
    cell p f = (∑ x ∈ univ.filter p, f x) / size X := by rw [cell, av, sum_filter]

lemma mass_eq_card_div (p : X → Prop) : mass p = ((univ.filter p).card : ℝ) / size X := by
  simp [mass, raw]

lemma cell_nonneg (p : X → Prop) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ cell p f :=
  pos fun x => by split <;> simp [hf]

lemma mass_nonneg (p : X → Prop) : 0 ≤ mass p := cell_nonneg p fun _ => zero_le_one

lemma cell_mul (p : X → Prop) (f : X → ℝ) (c : ℝ) :
    cell p (fun x => c * f x) = c * cell p f := by
  rw [raw, raw, ← mul_sum, mul_div_assoc]

lemma cell_const (p : X → Prop) (c : ℝ) :
    cell p (fun _ => c) = mass p * c := by
  rw [raw, mass_eq_card_div, sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

lemma sum_cell (g : X → Z) (f : X → ℝ) :
    ∑ z, cell (fun x => g x = z) f = av f := by
  simp only [raw, ← sum_div_const, av]; rw [sum_fiberwise univ g f]

lemma jensen (p : X → Prop) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (h : ℕ) :
    mass p * (cell p f / mass p)^h ≤ cell p (fun x => f x ^ h) := by
  let A := univ.filter p
  by_cases e : A.Nonempty
  · haveI : Nonempty X := ⟨e.choose⟩
    have a : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr e
    have b := size_pos X
    have q := (convexOn_pow (𝕜 := ℝ) h).map_sum_le (t := A) (w := fun _ => (A.card : ℝ)⁻¹)
      (p := f) (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ a.ne'])
      (fun x _ => hf x)
    simp only [smul_eq_mul, ← mul_sum] at q
    rw [mass_eq_card_div, raw, raw]
    change (A.card : ℝ) / size X * (((∑ x ∈ A, f x) / size X) / ((A.card : ℝ) / size X))^h ≤
      (∑ x ∈ A, f x ^ h) / size X
    rw [div_div_div_cancel_right₀ b.ne', div_eq_inv_mul (∑ x ∈ A, f x), div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ b.le
    exact (mul_le_mul_of_nonneg_left q a.le).trans_eq (by rw [mul_inv_cancel_left₀ a.ne'])
  · have eq : univ.filter p = ∅ := not_nonempty_iff_eq_empty.mp e
    simp [mass_eq_card_div, raw, eq]

lemma product (f : X × Y → ℝ) :
    av f = av (fun x => av (fun y => f (x, y))) := by
  simp only [av, size, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div_const]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring
end
end ParityPasses
