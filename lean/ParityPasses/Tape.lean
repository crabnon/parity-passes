import ParityPasses.Model

/-!
# Splitting a uniform tape at deterministic positions
-/

namespace ParityPasses

open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma equiv (e : X ≃ Y) (f : Y → ℝ) : av f = av (fun x => f (e x)) := by
  unfold av size
  rw [Fintype.card_congr e, e.sum_comp]

lemma concat (m n : ℕ) (f : List Y → ℝ) :
    tapes (m + n) f = tapes m (fun a => tapes n (fun b => f (a ++ b))) := by
  unfold tapes
  rw [equiv (Fin.appendEquiv m n), product]
  apply ext; intro a; apply ext; intro b; congr 1
  rw [List.ofFn_add]
  have h : ∀ i : Fin m, Fin.castLE (Nat.le_add_right m n) i = Fin.castAdd n i :=
    fun i => rfl
  simp only [h, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]

lemma single (f : List Y → ℝ) : tapes 1 f = av (fun y => f [y]) := by
  unfold tapes
  rw [equiv (Equiv.funUnique (Fin 1) Y).symm]
  apply ext; intro y; simp [List.ofFn_succ]

lemma snoc (m : ℕ) (f : List Y → ℝ) :
    tapes (m + 1) f = tapes m (fun l => av (fun y => f (l ++ [y]))) := by
  rw [concat]; simp only [single]

lemma empty (f : List Y → ℝ) : tapes 0 f = f [] := by
  simp [tapes]

lemma tapes_congr {n : ℕ} {f g : List Y → ℝ} (he : ∀ l, l.length = n → f l = g l) :
    tapes n f = tapes n g := ext fun _ => he _ List.length_ofFn

lemma tapes_mono {n : ℕ} {f g : List Y → ℝ} (he : ∀ l, l.length = n → f l ≤ g l) :
    tapes n f ≤ tapes n g := mono fun _ => he _ List.length_ofFn

lemma tapes_const [Nonempty Y] (n : ℕ) (c : ℝ) : tapes n (fun _ : List Y => c) = c :=
  const c

lemma tapes_mul_left (n : ℕ) (c : ℝ) (f : List Y → ℝ) :
    tapes n (fun l => c * f l) = c * tapes n f := scale c _

lemma tapes_mul_right (n : ℕ) (c : ℝ) (f : List Y → ℝ) :
    tapes n (fun l => f l * c) = tapes n f * c := right c _

lemma tapes_comm (n : ℕ) (f : List Y → X → ℝ) :
    tapes n (fun l => av (f l)) = av (fun x => tapes n (fun l => f l x)) :=
  commute _

lemma tapes_sum (n : ℕ) (f : List Y → X → ℝ) :
    tapes n (fun l => ∑ x, f l x) = ∑ x, tapes n (fun l => f l x) :=
  through _
end
end ParityPasses
