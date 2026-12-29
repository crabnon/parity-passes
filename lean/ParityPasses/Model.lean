import ParityPasses.Average
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod

/-!
# The ordered parity experiment

The two indices of a transition are the pass and position, both starting at zero.
Only the state survives a step. The decoder sees the state after the final pass.
-/

namespace ParityPasses

abbrev Bit := ZMod 2
abbrev Mask (n : ℕ) := Fin n → Bit

noncomputable section
open scoped Classical
variable {n : ℕ} {Y Z : Type}

/-- One scan, with a separate transition for each position. -/
abbrev Program (Y Z : Type) := ℕ → Z → Y → Z

/-- Each pass may have its own program. -/
abbrev Machine (Y Z : Type) := ℕ → Program Y Z

def walk (F : Program Y Z) (a : ℕ) (z : Z) : List Y → Z
  | [] => z
  | y::l => walk F (a + 1) (F a z y) l

lemma walk_append (F : Program Y Z) (a : ℕ) (z : Z) (l r : List Y) :
    walk F a z (l ++ r) = walk F (a + l.length) (walk F a z l) r := by
  induction l generalizing a z with
  | nil => simp [walk]
  | cons y l ih =>
    simp only [List.cons_append, walk, List.length_cons, ih]
    rw [show a + 1 + l.length = a + (l.length + 1) by omega]

/-- State after the given number of scans of the same list. -/
def origin (F : Machine Y Z) (u : Z) (x : List Y) : ℕ → Z
  | 0 => u
  | p + 1 => walk (F p) 0 (origin F u x p) x

lemma origin_zero (F : Machine Y Z) (u : Z) (x : List Y) :
    origin F u x 0 = u := by rw [origin]

lemma origin_succ (F : Machine Y Z) (u : Z) (x : List Y) (p : ℕ) :
    origin F u x (p + 1) = walk (F p) 0 (origin F u x p) x := by rw [origin]

lemma size_mask (n : ℕ) : size (Mask n) = (2 : ℝ)^n := by
  simp [size, Mask, Bit, ZMod.card]

def label (v a : Mask n) := (a, v ⬝ᵥ a)

lemma label_eq (v a : Mask n) : label v a = (a, a ⬝ᵥ v) := by
  rw [label, dotProduct_comm v]

/-- The index ranges over row lists with replacement. -/
def tapes [Fintype Y] (n : ℕ) (f : List Y → ℝ) :=
  av (fun x : Fin n → Y => f (List.ofFn x))

/-- Exact recovery, averaged over the secret and one ordered sample tape. -/
def success (F : Machine (Mask n × Bit) Z) (u : Z) (P m : ℕ) (out : Z → Mask n) :=
  av fun v : Mask n => tapes m fun rows : List (Mask n) =>
    if out (origin F u (rows.map (label v)) P) = v then 1 else 0

/-- Some program of width at most 2^S succeeds with probability at least q. -/
def feasible (n P m S : ℕ) (q : ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (F : Machine (Mask n × Bit) Z) (z : Z) (out : Z → Mask n),
    Fintype.card Z ≤ 2^S ∧ q ≤ success F z P m out

/-- Least feasible bit budget at success 2/3. Used only where feasibility is proved. -/
def space (n P m : ℕ) : ℕ := sInf {S | feasible n P m S (2 / 3)}

end
end ParityPasses
