import ParityPasses.Upper.System

/-!
# Collect 2d projected powers, then replay d blocks to obtain the solution
-/

namespace ParityPasses.Krylov

open Finset Matrix
open scoped Classical
noncomputable section

variable {n r d k : ℕ}
variable {e : ℕ}
variable (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n)

def beginState (d e : ℕ) : State n d k e := (0, Uᵀ, 0)

def ask (p : ℕ) (s : State n d k e) : Answer n k e :=
  (A * s.2.1, C * s.2.1, if p = 0 then A *ᵥ x else A *ᵥ s.2.2, C *ᵥ x)

def prepare (p : ℕ) (s : State n d k e) : State n d k e :=
  if p = 2 * d then (s.1, Uᵀ, 0) else s

def advance (p : ℕ) (s : State n d k e) (q : Answer n k e) : State n d k e :=
  if p < 2 * d then
    (fun i => if i.val = p then (U * q.1, q.2.1, U *ᵥ q.2.2.1, q.2.2.2) else s.1 i,
      q.1, q.2.2.1)
  else
    (s.1, q.1, s.2.2 + (if h : p - 2 * d < d then s.2.1 *ᵥ
        (fun i => decode s.1 (⟨p - 2 * d, h⟩, i)) else 0))

def run (d : ℕ) : ℕ → State n d k e
  | 0 => beginState U d e
  | p + 1 =>
    let s := prepare U p (run d p)
    advance U p s (ask A C x p s)

theorem gather (d p : ℕ) (hp : p ≤ 2 * d) :
    run U A C x d p =
     (fun i => if i.val < p then line U A C x i.val else 0,
      A^p * Uᵀ, if p = 0 then 0 else A^p *ᵥ x) := by
  induction p with
  | zero => simp [run, beginState]; rfl
  | succ p ih =>
    have h : p < 2 * d := by omega
    rw [run, ih h.le]
    simp only [prepare, if_neg h.ne, advance, if_pos h, ask]
    have e : (if p = 0 then A *ᵥ x else A *ᵥ (if p = 0 then 0 else A^p *ᵥ x)) =
        A^(p + 1) *ᵥ x := by
      by_cases g : p = 0
      · subst p; simp
      simp [g, pow_succ', mulVec_mulVec]
    rw [e]
    simp only [Nat.succ_ne_zero, ite_false]
    apply Prod.ext
    · funext i
      by_cases hi : i.val = p
      · simp [hi, line, pow_succ', Matrix.mul_assoc]
      · have a : i.val < p + 1 ↔ i.val < p := by omega
        simp [hi, a]
    · simp [pow_succ', Matrix.mul_assoc]

def term (d : ℕ) (i : ℕ) : Mask n :=
  if h : i < d then (A^i * Uᵀ) *ᵥ (fun j => decode (data U A C x d) (⟨i, h⟩, j)) else 0

lemma replay (d p : ℕ) :
    prepare U (2 * d + p) (run U A C x d (2 * d + p)) =
       (data U A C x d, A^p * Uᵀ, ∑ i ∈ range p, term U A C x d i) := by
  induction p with
  | zero =>
    rw [Nat.add_zero, gather U A C x d _ le_rfl]
    simp [prepare]; rfl
  | succ p ih =>
    rw [← Nat.add_assoc, run]
    rw [ih]
    simp only [advance, show ¬ (2 * d + p < 2 * d) by omega, ite_false, ask, prepare,
      show 2 * d + p + 1 ≠ 2 * d by omega, ite_false, Nat.add_sub_cancel_left, sum_range_succ]
    simp [term, pow_succ', Matrix.mul_assoc]

theorem readout (d : ℕ) (hd : 0 < d) (h : A ∉ bad d (kernel U)) (t : Aᵀ ∉ bad d (kernel U)) :
    consistent A C x (run U A C x d (2 * d + d)).2.2 := by
  have a := replay U A C x d d
  rw [prepare, if_neg (show 2 * d + d ≠ 2 * d by omega)] at a
  rw [a]
  have z := decoded U A C x d hd h t
  rw [expand] at z
  change consistent A C x (∑ i ∈ range d, term U A C x d i)
  rw [← Fin.sum_univ_eq_sum_range]
  simpa [term] using z

end
end ParityPasses.Krylov
