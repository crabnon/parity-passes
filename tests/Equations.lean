import ParityPasses

/-!
# The seven numbered displays

This file is a client of the completed library. It expands the conditional
expectation and the three local ratios. In (7) the exponent n - kd is an
integer, so the check also covers kd > n.
-/

namespace Paper

open ParityPasses
open scoped Classical

set_option autoImplicit false

section LowerBound
open ParityPasses.Lower

variable {n : ℕ} {Z : Type} [Fintype Z]

/-- (1). On the right we draw a prefix and one fresh labelled pair.
The finite average divided by the reference mass is the conditional mean. -/
theorem update (F : Program (Mask n × Bit) Z) (u z : Z) (K : ℝ) (i : ℕ) (w : Mask n) :
    L (parity n) F 0 u K (i + 1) z w =
      (tapes i fun l => av fun y =>
        if F i (walk F 0 u l) y = z then
          B (parity n) F 0 u K i (walk F 0 u l) w * (parity n).d y w
        else 0) / Q F 0 u (i + 1) z := by
  rw [Lower.update, numerator, snoc]
  congr 1
  apply tapes_congr
  intro l hl
  apply ParityPasses.ext
  intro y
  rw [inc _ _ _ _ _ _ _ hl, walk_append, hl, Nat.zero_add]
  rfl

/-- (2). Sum over all padded tuples. The product identity only needs
tuples whose initial state and inactive entrances agree with the program. -/
theorem partition (F : Machine (Mask n × Bit) Z) (u : Z) (P p a b c : ℕ)
    (hp : p ≤ P) (t : Ports Z P) (ht : linked u p t) :
    joint F u p a b c t =
      (leftPiece F p a t).base * (middlePiece F p a b t).base *
        (rightPiece F p a b c t).base ∧
      ∑ v : Ports Z P, joint F u p a b c v = 1 :=
  ⟨joint_eq_product F u p a b c hp t ht, sum_joint F u P p a b c⟩

/-- (3). The first term is a joint probability, with the original
reference mass of the tuple retained on the right. -/
theorem pieces (F : Machine (Mask n × Bit) Z) (u : Z) (P p a b c : ℕ)
    (K : ℝ) (hp : p ≤ P) (hk : 1 ≤ K) (t : Ports Z P) (ht : linked u p t) :
    let A := (leftPiece F p a t).like (parity n) K
    let B := (middlePiece F p a b t).like (parity n) K
    let C := (rightPiece F p a b c t).like (parity n) K
    firstMass (parity n) F u K p a b c t ≤
      joint F u p a b c t * av (fun w => A w * B w * C w * if K < B w then 1 else 0) := by
  intro A B C
  rw [(partition F u P p a b c hp t ht).1]
  refine (firstMass_le (parity n) F u K p a b c hp hk t).trans_eq ?_
  congr 1
  unfold risk
  apply ParityPasses.ext
  intro w
  dsimp only [A, B, C]
  split <;> simp

end LowerBound

section UpperBound
open ParityPasses.Krylov Matrix

variable {n k e d : ℕ}

/-- (4). Exactly the two sets of linear equations read from the table. -/
theorem equations (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n)
    (hd : 0 < d) (z : Coeff d k) :
    system (data U A C x d) z ↔
      (O U A d * A * K U A d) *ᵥ z = O U A d *ᵥ (A *ᵥ x) ∧
      (C * K U A d) *ᵥ z = C *ᵥ x :=
  solves U A C x d hd z

/-- (5). The third component is written in terms of the labels b = Ax. -/
theorem table (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n) (i : Fin (2 * d)) :
    data U A C x d i =
      (U * A^(i.val + 1) * Uᵀ, C * A^i.val * Uᵀ,
        U *ᵥ (A^i.val *ᵥ (A *ᵥ x)), C *ᵥ x) := by
  rw [data, line, pow_succ, ← mulVec_mulVec]

/-- (6). The count includes the buffers needed while reading one row. -/
theorem storage (n d k e : ℕ) :
    Fintype.card (Mem n d k e) =
      2^(2 * d * (k^2 + e * k + k + e) + 2 * n * k + 2 * n + e * k + e) := by
  rw [width, bits]
  congr 1
  ring

/-- (7). Write the estimate for failure, with full integer exponents. -/
theorem failure (U : Obs n k) (hd : 0 < d) (he : 0 < n + e) (hk : 2 ≤ k)
    (onto : Function.Surjective U.mulVec) :
    1 - success (online U d e) (initial U d e) (3 * d) (n + e) output ≤
      (2 : ℝ)^(-(e : ℤ) - 1) + 2 * ((2 : ℝ)^((n : ℤ) - k * d) + 1 / (2^(k - 1) - 1)) := by
  have h := success_lower_bound U d e hd he hk onto
  have r : (2 : ℝ)^k - 2 = 2 * (2^(k - 1) - 1) := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one]
  rw [r, div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)] at h
  rw [show 3 * d = 2 * d + d by omega, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_neg, zpow_natCast, zpow_one, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_natCast, ← Nat.cast_mul, zpow_natCast, inv_eq_one_div]
  linarith

end UpperBound

#print axioms update
#print axioms partition
#print axioms pieces
#print axioms equations
#print axioms table
#print axioms storage
#print axioms failure

end Paper
