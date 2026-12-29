import ParityPasses.Lower.Pieces

/-!
# Factorization for fixed boundary data

The identity for the reference measure is exact. For the first crossing
we retain only the local prefix restrictions, which gives an upper bound.
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {Y W Z : Type} [Fintype Y] [Fintype W] [Fintype Z]
variable {P : ℕ} [Nonempty Y]
variable (D : Channel W Y) (F : Machine Y Z) (u : Z) (K : ℝ)

def leftPiece (F : Machine Y Z) (p a : ℕ) (z : Ports Z P) : Piece Y (Bundle Z P) :=
  ⟨para F P p, 0, a, z.1, z.2.1⟩

def middlePiece (F : Machine Y Z) (p a b : ℕ) (z : Ports Z P) : Piece Y (Bundle Z P) :=
  ⟨para F P p, a, b, z.2.1, z.2.2⟩

def rightPiece (F : Machine Y Z) (p a b c : ℕ) (z : Ports Z P) : Piece Y (Bundle Z P) :=
  ⟨para F P (p - 1), a + b, c, close p z, feedback p z⟩

/-- Reference probability of the actual three boundary lists. -/
def joint (F : Machine Y Z) (u : Z) (p a b c : ℕ) (z : Ports Z P) :=
  tapes (a + b + c) fun x => if ports F u P p a b x = z then 1 else 0

/-- Probability of these lists and a first crossing on the middle interval. -/
def firstMass (p a b c : ℕ) (z : Ports Z P) :=
  av fun w => tapes (a + b + c) fun x =>
    if ports F u P p a b x = z ∧ earlyAt D F u K P p a b x w then wt D w x else 0

omit [Nonempty Y] in
lemma three (a b c : ℕ) (f g k : List Y → ℝ) :
    tapes a (fun l => tapes b (fun r => tapes c (fun s => f l * g r * k s))) =
    tapes a f * tapes b g * tapes c k := by
  simp only [tapes_mul_left, tapes_mul_right]

omit [Fintype Z] [Nonempty Y] in
lemma joint_eq_product (p a b c : ℕ) (hp : p ≤ P) (z : Ports Z P) (hz : linked u p z) :
    joint F u p a b c z =
    (leftPiece F p a z).base * (middlePiece F p a b z).base * (rightPiece F p a b c z).base := by
  unfold joint Piece.base Q
  change _ = tapes a _ * tapes b _ * tapes c _
  rw [concat, concat, ← three]
  apply tapes_congr; intro l hl; apply tapes_congr; intro r hr; apply tapes_congr; intro s hs
  subst a; subst b; subst c
  have iff : ports F u P p l.length r.length (l ++ r ++ s) = z ↔
      wires F p l.length r.length z l r s := by
    constructor
    · intro eq; rw [← eq]; exact ports_wired F u _ hp _ _ _
    · exact fun hw => (unique F u hz hw).symm
  simp only [iff]
  simp only [wires, leftPiece, middlePiece, rightPiece]
  split_ifs <;> simp_all only [one_mul, zero_mul, mul_zero, and_self, not_true_eq_false] <;> tauto

lemma firstMass_le (p a b c : ℕ) (hp : p ≤ P) (hk : 1 ≤ K) (z : Ports Z P) :
    firstMass D F u K p a b c z ≤
      (leftPiece F p a z).base * (middlePiece F p a b z).base * (rightPiece F p a b c z).base *
        risk D K (leftPiece F p a z) (middlePiece F p a b z) (rightPiece F p a b c z) := by
  let A := leftPiece F p a z
  let B := middlePiece F p a b z
  let C := rightPiece F p a b c z
  unfold firstMass risk
  rw [← scale]
  apply mono; intro w
  have bd : tapes (a + b + c) (fun x =>
      if ports F u P p a b x = z ∧ earlyAt D F u K P p a b x w then wt D w x else 0)
      ≤ if K < B.like D K w then
        tapes a (A.localWt D K w) * tapes b (B.localWt D K w)
          * tapes c (C.localWt D K w) else 0 := by
    rw [concat, concat]
    have red : (if K < B.like D K w then
        tapes a (A.localWt D K w) * tapes b (B.localWt D K w) * tapes c (C.localWt D K w) else 0) =
        tapes a fun l => tapes b fun r => tapes c fun s => if K < B.like D K w then
          A.localWt D K w l * B.localWt D K w r * C.localWt D K w s else 0 := by
      by_cases e : K < B.like D K w
      · simp only [e, ite_true, three]
      · simp only [e, ite_false, tapes_const]
    rw [red]
    apply tapes_mono; intro l hl; apply tapes_mono; intro r hr; apply tapes_mono; intro s hs
    split
    · rename_i hit
      obtain ⟨eq, h⟩ := hit
      subst a; subst b; subst c
      have large : K < B.like D K w := by
        unfold B; rw [← eq]; exact h.1
      rw [if_pos large]
      have hw := ports_wired F u _ hp l r s
      have hw' : A.accepts l ∧ B.accepts r ∧ C.accepts s := by
        unfold A B C; rw [← eq]; exact hw
      rw [Piece.localWt, Piece.localWt, Piece.localWt, if_pos hw'.1, if_pos hw'.2.1, if_pos hw'.2.2]
      have hc := clean D F u K _ hp hk l r s w h
      dsimp only at hc
      rw [eq] at hc
      simp only [A, B, C, leftPiece, middlePiece, rightPiece,
        hc.1, hc.2.1, hc.2.2, wt_append, le_refl]
    · split
      · exact mul_nonneg (mul_nonneg (A.localWt_nonneg _ _ _ _) (B.localWt_nonneg _ _ _ _))
          (C.localWt_nonneg _ _ _ _)
      · exact le_rfl
  change _ ≤ A.base * B.base * C.base * (if K < B.like D K w then
    A.like D K w * B.like D K w * C.like D K w else 0)
  apply bd.trans
  change (if K < B.like D K w then
    tapes A.len (A.localWt D K w) * tapes B.len (B.localWt D K w) * tapes C.len (C.localWt D K w)
    else 0) ≤ _
  rw [Piece.integral, Piece.integral, Piece.integral]
  split <;> exact le_of_eq (by ring)

end
end ParityPasses.Lower
