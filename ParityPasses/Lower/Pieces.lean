import ParityPasses.Lower.First
import ParityPasses.Lower.Moment

/-!
# Three local likelihoods and a fourth factor for the crossing

The ordinary term is proportional to the reference probability of the boundary data.
Only the exceptional term will pay for the number of possible states.
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {Y W Z : Type} [Fintype Y] [Fintype W] [Fintype Z]

structure Piece (Y Z : Type) where
  alg : Program Y Z
  start : ℕ
  len : ℕ
  src : Z
  dst : Z

namespace Piece
variable [Nonempty Y]
variable (E : Piece Y Z) (D : Channel W Y) (K : ℝ)

def accepts (x : List Y) := walk E.alg E.start E.src x = E.dst

def base := Q E.alg E.start E.src E.len E.dst

def like := L D E.alg E.start E.src K E.len E.dst

def localWt (w : W) (x : List Y) :=
  if E.accepts x then keep D E.alg E.start E.src K E.len x w else 0

omit [Fintype Z] in
lemma integral (w : W) : tapes E.len (E.localWt D K w) = E.base * E.like D K w := by
  exact (mass_mul_ratio (fun x : Fin E.len → Y => E.accepts (List.ofFn x))
    (fun x => keep D E.alg E.start E.src K E.len (List.ofFn x) w)).symm

omit [Fintype Z] in
lemma localWt_nonneg (w : W) (x : List Y) : 0 ≤ E.localWt D K w x := by
  rw [localWt]; split; exact keep_nonneg _ _ _ _ _ _ _ _; exact le_rfl

omit [Fintype Z] [Nonempty Y] in
lemma base_nonneg : 0 ≤ E.base := Q_nonneg _ _ _ _ _

omit [Fintype Z] in
lemma like_nonneg (w : W) : 0 ≤ E.like D K w := L_nonneg _ _ _ _ _ _ _ _

omit [Fintype Z] in
lemma base_le_one : E.base ≤ 1 := by
  rw [base, Q, ← tapes_const (Y := Y) E.len 1]
  apply tapes_mono; intro l _
  split <;> norm_num [tapes_const]
end Piece

variable [Nonempty W] [Nonempty Y]
variable (D : Channel W Y) (K H : ℝ) (h m : ℕ)

def risk (D : Channel W Y) (K : ℝ) (A B C : Piece Y Z) :=
  av (fun w => if K < B.like D K w then A.like D K w * B.like D K w * C.like D K w else 0)

omit [Nonempty W] [Fintype Z] in
lemma risk_of_fourth_le (A B C : Piece Y Z) (hk : 1 ≤ K)
    (ga : fourth (A.like D K) ≤ H^4) (gb : fourth (B.like D K) ≤ H^4)
    (gc : fourth (C.like D K) ≤ H^4) :
    risk D K A B C ≤ H^4 / K := by
  have point : ∀ w, (if K < B.like D K w then A.like D K w * B.like D K w *
      C.like D K w else 0) * K * 4 ≤
      A.like D K w^4 + B.like D K w^4 + B.like D K w^4 + C.like D K w^4 := by
    intro w
    split
    · rename_i e
      have pos := mul_nonneg (mul_nonneg (A.like_nonneg D K w) (B.like_nonneg D K w))
          (C.like_nonneg D K w)
      nlinarith only [mul_le_mul_of_nonneg_left e.le pos,
        sq_nonneg ((A.like D K w)^2 - (C.like D K w)^2),
        sq_nonneg (A.like D K w * C.like D K w - (B.like D K w)^2)]
    · simp only [zero_mul]; positivity
  have z := mono point
  simp only [right, plus] at z
  unfold risk; unfold fourth at *
  apply (le_div_iff₀ (by linarith : 0 < K)).mpr
  linarith

theorem weighted_risk_le (A B C : Piece Y Z) (hk : 1 ≤ K) (hh : 1 ≤ H)
    (ma : A.len ≤ m) (mb : B.len ≤ m) (mc : C.len ≤ m) :
    A.base * B.base * C.base * risk D K A B C ≤
      A.base * B.base * C.base * (H^4 / K) + (2 * K)^3 * stateError K H h m W := by
  have sk : 0 < K := by linarith
  have sh : 0 < H := by linarith
  have rr := one_le_rate K h W
  have br : ∀ E : Piece Y Z, E.len ≤ m → H^4 ≤ fourth (E.like D K) →
      E.base ≤ stateError K H h m W := by
    intro E em eg
    apply (state_bound D E.alg E.start E.src K _ _ h H hk hh eg).trans
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ rr em) (by positivity)
  have nb := mul_nonneg (mul_nonneg A.base_nonneg B.base_nonneg) C.base_nonneg
  by_cases good : fourth (A.like D K) ≤ H^4 ∧ fourth (B.like D K) ≤ H^4 ∧
      fourth (C.like D K) ≤ H^4
  · apply le_trans (mul_le_mul_of_nonneg_left
    (risk_of_fourth_le D K H A B C hk good.1 good.2.1 good.2.2) nb)
    apply le_add_of_nonneg_right
    have nn := zero_le_one.trans (one_le_rate K h W)
    unfold stateError; positivity
  have e : A.base * B.base * C.base ≤ stateError K H h m W := by
    rw [not_and_or, not_and_or] at good
    rcases good with a|b|c
    · exact (mul_le_of_le_one_right (mul_nonneg A.base_nonneg B.base_nonneg) C.base_le_one).trans
        ((mul_le_of_le_one_right A.base_nonneg B.base_le_one).trans (br A ma (le_of_not_ge a)))
    · exact (mul_le_of_le_one_right (mul_nonneg A.base_nonneg B.base_nonneg) C.base_le_one).trans
        ((mul_le_of_le_one_left B.base_nonneg A.base_le_one).trans (br B mb (le_of_not_ge b)))
    · exact (mul_le_of_le_one_left C.base_nonneg
      ((mul_le_of_le_one_right A.base_nonneg B.base_le_one).trans A.base_le_one)).trans
        (br C mc (le_of_not_ge c))
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg nb (by positivity)))
  rw [mul_comm ((2 * K)^3)]
  apply le_trans _ (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2 * K)^3))
  apply mul_le_mul_of_nonneg_left _ nb
  apply upper; intro w
  split
  · rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (L_le _ _ _ _ _ hk _ _ _) (L_le _ _ _ _ _ hk _ _ _)
      (B.like_nonneg D K w) (by positivity)) (L_le _ _ _ _ _ hk _ _ _)
        (C.like_nonneg D K w) (by positivity)
  · positivity

end
end ParityPasses.Lower
