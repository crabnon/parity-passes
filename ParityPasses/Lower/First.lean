import ParityPasses.Lower.Cuts
import ParityPasses.Lower.Truncation

/-!
# The first overflow in execution order

Each proper prefix of a piece was checked earlier on its last active pass.
The actual entry states need not be independent.
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {Y W Z : Type} [Fintype Y] [Fintype W] [Fintype Z]
variable {P : ℕ} [Nonempty Y]
variable (D : Channel W Y) (F : Machine Y Z) (u : Z) (K : ℝ)

/-- With no active pass the likelihood ratio stays equal to one. -/
lemma idle (a b : ℕ) (z : Bundle Z P) (w : W) (hk : 1 ≤ K) :
    L D (para F P 0) a z K b z w = 1 := by
  apply stationary _ _ _ _ _ _ _ hk
  intro l
  funext i
  simp [coordinate]

/-- Here a counts the rows before the interval and b counts the rows in it. -/
def score (P p a b : ℕ) (x : List Y) (w : W) :=
  L D (para F P p) a (states F u P p x a) K b (states F u P p x (a + b)) w

omit [Fintype Z] in
lemma kept (P p : ℕ) (l r s : List Y) (w : W)
    (early : ∀ i < r.length, score D F u K P p l.length i (l ++ r ++ s) w ≤ K) :
    keep D (para F P p) l.length (states F u P p (l ++ r ++ s) l.length) K r.length r w =
      wt D w r := by
  induction r using List.reverseRecOn generalizing s with
  | nil => simp [keep, wt]
  | append_singleton r y ih =>
    rw [List.length_append, List.length_singleton] at early ⊢
    rw [List.append_assoc l (r ++ [y]) s, List.append_assoc r [y] s,
      ← List.append_assoc l r ([y] ++ s)] at early ⊢
    have good := early r.length (by omega)
    unfold score at good
    rw [next _ _ _ _ _ _ _ rfl, prefix_step, if_pos good,
      ih ([y] ++ s) (fun i hi => early _ (by omega)), wt_append]
    simp [wt]

lemma score_empty (P a b : ℕ) (x : List Y) (w : W) (hk : 1 ≤ K) :
    score D F u K P 0 a b x w = 1 := by
  have eq : states F u P 0 x (a + b) = states F u P 0 x a := by
    funext i; simp [states]
  rw [score, eq]
  exact idle _ _ _ _ _ _ _ hk

def time (m p a b : ℕ) := p * (m + 1) + (a + b)

/-- Only strictly earlier steps are excluded. Several intervals can first cross together. -/
def earlyAt (P p a b : ℕ) (x : List Y) (w : W) :=
  K < score D F u K P p a b x w ∧
  ∀ q ≤ P, ∀ i j, i + j ≤ x.length → time x.length q i j < time x.length p a b →
    score D F u K P q i j x w ≤ K

lemma clean (p : ℕ) (hp : p ≤ P) (hk : 1 ≤ K) (l r s : List Y) (w : W)
    (hit : earlyAt D F u K P p l.length r.length (l ++ r ++ s) w) :
    let z := ports F u P p l.length r.length (l ++ r ++ s)
    keep D (para F P p) 0 z.1 K l.length l w = wt D w l ∧
    keep D (para F P p) l.length z.2.1 K r.length r w = wt D w r ∧
    keep D (para F P (p - 1)) (l.length + r.length) (close p z) K s.length s w = wt D w s := by
  have pp : 0 < p := by
    by_contra! h
    have hp0 : p = 0 := by omega
    subst p
    exact hit.1.not_ge ((score_empty D F u K _ _ _ _ _ hk).le.trans hk)
  have one := kept D F u K P p [] l (r ++ s) w
  have two := kept D F u K P p l r s w
  have three := kept D F u K P (p - 1) (l ++ r) s [] w
  simp only [List.nil_append, List.length_nil, ← List.append_assoc,
    List.append_nil, List.length_append] at one three
  dsimp only
  rw [close_states]
  refine ⟨one ?_, two ?_, three ?_⟩
  · intro i hi; apply hit.2 p hp <;> simp only [time, List.length_append] <;> omega
  · intro i hi; apply hit.2 p hp <;> simp only [time, List.length_append] <;> omega
  · intro i hi; apply hit.2 (p - 1) (by omega)
    · simp only [List.length_append]; omega
    · unfold time
      have e : p * ((l ++ r ++ s).length + 1) =
          (p - 1) * ((l ++ r ++ s).length + 1) + ((l ++ r ++ s).length + 1) := by
        rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
      rw [e]
      simp only [List.length_append]
      omega

end
end ParityPasses.Lower
