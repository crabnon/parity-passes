import ParityPasses.Model

/-!
# Three lists of boundary states

On passes 1 through p we prescribe the states at the start and at both cuts.
Only passes 1 through p - 1 read the suffix before the check on pass p.
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {Y Z : Type} {P : ℕ}
abbrev Bundle (Z : Type) (P : ℕ) := Fin P → Z
/-- The three lists of prescribed states, padded to length P with the start state. -/
abbrev Ports (Z : Type) (P : ℕ) := Bundle Z P × Bundle Z P × Bundle Z P

/-- The first p coordinates read the same sample. All other coordinates stand still. -/
def para (F : Machine Y Z) (P p : ℕ) : Program Y (Bundle Z P) :=
  fun t z y i => if i.val < p then F i.val t (z i) y else z i

lemma coordinate (F : Machine Y Z) (p t : ℕ) (z : Bundle Z P) (l : List Y) (i : Fin P) :
    walk (para F P p) t z l i =
    if i.val < p then walk (F i.val) t (z i) l else z i := by
  induction l generalizing t z with
  | nil => simp [walk]
  | cons y l ih => by_cases h : i.val < p <;> simp [walk, ih, para, h]

def states (F : Machine Y Z) (u : Z) (P p : ℕ) (x : List Y) (a : ℕ) : Bundle Z P :=
  fun i => if i.val < p then walk (F i.val) 0 (origin F u x i.val) (x.take a) else u

def ports (F : Machine Y Z) (u : Z) (P p a b : ℕ) (x : List Y) : Ports Z P :=
  (states F u P p x 0, states F u P p x a, states F u P p x (a + b))

def linked (u : Z) (p : ℕ) (z : Ports Z P) : Prop :=
  ∀ i, (i.val = 0 ∨ p ≤ i.val) → z.1 i = u

def close (p : ℕ) (z : Ports Z P) : Bundle Z P :=
  fun i => if i.val < p - 1 then z.2.2 i else z.1 ⟨0, by have h := i.isLt; omega⟩

def feedback (p : ℕ) (z : Ports Z P) : Bundle Z P :=
  fun i => if h : i.val + 1 < P ∧ i.val + 1 < p then z.1 ⟨i.val + 1, h.1⟩ else close p z i

/-- Each conjunct tests a single piece with the given endpoints. -/
def wires (F : Machine Y Z) (p a b : ℕ) (z : Ports Z P) (l r s : List Y) :=
  walk (para F P p) 0 z.1 l = z.2.1 ∧
  walk (para F P p) a z.2.1 r = z.2.2 ∧
  walk (para F P (p - 1)) (a + b) (close p z) s = feedback p z

variable (F : Machine Y Z) (u : Z)

lemma ports_linked (P p a b : ℕ) (x : List Y) : linked u p (ports F u P p a b x) := by
  intro i hi
  rcases hi with h|h
  · simp [ports, states, h, origin, walk]
  · simp [ports, states, not_lt.mpr h]

lemma prefix_step (P p : ℕ) (l r s : List Y) :
    walk (para F P p) l.length (states F u P p (l ++ r ++ s) l.length) r =
      states F u P p (l ++ r ++ s) (l.length + r.length) := by
  funext i
  rw [coordinate]
  have h : (l ++ r ++ s).take (l.length + r.length) = l ++ r := by
    rw [← List.length_append, List.take_left]
  have h' : (l ++ r ++ s).take l.length = l := by rw [List.append_assoc, List.take_left]
  by_cases hi : i.val < p <;> simp only [
    states, h, h', hi, ite_true, ite_false, walk_append, zero_add]

lemma close_states (P p a b : ℕ) (x : List Y) :
    close p (ports F u P p a b x) = states F u P (p - 1) x (a + b) := by
  funext i; by_cases h : i.val < p - 1
  · simp [close, ports, states, h, show i.val < p by omega]
  · simp [close, ports, states, h, origin, walk]

lemma ports_wired (p : ℕ) (hp : p ≤ P) (l r s : List Y) :
    wires F p l.length r.length (ports F u P p l.length r.length (l ++ r ++ s)) l r s := by
  refine ⟨?_, prefix_step F u P p l r s, ?_⟩
  · simpa [ports] using prefix_step F u P p [] l (r ++ s)
  · funext i; rw [coordinate]
    have h : (l ++ r ++ s).take (l.length + r.length) = l ++ r := by
      rw [← List.length_append, List.take_left]
    by_cases hi : i.val < p - 1
    · have a : i.val < p := by omega
      have b : i.val + 1 < P ∧ i.val + 1 < p := by omega
      simp only [if_pos hi, close, feedback, dif_pos b, ports, states, if_pos a, if_pos b.2, h,
        List.take_zero, walk, origin]
      rw [walk_append (F i.val) 0 _ (l ++ r) s, List.length_append, zero_add]
    · have b : ¬ (i.val + 1 < P ∧ i.val + 1 < p) := by omega
      simp only [if_neg hi, feedback, dif_neg b]

lemma wire_step {p : ℕ} {z : Ports Z P} {l r s : List Y}
    (hw : wires F p l.length r.length z l r s) (i : ℕ) (hp : i + 1 < p) (hi : i + 1 < P) :
    z.1 ⟨i + 1, hi⟩ = walk (F i) 0 (z.1 ⟨i, by omega⟩) (l ++ r ++ s) := by
  let j : Fin P := ⟨i, by omega⟩
  have hl := congrFun hw.1 j
  have hr := congrFun hw.2.1 j
  have hs := congrFun hw.2.2 j
  have h : j.val < p := by dsimp [j]; omega
  rw [coordinate, if_pos h] at hl hr
  have g : j.val < p - 1 := by dsimp [j]; omega
  rw [coordinate, if_pos g, feedback,
      dif_pos (show j.val + 1 < P ∧ j.val + 1 < p from ⟨hi, hp⟩)] at hs
  rw [close, if_pos g] at hs
  rw [← hl] at hr
  rw [← hr] at hs
  rw [walk_append _ _ _ (l ++ r) s, walk_append, List.length_append, zero_add, zero_add]
  exact hs.symm

lemma unique {p : ℕ} {z : Ports Z P} {l r s : List Y}
    (hl : linked u p z) (hw : wires F p l.length r.length z l r s) :
    z = ports F u P p l.length r.length (l ++ r ++ s) := by
  have first : z.1 = states F u P p (l ++ r ++ s) 0 := by
    funext i
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero =>
      have h := hl ⟨0, hi⟩ (Or.inl rfl)
      simp [states, h, walk, origin]
    | succ i ih =>
      by_cases h : i + 1 < p
      · have e := ih (by omega)
        simp [states, show i < p by omega, walk] at e
        rw [wire_step F hw i h hi, e]
        simp [states, h, walk, origin]
      · simpa [states, h] using hl ⟨i + 1, hi⟩ (Or.inr (le_of_not_gt h))
  have x := congrArg (fun q => walk (para F P p) 0 q l) first
  dsimp only at x
  rw [hw.1] at x
  have y : z.2.1 = states F u P p (l ++ r ++ s) l.length := by
    rw [x]; simpa using prefix_step F u P p [] l (r ++ s)
  apply Prod.ext first
  apply Prod.ext y
  rw [← hw.2.1, y, prefix_step]
  rfl

end
end ParityPasses.Lower
