import ParityPasses.Tape

/-!
# A labelled row relative to a uniform row and an independent fair bit

Only the lower bound uses the channel abstraction. The upper bound also uses
the fact that two different secrets agree on half the rows.
-/

namespace ParityPasses

open Finset
open scoped Classical
noncomputable section

variable {Y W : Type} [Fintype Y] [Fintype W]

/-- The lower bound uses bounded densities with orthogonal centred columns. -/
structure Channel (W Y : Type) [Fintype W] [Fintype Y] where
  d : Y → W → ℝ
  lo : ∀ y w, 0 ≤ d y w
  hi : ∀ y w, d y w ≤ 2
  prob : ∀ w, av (fun y => d y w) = 1
  orth : ∀ v w, av (fun y => (d y v - 1) * (d y w - 1)) = if v = w then 1 else 0

def wt (D : Channel W Y) (w : W) (l : List Y) := (l.map (fun y => D.d y w)).prod

lemma wt_nonneg (D : Channel W Y) (w : W) (l : List Y) : 0 ≤ wt D w l := by
  induction l with
  | nil => simp [wt]
  | cons y l ih => exact mul_nonneg (D.lo y w) ih

lemma wt_append (D : Channel W Y) (w : W) (l r : List Y) :
    wt D w (l ++ r) = wt D w l * wt D w r := by simp [wt]

lemma wt_mean (D : Channel W Y) (w : W) (n : ℕ) :
    tapes n (wt D w) = 1 := by
  induction n with
  | zero => simp [empty, wt]
  | succ n ih =>
    rw [snoc]
    simp only [wt_append, scale,
      show ∀ y, wt D w [y] = D.d y w by intro y; simp [wt], D.prob, mul_one]
    exact ih

open Matrix

variable {n : ℕ}

def law (y : Mask n × Bit) (v : Mask n) : ℝ := if v ⬝ᵥ y.1 = y.2 then 2 else 0

lemma sample (v : Mask n) (f : Mask n × Bit → ℝ) :
    av (fun y => law y v * f y) = av (fun a => f (label v a)) := by
  rw [product]
  apply ext; intro a
  simp [law, label, ite_mul, av, size, Bit, ZMod.card]

lemma flip (v w : Mask n) (h : v ≠ w) :
    av (fun a => law (label v a) w) = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let e : Mask n := Pi.single i (1:Bit)
  let f := fun a => law (label v a) w
  have add : ∀ a, f a + f (a + e) = 2 := by
    intro a
    simp only [f, label, law, dotProduct_add, e, dotProduct_single, mul_one]
    have bit : ∀ a b c d : Bit, c ≠ d →
        (if b = a then (2 : ℝ) else 0) + (if b + d = a + c then 2 else 0) = 2 := by
      intro a b c d ne
      have ee : b = a ↔ b + d ≠ a + c := by
        have t : ∀ a b c d : Bit, c ≠ d → (b = a ↔ b + d ≠ a + c) := by decide
        exact t _ _ _ _ ne
      split_ifs <;> norm_num <;> tauto
    exact bit _ _ _ _ hi
  have eq : av f = av (fun a => f (a + e)) := equiv (Equiv.addRight e) f
  have z := ParityPasses.ext add
  rw [plus, ← eq, const] at z
  change av f = 1
  linarith

lemma law_normalized (v : Mask n) : av (fun y => law y v) = 1 := by
  simpa using sample v (fun _ => 1)

def parity (n : ℕ) : Channel (Mask n) (Mask n × Bit) where
  d := law
  lo := fun y w => by unfold law; split <;> norm_num
  hi := fun y w => by unfold law; split <;> norm_num
  prob := law_normalized
  orth := by
    intro v w
    have e : av (fun y => law y v * law y w) = if v = w then 2 else 1 := by
      rw [sample v (fun y => law y w)]
      by_cases h : v = w
      · subst w; simp [law, label]
      · rw [if_neg h]; exact flip _ _ h
    have p : ∀ y, (law y v - 1) * (law y w - 1) = law y v * law y w - law y v - law y w + 1 :=
      fun _ => by ring
    simp_rw [p, plus, minus, law_normalized, const, e]
    split <;> norm_num

lemma planted (v : Mask n) (m : ℕ) (f : List (Mask n × Bit) → ℝ) :
    tapes m (fun x => wt (parity n) v x * f x) =
    tapes m (fun x => f (x.map (label v))) := by
  induction m generalizing f with
  | zero => simp [empty, wt]
  | succ m ih =>
    rw [snoc, snoc]
    have e : ∀ l : List (Mask n × Bit),
        av (fun y => wt (parity n) v (l ++ [y]) * f (l ++ [y])) =
        wt (parity n) v l * av (fun a => f (l ++ [label v a])) := by
      intro l
      simp only [wt_append, mul_assoc, scale]
      have h : ∀ y, wt (parity n) v [y] = law y v := by intro y; simp [wt, parity]
      simp_rw [h, sample v (fun y => f (l ++ [y]))]
    simp_rw [e]
    rw [ih (fun l => av (fun a => f (l ++ [label v a])))]
    simp

end
end ParityPasses
