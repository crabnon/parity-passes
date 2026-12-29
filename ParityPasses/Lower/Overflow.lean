import ParityPasses.Lower.Factor

/-!
# Sum first over boundary states and then over checks
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {X Y W Z : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]
variable {P : ℕ} [Nonempty Y]
variable (D : Channel W Y) (F : Machine Y Z) (u : Z) (K : ℝ)

def pr (D : Channel W Y) (m : ℕ) (E : List Y → W → Prop) :=
  av fun w => tapes m fun x => if E x w then wt D w x else 0

lemma sum_firstMass (P p a b c : ℕ) :
    pr D (a + b + c) (earlyAt D F u K P p a b) =
    ∑ z : Ports Z P, firstMass D F u K p a b c z := by
  unfold pr firstMass
  rw [← through]; apply ext; intro w
  rw [← tapes_sum]; apply tapes_congr; intro x _
  rw [sum_eq_single (ports F u P p a b x)]
  · simp
  · intro z _ hz; simp [Ne.symm hz]
  · simp

lemma sum_joint (P p a b c : ℕ) :
    ∑ z : Ports Z P, joint F u p a b c z = 1 := by
  unfold joint
  rw [← tapes_sum]
  simp only [sum_ite_eq, mem_univ, ite_true, tapes_const]

def intervalError (W Y : Type) [Fintype W] [Fintype Y] (P m h : ℕ) (K H : ℝ) :=
  H^4 / K + size (Ports Y P) * ((2 * K)^3 * stateError K H h m W)

variable [Nonempty W]

/-- Only the exceptional term counts all boundary lists. -/
theorem interval_bound (p a b c : ℕ) (hp : p ≤ P) (H : ℝ) (h : ℕ)
    (hk : 1 ≤ K) (hh : 1 ≤ H) :
    pr D (a + b + c) (earlyAt D F u K P p a b) ≤ intervalError W Z P (a + b + c) h K H := by
  have sk : 0 < K := by linarith
  have sh : 0 < H := by linarith
  have nn := zero_le_one.trans (one_le_rate K h W)
  have per : ∀ z : Ports Z P,
      firstMass D F u K p a b c z ≤ joint F u p a b c z * (H^4 / K) +
        (2 * K)^3 * stateError K H h (a + b + c) W := by
    intro z
    by_cases e : linked u p z
    · rw [joint_eq_product F u _ _ _ _ hp z e]
      exact (firstMass_le D F u K _ _ _ _ hp hk z).trans
        (weighted_risk_le D K H h (a + b + c) _ _ _ hk hh
          (show a ≤ a + b + c by omega) (show b ≤ a + b + c by omega) (show c ≤ a + b + c by omega))
    have no : ∀ x, ports F u P p a b x ≠ z := by
      intro x he; exact e (he ▸ ports_linked F u P p a b x)
    simp only [firstMass, joint, no, false_and, ite_false, tapes_const, const, zero_mul, zero_add]
    unfold stateError; positivity
  rw [sum_firstMass]
  apply (sum_le_sum (fun z _ => per z)).trans
  rw [sum_add_distrib, ← sum_mul, sum_joint, one_mul, sum_const, nsmul_eq_mul, card_univ]
  exact le_rfl

def spill (P : ℕ) (x : List Y) (w : W) :=
  ∃ p ≤ P, ∃ a b, a + b ≤ x.length ∧ K < score D F u K P p a b x w

/-- A pass, a left endpoint and a positive length, all indexed from zero. -/
abbrev Index (P m : ℕ) := Fin P × Fin m × Fin m

def alarm (P m : ℕ) (i : Index P m) (x : List Y) (w : W) :=
  i.2.1.val + (i.2.2.val + 1) ≤ m ∧
    earlyAt D F u K P (i.1.val + 1) i.2.1.val (i.2.2.val + 1) x w

omit [Nonempty W] in
lemma exists_first (P : ℕ) (x : List Y) (w : W) (hk : 1 ≤ K) (bad : spill D F u K P x w) :
    ∃ i : Index P x.length, alarm D F u K P x.length i x w := by
  let E : ℕ → Prop := fun j => ∃ p ≤ P, ∃ a b, a + b ≤ x.length ∧
    K < score D F u K P p a b x w ∧ time x.length p a b = j
  have e : ∃ j, E j := by
    obtain ⟨p, hp, a, b, ab, h⟩ := bad
    exact ⟨_, p, hp, a, b, ab, h, rfl⟩
  obtain ⟨p, hp, a, b, ab, h, ht⟩ := Nat.find_spec e
  cases p with
  | zero => exact (h.not_ge ((score_empty D F u K _ _ _ _ _ hk).le.trans hk)).elim
  | succ p =>
    cases b with
    | zero => exact (h.not_ge ((L_zero_le _ _ _ _ _ _ _).trans hk)).elim
    | succ b =>
      refine ⟨(⟨p, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩), ab, h, ?_⟩
      intro q hq i j ij lt
      by_contra! big
      exact Nat.find_min e (lt.trans_eq ht) ⟨q, hq, i, j, ij, big, rfl⟩

omit [Nonempty Y] [Nonempty W] in
lemma union_bound (m : ℕ) (A : List Y → W → Prop) (E : X → List Y → W → Prop)
    (sub : ∀ x : List Y, x.length = m → ∀ w, A x w → ∃ i, E i x w) :
    pr D m A ≤ ∑ i, pr D m (E i) := by
  unfold pr; rw [← through]
  apply mono; intro w; rw [← tapes_sum]
  apply tapes_mono; intro x hx
  have ok : ∀ i, 0 ≤ if E i x w then wt D w x else 0 := by
    intro i; split; exact wt_nonneg _ _ _; exact le_rfl
  split
  · rename_i h
    obtain ⟨i, e⟩ := sub x hx w h
    simpa only [e, ite_true] using single_le_sum (f := fun i => if E i x w then wt D w x else 0)
      (fun i _ => ok i) (mem_univ i)
  · exact sum_nonneg (fun i _ => ok i)

theorem spill_bound (P m h : ℕ) (H : ℝ) (hk : 1 ≤ K) (hh : 1 ≤ H) :
    pr D m (spill D F u K P) ≤ size (Index P m) * intervalError W Z P m h K H := by
  apply (union_bound D m _ (alarm D F u K P m)
    (fun x hx w bad => by subst m; exact exists_first _ _ _ _ _ _ _ hk bad)).trans
  have per : ∀ i : Index P m, pr D m (alarm D F u K P m i) ≤ intervalError W Z P m h K H := by
    rintro ⟨⟨p, hp⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases e : a + (b + 1) ≤ m
    · unfold alarm
      simp only [e, true_and]
      have z := interval_bound D F u K (p + 1) a (b + 1) (m - (a + (b + 1))) (P := P) hp H h hk hh
      rwa [Nat.add_sub_of_le e] at z
    · simp only [alarm, e, false_and, pr, ite_false, tapes_const, const]
      have sk : 0 < K := by linarith
      have sh : 0 < H := by linarith
      have nn := zero_le_one.trans (one_le_rate K h W)
      unfold intervalError stateError size; positivity
  exact (sum_le_sum (fun i _ => per i)).trans_eq (by rw [sum_const, nsmul_eq_mul, card_univ]; rfl)

end
end ParityPasses.Lower
