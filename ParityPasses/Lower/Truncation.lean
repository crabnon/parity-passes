import ParityPasses.Lower.Growth

/-!
# Averaging at a merge and truncating the planted numerator

Q counts every reference path. L is the ratio on arrival and B is the ratio
after deletion.
-/

namespace ParityPasses.Lower

open Finset
open scoped Classical
noncomputable section

variable {X Y W Z : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]

variable [Nonempty X]

lemma mass_mul_ratio (p : X → Prop) (f : X → ℝ) :
    mass p * (cell p f / mass p) = cell p f := by
  by_cases h : (univ.filter p).Nonempty
  · have e : 0 < mass p := by
      rw [mass_eq_card_div]; exact div_pos (by exact_mod_cast card_pos.mpr h) (size_pos X)
    rw [mul_div_cancel₀ _ e.ne']
  · simp [raw, mass_eq_card_div, not_nonempty_iff_eq_empty.mp h]

lemma condition (g : X → Z) (f : X → ℝ) (b : Z → ℝ) :
    av (fun x => b (g x) * f x) =
    av (fun x => b (g x) * (cell (fun t => g t = g x) f / mass (fun t => g t = g x))) := by
  rw [← sum_cell g, ← sum_cell g (fun x => b (g x) * (cell (fun t => g t = g x) f /
    mass (fun t => g t = g x)))]
  apply sum_congr rfl
  intro z _
  have e : ∀ (a : Z → ℝ), cell (fun x => g x = z) (fun x => a (g x)) =
      mass (fun x => g x = z) * a z := by
    intro a
    rw [← cell_const]
    apply ext; intro x
    by_cases h : g x = z <;> simp [h]
  rw [e (fun u => b u * (cell (fun t => g t = u) f / mass (fun t => g t = u))),
    mul_left_comm, mass_mul_ratio, ← cell_mul]
  apply ext; intro x
  by_cases h : g x = z <;> simp [h]

omit [Nonempty X] in
lemma conditional_le (p : X → Prop) (f : X → ℝ) (c : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hc : 0 ≤ c) (lim : ∀ x, f x ≤ c) :
    0 ≤ cell p f / mass p ∧ cell p f / mass p ≤ c := by
  refine ⟨div_nonneg (cell_nonneg _ hf) (mass_nonneg _), ?_⟩
  rcases (mass_nonneg p).eq_or_lt with h|h
  · rw [← h, div_zero]; exact hc
  apply (div_le_iff₀ h).mpr
  rw [mul_comm, ← cell_const]
  apply mono; intro x; split <;> simp [lim]

omit [Fintype Z] in
lemma conditional_sum (g : X → Z) (f : X → W → ℝ) (b : W → ℝ) (x : X) :
    1 + av (fun w => b w * (cell (fun t => g t = g x) (fun t => f t w) /
      mass (fun t => g t = g x))) =
    cell (fun t => g t = g x) (fun t => 1 + av (fun w => b w * f t w)) /
      mass (fun t => g t = g x) := by
  let p := fun t => g t = g x
  have hp : 0 < mass p := by
    rw [mass_eq_card_div]; apply div_pos _ (size_pos X)
    have e : (univ.filter p).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast card_pos.mpr e
  have he : cell p (fun t => 1 + av (fun w => b w * f t w)) =
      mass p + av (fun w => b w * cell p (fun t => f t w)) := by
    simp only [← cell_mul]
    unfold mass cell
    rw [commute (fun w t => if p t then b w * f t w else 0), ← plus]
    apply ext; intro t
    by_cases ht : p t <;> simp [ht, av]
  rw [he, add_div, div_self hp.ne', div_eq_mul_inv (av _), ← right]
  congr 1; apply ext; intro w; rw [div_eq_mul_inv, mul_assoc]

lemma merge (g : X → Z) (f : X → W → ℝ) (b : W → ℝ)
    (hf : ∀ x w, 0 ≤ f x w) (hb : ∀ w, 0 ≤ b w) (h : ℕ) :
    av (fun x => (1 + av (fun w => b w * (cell (fun t => g t = g x) (fun t => f t w) /
      mass (fun t => g t = g x))))^h) ≤
    av (fun t => (1 + av (fun w => b w * f t w))^h) := by
  simp_rw [conditional_sum]
  let a := fun t => 1 + av (fun w => b w * f t w)
  have ha : ∀ t, 0 ≤ a t := fun t => add_nonneg zero_le_one
      (pos (fun w => mul_nonneg (hb w) (hf t w)))
  rw [← sum_cell g, ← sum_cell g (fun t => (1 + av (fun w => b w * f t w))^h)]
  apply sum_le_sum; intro z _
  apply le_trans _ (jensen (fun t => g t = z) a ha h)
  rw [← cell_const]
  apply mono; intro x; by_cases hx : g x = z <;> simp [hx, a]
end

noncomputable section

variable {X Y W Z : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]
variable (D : Channel W Y) (F : Program Y Z) (a : ℕ) (u : Z) (K : ℝ)

/-- Reference probability before any deletion. -/
def Q (F : Program Y Z) (a : ℕ) (u : Z) (n : ℕ) (z : Z) :=
  tapes n (fun l => if walk F a u l = z then 1 else 0)

def numerator (F : Program Y Z) (a : ℕ) (u : Z) (n : ℕ)
    (z : Z) (v : List Y → W → ℝ) (w : W) :=
  tapes n (fun l => if walk F a u l = z then v l w else 0)
variable [Nonempty Y]

/-- Weight on arrival. The preceding prefix is tested before taking a step. -/
def keep (D : Channel W Y) (F : Program Y Z) (a : ℕ) (u : Z) (K : ℝ) :
    ℕ → List Y → W → ℝ
  | 0, _, _ => 1
  | n + 1, l, w =>
    let z := walk F a u (l.take n)
    if numerator F a u n z (keep D F a u K n) w / Q F a u n z ≤ K
    then keep D F a u K n (l.take n) w * D.d (l.getD n (Classical.ofNonempty)) w
    else 0

def L (n : ℕ) (z : Z) (w : W) :=
  numerator F a u n z (keep D F a u K n) w / Q F a u n z

def B (n : ℕ) (z : Z) (w : W) :=
  if L D F a u K n z w ≤ K then L D F a u K n z w else 0

def incoming (n : ℕ) (l : List Y) (w : W) :=
  B D F a u K n (walk F a u (l.take n)) w * D.d (l.getD n (Classical.ofNonempty)) w

omit [Fintype Z] [Nonempty Y] in
lemma Q_nonneg (n : ℕ) (z : Z) : 0 ≤ Q F a u n z :=
  pos fun _ => by dsimp only; split <;> norm_num

omit [Fintype Z] in
lemma next (n : ℕ) (l : List Y) (hl : l.length = n) (y : Y) (w : W) :
    keep D F a u K (n + 1) (l ++ [y]) w =
    if L D F a u K n (walk F a u l) w ≤ K then keep D F a u K n l w * D.d y w else 0 := by
  subst n
  rw [keep]
  simp [List.getD, L]

omit [Fintype Z] in
lemma inc (n : ℕ) (l : List Y) (hl : l.length = n) (y : Y) (w : W) :
    incoming D F a u K n (l ++ [y]) w = B D F a u K n (walk F a u l) w * D.d y w := by
  subst n; simp [incoming, List.getD]

omit [Fintype Z] in
lemma keep_nonneg (n : ℕ) (l : List Y) (w : W) : 0 ≤ keep D F a u K n l w := by
  induction n generalizing l with
  | zero => simp [keep]
  | succ n ih =>
    rw [keep]
    split
    · exact mul_nonneg (ih _) (D.lo _ _)
    · exact le_rfl

omit [Fintype Z] in
lemma L_nonneg (n : ℕ) (z : Z) (w : W) : 0 ≤ L D F a u K n z w :=
  div_nonneg (pos fun _ => by dsimp only; split; exact keep_nonneg _ _ _ _ _ _ _ _; exact le_rfl)
    (Q_nonneg F a u n z)

omit [Fintype Z] in
lemma B_nonneg (n : ℕ) (z : Z) (w : W) : 0 ≤ B D F a u K n z w := by
  unfold B; split; exact L_nonneg _ _ _ _ _ _ _ _; exact le_rfl

omit [Fintype Z] in
lemma B_le_L (n : ℕ) (z : Z) (w : W) : B D F a u K n z w ≤ L D F a u K n z w := by
  unfold B; split; exact le_rfl; exact L_nonneg _ _ _ _ _ _ _ _

omit [Fintype Z] in
lemma B_le (hk : 1 ≤ K) (n : ℕ) (z : Z) (w : W) : B D F a u K n z w ≤ K := by
  unfold B; split; assumption; linarith

lemma update (n : ℕ) (z : Z) (w : W) :
    L D F a u K (n + 1) z w =
    numerator F a u (n + 1) z (incoming D F a u K n) w / Q F a u (n + 1) z := by
  unfold L numerator
  congr 1
  rw [snoc, snoc, tapes_comm, tapes_comm]
  apply ext; intro y
  let g := fun x : Fin n → Y => walk F a u (List.ofFn x)
  let f := fun x : Fin n → Y => keep D F a u K n (List.ofFn x) w
  let b := fun t => if F (a + n) t y = z ∧ L D F a u K n t w ≤ K then D.d y w else 0
  apply Eq.trans _ ((condition g f b).trans _)
  · apply ext; intro x
    have h := List.length_ofFn (f := x)
    dsimp only
    rw [next D F a u K n _ h, walk_append, h]
    simp only [walk, b, g, f]
    split_ifs <;> simp_all only [and_self, mul_comm, zero_mul, not_true_eq_false]
  · apply ext; intro x
    have h := List.length_ofFn (f := x)
    dsimp only
    rw [inc D F a u K n _ h, walk_append, h]
    change b (g x) * L D F a u K n (g x) w =
      if F (a + n) (g x) y = z then B D F a u K n (g x) w * D.d y w else 0
    unfold b B
    split_ifs <;> simp_all only [and_self, mul_comm, zero_mul, not_true_eq_false] <;> tauto

/-- If every input prefix leaves the state fixed, no mass is ever deleted. -/
lemma stationary (n : ℕ) (w : W) (hk : 1 ≤ K) (fixed : ∀ l, walk F a u l = u) :
    L D F a u K n u w = 1 := by
  induction n with
  | zero => simp [L, numerator, Q, empty, walk, keep]
  | succ n ih =>
    rw [update]
    simp only [numerator, Q, fixed, ite_true, tapes_const, div_one]
    rw [snoc, ← tapes_const (Y := Y) n 1]
    apply tapes_congr
    intro l hl
    simp only [inc D F a u K n l hl, fixed, B, ih, if_pos hk, one_mul, D.prob]

omit [Fintype Z] in
lemma L_zero_le (z : Z) (w : W) : L D F a u K 0 z w ≤ 1 := by
  simp only [L, numerator, Q, empty, walk, keep]; split <;> norm_num

lemma L_le (hk : 1 ≤ K) (n : ℕ) (z : Z) (w : W) : L D F a u K n z w ≤ 2 * K := by
  cases n with
  | zero => exact (L_zero_le _ _ _ _ _ _ _).trans (by linarith)
  | succ n =>
    rw [update]
    let y := fun x : Fin (n + 1) → Y => incoming D F a u K n (List.ofFn x) w
    apply (conditional_le (fun x : Fin (n + 1) → Y => walk F a u (List.ofFn x) = z) y (2 * K)
      (fun _ => mul_nonneg (B_nonneg _ _ _ _ _ _ _ _) (D.lo _ _)) (by linarith) ?_).2
    intro x
    unfold y incoming
    rw [mul_comm]
    exact mul_le_mul (D.hi _ _) (B_le D F a u K hk _ _ _) (B_nonneg _ _ _ _ _ _ _ _) (by norm_num)

end
end ParityPasses.Lower
