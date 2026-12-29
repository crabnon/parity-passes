import ParityPasses.Lower.Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The question in Section 2.5 of Lyu, Tal, Wu and Yang

A path has states at both ends of each scan, with the last state of one scan
equal to the first of the next. We verify this description directly against
the iterated list computation before using the finite lower bound.
-/

namespace ParityPasses.Ordered

open Filter Matrix
open scoped Classical
noncomputable section

variable {n m P : ℕ} {Z : Type}

inductive Sign | plus | minus

def sign (b : Bit) : Sign := if b = 0 then .plus else .minus

structure Graph (n : ℕ) (Z : Type) where
  start : Z
  edge : ℕ → ℕ → Z → Mask n → Sign → Z
  answer : Z → Mask n

def accepts (G : Graph n Z) (P : ℕ) (w : Mask n) (a : Fin m → Mask n) :=
  ∃ v : ℕ → ℕ → Z, v 0 0 = G.start ∧
    (∀ p < P, ∀ i : Fin m, v p (i.val + 1) =
      G.edge p i.val (v p i.val) (a i) (sign (a i ⬝ᵥ w))) ∧
    (∀ p < P, v (p + 1) 0 = v p m) ∧ G.answer (v P 0) = w

def code (G : Graph n Z) : Machine (Mask n × Bit) Z :=
  fun p i z y => G.edge p i z y.1 (sign y.2)

lemma increment {X : Type} (F : Program X Z) (z : Z) (a : Fin m → X) (i : Fin m) :
    walk F 0 z ((List.ofFn a).take (i.val + 1)) =
      F i.val (walk F 0 z ((List.ofFn a).take i.val)) (a i) := by
  have e : i.val < (List.ofFn a).length := by simp
  rw [List.take_succ_eq_append_getElem e, walk_append]
  simp [walk, List.length_take]

/-- A path reads the same signed equations as the deterministic list computation. -/
theorem same (G : Graph n Z) (w : Mask n) (a : Fin m → Mask n) :
    accepts G P w a ↔
      G.answer (origin (code G) G.start ((List.ofFn a).map (label w)) P) = w := by
  let l := (List.ofFn a).map (label w)
  let V := fun p i => walk (code G p) 0 (origin (code G) G.start l p) (l.take i)
  have edge (p : ℕ) (i : Fin m) :
      V p (i.val + 1) = G.edge p i.val (V p i.val) (a i) (sign (a i ⬝ᵥ w)) := by
    unfold V l
    rw [List.map_ofFn, increment, Function.comp_apply, label_eq]
    rfl
  have glue (p : ℕ) : V (p + 1) 0 = V p m := by
    have e : l.take m = l := List.take_of_length_le (by simp [l])
    simp [V, walk, origin, e]
  have last : V P 0 = origin (code G) G.start l P := by simp [V, walk]
  change accepts G P w a ↔ G.answer (origin (code G) G.start l P) = w
  rw [←last]
  constructor
  · rintro ⟨v, start, moves, join, output⟩
    have unique (p : ℕ) (hp : p ≤ P) : v p 0 = V p 0 := by
      induction p with
      | zero => simpa [V, origin, walk] using start
      | succ p ih =>
        have aux (i : ℕ) (hi : i ≤ m) : v p i = V p i := by
          induction i with
          | zero => exact ih (by omega)
          | succ i hi' =>
            have t := moves p hp ⟨i, hi⟩
            have u := edge p ⟨i, hi⟩
            simp only [hi' (by omega)] at t
            exact t.trans u.symm
        rw [join p hp, glue]; exact aux m le_rfl
    rwa [←unique P le_rfl]
  · intro hit
    exact ⟨V, by simp [V, walk, origin], fun p _ => edge p, fun p _ => glue p, hit⟩

/-- Average success of a branching program with sign labels. -/
def probability (G : Graph n Z) (P m : ℕ) : ℝ :=
  av fun w : Mask n => av fun a : Fin m → Mask n => if accepts G P w a then 1 else 0

theorem probability_eq (G : Graph n Z) (P m : ℕ) :
    probability G P m = success (code G) G.start P m G.answer := by
  simp only [probability, same]
  rfl

/-- The change of labels from bits to signs preserves both width and success. -/
theorem feasible_iff_graph (n P m S : ℕ) (q : ℝ) :
    feasible n P m S q ↔
      ∃ (Z : Type) (_ : Fintype Z) (G : Graph n Z),
        Fintype.card Z ≤ 2^S ∧ q ≤ probability G P m := by
  constructor
  · rintro ⟨Z, inst, F, u, out, width, ok⟩
    let bit : Sign → Bit := fun a => match a with
      | .plus => 0
      | .minus => 1
    have back (b : Bit) : bit (sign b) = b := by
      rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) b with rfl | rfl <;> rfl
    let G : Graph n Z := ⟨u, fun p i z a s => F p i z (a, bit s), out⟩
    have sameCode : code G = F := by
      funext p i z y
      change F p i z (y.1, bit (sign y.2)) = _
      rw [back]
    refine ⟨Z, inst, G, width, ?_⟩
    rw [probability_eq, sameCode]
    exact ok
  · rintro ⟨Z, inst, G, width, ok⟩
    rw [probability_eq] at ok
    exact ⟨Z, inst, code G, G.start, G.answer, width, ok⟩

lemma eventually_large (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

lemma dominates (a b C : ℝ) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^a ≤ (n : ℝ)^b := by
  filter_upwards [eventually_large (b - a) C (by linarith), eventually_ge_atTop 1] with n e hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_right e (Real.rpow_nonneg hp.le a)).trans
  rw [← Real.rpow_add hp, sub_add_cancel]

/-- A subquadratic product forces exponentially small success throughout
the sample range, even without a polynomial saving. -/
theorem subquadratic (p s : ℕ → ℕ)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (p n : ℝ) * s n ≤ ε * (n : ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (Z : Type) [Fintype Z] (G : Graph n Z),
      0 < p n → m ≤ 2^(n / 1024) → Fintype.card Z ≤ 2^(s n) →
      probability G (p n) m ≤ 1 / (2 : ℝ)^(n / 1024) := by
  filter_upwards [small (1 / 2048^2) (by norm_num), eventually_ge_atTop 65536] with n h hn
  intro m Z _ G hp hm hw
  let r := n / 1024
  have scale : (n : ℝ) ≤ 2048 * r := by
    exact_mod_cast (show n ≤ 2048 * r by unfold r; omega)
  have goal : (p n : ℝ) * s n ≤ r * (r : ℝ) := by
    nlinarith only [h, pow_le_pow_left₀ (Nat.cast_nonneg n) scale 2]
  rw [probability_eq]
  exact Lower.success_bound _ _ _ _ _ (s n) r hp (by unfold r; omega) (by unfold r; omega)
    hm hw (by exact_mod_cast goal)

def subpoly (passes : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (passes n : ℝ) ≤ (n : ℝ)^ε

/-- The two polynomial savings may be different. The threshold in n is
uniform in the machine, its width, and the number of samples. -/
theorem section25 (passes : ℕ → ℕ) (slow : subpoly passes) (δ η C : ℝ)
    (save : 0 < δ) (less : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (S m : ℕ) (Z : Type) [Fintype Z] (G : Graph n Z),
      0 < passes n → (S : ℝ) ≤ C * (n : ℝ)^(2 - δ) →
      (m : ℝ) ≤ (2 : ℝ)^(C * (n : ℝ)^(1 - η)) → Fintype.card Z ≤ 2^S →
      probability G (passes n) m ≤ 1 / (2 : ℝ)^(n / 1024) := by
  filter_upwards [slow (δ / 2) (by linarith),
    dominates (δ / 2 + (2 - δ)) 2 (2048^2 * C) (by linarith),
    dominates (1 - η) 1 (2048 * C) (by linarith),
    eventually_ge_atTop 65536] with n passes_le cost data hn
  intro S m Z _ G hp hs hm hw
  let r := n / 1024
  have scale : (n : ℝ) ≤ 2048 * r := by
    exact_mod_cast (show n ≤ 2048 * r by unfold r; omega)
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_two, Real.rpow_add pos] at cost
  rw [Real.rpow_one] at data
  have product : passes n * S ≤ r * r := by
    have p := mul_le_mul passes_le hs (Nat.cast_nonneg S) ((Nat.cast_nonneg _).trans passes_le)
    have goal : (passes n : ℝ) * S ≤ r * (r : ℝ) := by
      nlinarith only [p, cost, pow_le_pow_left₀ pos.le scale 2]
    exact_mod_cast goal
  have samples : m ≤ 2^r := by
    have h := hm.trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show C * (n : ℝ)^(1 - η) ≤ (r : ℝ) by linarith))
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  rw [probability_eq]
  exact Lower.success_bound _ _ _ _ _ S r hp (by unfold r; omega) (by unfold r; omega)
    samples hw product

end
end ParityPasses.Ordered
