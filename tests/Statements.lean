import ParityPasses

/- Client-side statements for the bit and sign formulations. -/

open ParityPasses Filter
open scoped Classical

set_option autoImplicit false

example (n P m : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ P) :
    (∃ S, feasible n P m S (2 / 3)) ↔ n < m :=
  sample_threshold n P m hn hp

def attainable (n P m s : ℕ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (G : Ordered.Graph n Z),
    Fintype.card Z ≤ 2^s ∧ 2 / 3 ≤ Ordered.probability G P m

example (n P m : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ P) :
    (∃ S, attainable n P m S) ↔ n + 1 ≤ m := by
  simp only [attainable, ← Ordered.feasible_iff_graph]
  exact sample_threshold n P m hn hp

example (n P m : ℕ) (hn : 2^16 ≤ n) (hp : 1 ≤ P)
    (hl : n + 1 ≤ m) (hu : m ≤ 2^(n / 1024)) :
    ∃ S : ℕ, IsLeast {s | attainable n P m s} S ∧
      ((n : ℝ) + (n : ℝ)^2 / P) / (1 + 2^22) ≤ S ∧
      (S : ℝ) ≤ 360 * ((n : ℝ) + (n : ℝ)^2 / P) := by
  simp only [attainable, ← Ordered.feasible_iff_graph]
  refine ⟨space n P m, (space_spec n P m (by omega) hp hl).1, ?_⟩
  rw [show (1 : ℝ) + 2^22 = 4194305 by norm_num]
  exact tradeoff n P m hn hp hl hu

example (n P : ℕ) (Z : Type) (G : Ordered.Graph n Z) :
    Ordered.probability G P 0 = 1 / (2 : ℝ)^n := by
  rw [Ordered.probability_eq, Lower.success_empty]

example (n P m : ℕ) (hp : 0 < P) (hm : n + 1 ≤ m) :
    feasible n P m ((n + 1) ^ 2) (3 / 4) := by
  rw [sq, show (3 : ℝ) / 4 = 1 - 1 / 2 * (1 / (2 : ℝ)^1) by norm_num]
  exact Krylov.one_pass P m 1 hp hm

example (n P m : ℕ) (hn : 65536 ≤ n) (hp : 1 ≤ P)
    (hl : n + 1 ≤ m) (hu : m ≤ 2^(n / 1024)) :
    ∃ S : ℕ, IsLeast {s | feasible n P m s (2 / 3)} S ∧
      ((n : ℝ) + (n : ℝ)^2 / P) / 4194305 ≤ S ∧
      (S : ℝ) ≤ 360 * ((n : ℝ) + (n : ℝ)^2 / P) :=
  ⟨_, (space_spec n P m (by omega) hp hl).1, tradeoff n P m hn hp hl hu⟩

example (n r m P S : ℕ) (hr : r ≥ 64) (hn : n ≥ 1024 * r)
    (hp : P ≥ 1) (hm : m ≤ 2^r) (prod : P * S ≤ r^2)
    (Z : Type) [Fintype Z] (size : Fintype.card Z ≤ 2^S)
    (G : Ordered.Graph n Z) :
    Ordered.probability G P m ≤ 1 / (2 : ℝ)^r := by
  rw [Ordered.probability_eq]
  exact Lower.success_bound _ _ _ _ _ S r hp hr hn hm size (by simpa [sq] using prod)

example (n P m : ℕ) (hn : 16 ≤ n) (hp : P ≥ 1) (hm : n + 8 ≤ m) :
    ∃ S, P * S ≤ 360 * (P * n + n^2) ∧ feasible n P m S (97 / 100) := by
  obtain ⟨S, cost, Z, fZ, F, u, out, width, prob⟩ :=
    Krylov.all_passes n P m 8 hn le_rfl hp hm
  refine ⟨S, by simpa [sq] using cost, Z, fZ, F, u, out, width, ?_⟩
  exact le_trans (by norm_num) prob

-- The small-product assertion in the abstract, without a power saving.
example (p s : ℕ → ℕ)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (p n : ℝ) * s n ≤ ε * (n : ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (Z : Type) [Fintype Z] (G : Ordered.Graph n Z),
      0 < p n → m ≤ 2^(n / 1024) → Fintype.card Z ≤ 2^(s n) →
      Ordered.probability G (p n) m ≤ 1 / (2 : ℝ)^(n / 1024) :=
  Ordered.subquadratic p s small

example (p : ℕ → ℕ) (slow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ)^ε)
    (δ η C : ℝ) (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (S m : ℕ) (Z : Type) [Fintype Z] (G : Ordered.Graph n Z),
      0 < p n → (S : ℝ) ≤ C * (n : ℝ)^(2 - δ) →
      (m : ℝ) ≤ (2 : ℝ)^(C * (n : ℝ)^(1 - η)) → Fintype.card Z ≤ 2^S →
      Ordered.probability G (p n) m ≤ 1 / (2 : ℝ)^(n / 1024) :=
  Ordered.section25 p slow δ η C hd he

#print axioms ParityPasses.tradeoff
#print axioms ParityPasses.sample_threshold
#print axioms ParityPasses.Lower.success_bound
#print axioms ParityPasses.Ordered.subquadratic
#print axioms ParityPasses.Ordered.section25
#print axioms ParityPasses.Ordered.feasible_iff_graph
