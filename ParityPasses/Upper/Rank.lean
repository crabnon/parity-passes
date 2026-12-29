import ParityPasses.Upper.Orbits

/-!
# Counting trajectories confined to a fixed set
-/

namespace ParityPasses.Krylov

open Finset Matrix
open scoped Classical
noncomputable section

variable {n r d k : ℕ}

def bad (d : ℕ) (H : Finset (Mask n)) :=
  univ.filter fun A : Mat n => ∃ x : Mask n, x ≠ 0 ∧ ∀ i < d, (A^i) *ᵥ x ∈ H

def span (F : Matrix (Fin r) (Fin n) Bit) := univ.image (fun c : Mask r => c ᵥ* F)

def frac (S : Finset (Mat n)) : ℝ := S.card / (((2 : ℝ)^n)^n)

lemma chain_fraction (r : ℕ) (H : Finset (Mask n))
    (T : Matrix (Fin r) (Fin n) Bit → Finset (Mask n)) (U : ℕ)
    (cap : ∀ F, (T F).card ≤ U) :
    frac (chain r H T) ≤ (H.card / (2 : ℝ)^n)^r * U := by
  have g : ((chain r H T).card : ℝ) * ((2 : ℝ)^n)^r ≤
      (H.card : ℝ)^r * U * ((2 : ℝ)^n)^n := by exact_mod_cast chain_count r H T U cap
  rw [frac, div_pow, div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact g

theorem orbit_bound (d : ℕ) (H : Finset (Mask n)) :
    frac (bad d H) ≤ (H.card / (2 : ℝ)^n)^d * (2 : ℝ)^n +
    ∑ r ∈ Ico 1 d, (H.card / (2 : ℝ)^n)^r * 2^r := by
  let A := chain d H (fun _ => univ)
  let B := fun r => chain r H span
  have sub : bad d H ⊆ A ∪ (Ico 1 d).biUnion B := by
    intro M h
    obtain ⟨x, ne, ok⟩ := (mem_filter.mp h).2
    rcases alternatives M x ne d with y|⟨r, hr, s, c, v⟩
    · exact mem_union_left _ (trajectory M x d H (fun _ => univ) ok y (mem_univ _))
    · refine mem_union_right _ (mem_biUnion.mpr ⟨r, hr, trajectory M x r H span ?_ s ?_⟩)
      · exact fun i hi => ok i (hi.trans (mem_Ico.mp hr).2)
      · exact mem_image.mpr ⟨c, mem_univ _, v.symm⟩
  have e := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have f : frac (bad d H) ≤ frac A + ∑ r ∈ Ico 1 d, frac (B r) := by
    unfold frac
    rw [← ParityPasses.sum_div_const, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)
  apply f.trans; apply add_le_add
  · simpa using chain_fraction d H (fun _ => univ) (2^n) (by simp [Mask, Bit, ZMod.card])
  · apply sum_le_sum; intro r _
    have t : ∀ F : Matrix (Fin r) (Fin n) Bit, (span F).card ≤ 2^r := by
      intro F; apply card_image_le.trans; simp [Mask, Bit, ZMod.card]
    simpa using chain_fraction r H span (2^r) t

end
end ParityPasses.Krylov
