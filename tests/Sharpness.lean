import ParityPasses

/-!
# Two equations in two dimensions

For fixed rows a decoder gets at most one secret right for each distinct
label string. A consistent decoder attains this bound. We count the strings
on the sixteen possible tapes to test the dimension cutoff in Theorem 1.
-/

open ParityPasses Finset

set_option autoImplicit false

namespace Sharpness

private lemma image_bound {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (g : X → Y) (f : Y → X) :
    let score := av fun x => if f (g x) = x then 1 else 0
    let best := ((univ.image g).card : ℝ) / size X
    score ≤ best ∧ ((∀ x, g (f (g x)) = g x) → score = best) := by
  let hit := univ.filter (fun x => f (g x) = x)
  have inj : Set.InjOn g hit := by
    intro x hx y hy h
    exact (mem_filter.mp hx).2.symm.trans ((congrArg f h).trans (mem_filter.mp hy).2)
  have sub : hit.image g ⊆ univ.image g := image_subset_image (subset_univ _)
  dsimp only
  rw [av, sum_boole, ← card_image_of_injOn inj]
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub)
    (by unfold size; positivity), ?_⟩
  intro fit
  have rev : univ.image g ⊆ hit.image g := by
    apply image_subset_iff.mpr
    intro x _
    exact mem_image.mpr ⟨f (g x), mem_filter.mpr ⟨mem_univ _, congrArg f (fit x)⟩, fit x⟩
  rw [Subset.antisymm sub rev]

private def count (l : List (Mask 2)) : ℕ :=
  (univ.image (fun x : Mask 2 => l.map (label x))).card

private lemma average :
    tapes 2 (fun l => (count l : ℝ) / size (Mask 2)) = 43 / 64 := by
  have total : (∑ a : Fin 2 → Mask 2, count (List.ofFn a)) = 43 := by decide
  unfold tapes av
  dsimp only
  rw [← sum_div_const, ← Nat.cast_sum, total, size_mask]
  norm_num [size, Mask, Bit, ZMod.card]

theorem optimum (P : ℕ) (hp : 0 < P) :
    IsGreatest {q : ℝ | ∃ S, feasible 2 P 2 S q} (43 / 64) := by
  let F := record (Y := Mask 2 × Bit) 2
  let z : Fin 2 → Mask 2 × Bit := fun _ => (0, 0)
  let out := fun w : Fin 2 → Mask 2 × Bit => Krylov.solve (List.ofFn w)
  refine ⟨⟨6, _, inferInstance, pad F 1 2, z, out, ?_, ?_⟩, ?_⟩
  · simp [Mask, Bit, ZMod.card]
  · rw [padded F z out 1 2 P 2 hp le_rfl, success, ← tapes_comm, ← average]
    apply tapes_mono
    intro l hl
    have eq (x : Mask 2) : out (origin F z (l.map (label x)) 1) =
        Krylov.solve (l.map (label x)) := by
      unfold out F
      rw [snapshot _ _ _ (by rw [List.length_map, hl])]
    simp_rw [eq]
    exact ((image_bound (fun x => l.map (label x)) Krylov.solve).2
      (Krylov.solve_correct l)).ge
  · rintro q ⟨S, Z, _, G, u, ans, _, ok⟩
    apply ok.trans
    rw [success, ← tapes_comm, ← average]
    apply tapes_mono
    intro l _
    exact (image_bound (fun x => l.map (label x)) (fun t => ans (origin G u t P))).1

theorem two_rows (P : ℕ) (hp : 0 < P) : ∃ S, feasible 2 P 2 S (2 / 3) := by
  obtain ⟨S, Z, inst, G, u, ans, width, prob⟩ := (optimum P hp).1
  exact ⟨S, Z, inst, G, u, ans, width, le_trans (by norm_num) prob⟩

#print axioms optimum
#print axioms two_rows

end Sharpness
