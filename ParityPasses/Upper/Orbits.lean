import ParityPasses.Samples

/-!
# Images of independent vectors under a uniform binary matrix

A trajectory either stays independent or has a first dependence. In the second
case the next image has at most 2^r choices after r independent vectors.
-/

namespace ParityPasses.Krylov

open Finset Matrix
open scoped Classical
noncomputable section

variable {n r d k : ℕ}

def orbit (A : Mat n) (x : Mask n) (r : ℕ) : Matrix (Fin r) (Fin n) Bit :=
  Matrix.of fun i => (A^i.val) *ᵥ x

lemma grow (A : Mat n) (x : Mask n)
    (sur : Function.Surjective (orbit A x r).mulVec)
    (fail : ¬ Function.Surjective (orbit A x (r + 1)).mulVec) :
    ∃ c : Mask r, (A^r) *ᵥ x = c ᵥ* orbit A x r := by
  let F := orbit A x r
  let v := (A^r) *ᵥ x
  have no : ∀ y, F *ᵥ y = 0 → v ⬝ᵥ y = 0 := by
    intro y hy
    by_contra ne
    have zz : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
    have h := zz _ ne
    apply fail
    intro z
    obtain ⟨u, hu⟩ := sur (Fin.init z)
    let a := z (Fin.last r) - v ⬝ᵥ u
    refine ⟨u + a • y, ?_⟩
    funext i
    cases i using Fin.lastCases with
    | last =>
      change v ⬝ᵥ (u + a • y) = _
      rw [dotProduct_add, dotProduct_smul, h]; simp [a]
    | cast j =>
      have eq : F *ᵥ (u + a • y) = Fin.init z := by
        rw [mulVec_add, mulVec_smul, hy, smul_zero, add_zero]; exact hu
      exact congrFun eq j
  obtain ⟨B, hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp sur
  refine ⟨v ᵥ* B, ?_⟩
  have test : ∀ a : Mask n, v ⬝ᵥ a = (v ᵥ* B ᵥ* F) ⬝ᵥ a := by
    intro y
    have z : F *ᵥ (y - B *ᵥ (F *ᵥ y)) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, show F * B = 1 from hB, one_mulVec, sub_self]
    have h := no _ z
    rw [dotProduct_sub, dotProduct_mulVec, dotProduct_mulVec, sub_eq_zero] at h
    exact h
  funext i; simpa [F, v] using test (Pi.single i 1)

lemma alternatives (A : Mat n) (x : Mask n) (ne : x ≠ 0) (d : ℕ) :
    Function.Surjective (orbit A x d).mulVec ∨
    ∃ r ∈ Ico 1 d, Function.Surjective (orbit A x r).mulVec ∧
      ∃ c : Mask r, (A^r) *ᵥ x = c ᵥ* orbit A x r := by
  induction d with
  | zero => left; exact fun _ => ⟨0, by funext i; exact Fin.elim0 i⟩
  | succ d ih =>
    by_cases s : Function.Surjective (orbit A x (d + 1)).mulVec
    · exact Or.inl s
    right
    rcases ih with h|⟨r, mem, t, u⟩
    · obtain ⟨c, e⟩ := grow A x h s
      have a : d ≠ 0 := by
        rintro rfl
        apply ne
        funext i
        have b := congrFun e i
        simpa [vecMul, dotProduct] using b
      exact ⟨d, mem_Ico.mpr (by omega), h, c, e⟩
    · exact ⟨r, mem_Ico.mpr (by have := mem_Ico.mp mem; omega), t, u⟩

def nextRow (F : Matrix (Fin r) (Fin n) Bit) (z : Mask n) (i : Fin r) :=
  if h : i.val + 1 < r then F ⟨i.val + 1, h⟩ else z

def matchesRows (F : Matrix (Fin r) (Fin n) Bit) (z : Mask n) :=
  univ.filter fun A : Mat n => ∀ i, A *ᵥ F i = nextRow F z i

lemma match_count (F : Matrix (Fin r) (Fin n) Bit) (z : Mask n)
    (sur : Function.Surjective F.mulVec) :
    (matchesRows F z).card * (2^n)^r ≤ (2^n)^n := by
  let H := fun j : Fin n => univ.filter fun y : Mask n =>
    F *ᵥ y = fun i => nextRow F z i j
  have sub : (matchesRows F z).card ≤ (Fintype.piFinset H).card := by
    apply card_le_card_of_injOn (fun A : Mat n => fun j => A j)
    · intro A ha
      apply Fintype.mem_piFinset.mpr
      intro j
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      funext i
      rw [← (mem_filter.mp ha).2 i]
      exact dotProduct_comm _ _
    · intro x _ y _ e; exact e
  apply (Nat.mul_le_mul_right _ sub).trans
  rw [Fintype.card_piFinset, ← pow_mul, Nat.mul_comm n r, pow_mul]
  have e : (2^r)^n = ∏ _ : Fin n, (2 : ℕ)^r := by simp
  rw [e, ← prod_mul_distrib]
  apply le_trans (b := ∏ _ : Fin n, (2 : ℕ)^n)
  · apply prod_le_prod'
    intro j _
    exact fibre_bound F sur (fun i => nextRow F z i j)
  · simp

def frames (r : ℕ) (H : Finset (Mask n)) :=
  (Fintype.piFinset fun _ : Fin r => H).filter fun f =>
    Function.Surjective (Matrix.of f).mulVec

def chain (r : ℕ) (H : Finset (Mask n)) (T : Matrix (Fin r) (Fin n) Bit → Finset (Mask n)) :=
  (frames r H).biUnion fun f => (T (Matrix.of f)).biUnion (matchesRows (Matrix.of f))

theorem chain_count (r : ℕ) (H : Finset (Mask n))
    (T : Matrix (Fin r) (Fin n) Bit → Finset (Mask n)) (U : ℕ)
    (cap : ∀ F, (T F).card ≤ U) :
    (chain r H T).card * (2^n)^r ≤ H.card^r * U * (2^n)^n := by
  have bd : (frames r H).card ≤ H.card^r := by
    apply (card_filter_le _ _).trans
    simp [Fintype.card_piFinset]
  unfold chain
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply le_trans (b := ∑ _f ∈ frames r H, U * (2^n)^n)
  · apply sum_le_sum; intro f hf
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply le_trans (b := ∑ _z ∈ T (Matrix.of f), (2^n)^n)
    · exact sum_le_sum fun z _ => match_count _ z (mem_filter.mp hf).2
    rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (cap _)
  rw [sum_const, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bd)

lemma trajectory (A : Mat n) (x : Mask n) (r : ℕ) (H : Finset (Mask n))
    (T : Matrix (Fin r) (Fin n) Bit → Finset (Mask n))
    (ok : ∀ i < r, (A^i) *ᵥ x ∈ H) (sur : Function.Surjective (orbit A x r).mulVec)
    (fin : (A^r) *ᵥ x ∈ T (orbit A x r)) : A ∈ chain r H T := by
  refine mem_biUnion.mpr ⟨orbit A x r, mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr (fun i => ok i.val i.isLt), sur⟩,
    mem_biUnion.mpr ⟨_, fin, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
  intro i
  change A *ᵥ ((A^i.val) *ᵥ x) = nextRow (orbit A x r) ((A^r) *ᵥ x) i
  rw [mulVec_mulVec, ← pow_succ', nextRow]
  split
  · rfl
  · rw [show i.val + 1 = r by omega]

end
end ParityPasses.Krylov
