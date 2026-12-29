import ParityPasses.Upper.Rank

/-!
# A block Hankel system with extra equations

K is required to be onto and O one-to-one. The square sample matrix A may be singular.
-/

namespace ParityPasses.Krylov

open Finset Matrix
open scoped Classical
noncomputable section

variable {n r d k : ℕ}

abbrev Coord (d k : ℕ) := Fin d × Fin k
abbrev Coeff (d k : ℕ) := Coord d k → Bit

def O (U : Obs n k) (A : Mat n) (d : ℕ) : Matrix (Coord d k) (Fin n) Bit :=
  Matrix.of fun i => (U * A^i.1.val) i.2

def K (U : Obs n k) (A : Mat n) (d : ℕ) := (O U Aᵀ d)ᵀ

def kernel (U : Obs n k) := univ.filter fun x => U *ᵥ x = 0

lemma O_injective (U : Obs n k) (A : Mat n) (d : ℕ) (h : A ∉ bad d (kernel U)) :
    Function.Injective (O U A d).mulVec := by
  intro x y e
  by_contra ne
  apply h
  refine mem_filter.mpr ⟨mem_univ _, x - y, sub_ne_zero.mpr ne, ?_⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [mulVec_mulVec]
  funext j
  have eq : O U A d *ᵥ (x - y) = 0 := by rw [mulVec_sub, e, sub_self]
  exact congrFun eq (⟨i, hi⟩, j)

lemma K_surjective (U : Obs n k) (A : Mat n) (d : ℕ) (h : Aᵀ ∉ bad d (kernel U)) :
    Function.Surjective (K U A d).mulVec := by
  let B := O U Aᵀ d
  have inj : Function.Injective (toLin' B) := O_injective U Aᵀ d h
  have bot : LinearMap.ker (toLin' B) = ⊥ := LinearMap.ker_eq_bot.mpr inj
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (K := Bit) (V := Mask n) (V' := Coeff d k) (toLin' B) bot
  let C := toLin'.symm g
  have e : C * B = 1 := by
    apply toLin'.injective
    rw [toLin'_mul, toLin'_one, show toLin' C = g from toLin'.apply_symm_apply g, hg]
  apply mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨Cᵀ, ?_⟩
  change Bᵀ * Cᵀ = _
  rw [← transpose_mul, e, transpose_one]

lemma col (U : Obs n k) (A : Mat n) (d : ℕ) (j : Coord d k) (i : Fin n) :
    K U A d i j = (A^j.1.val * Uᵀ) i j.2 := by
  change (U * Aᵀ^j.1.val) j.2 i = _
  rw [← transpose_pow, ← transpose_transpose U, ← transpose_mul,
      transpose_apply, transpose_transpose]

lemma block (U : Obs n k) (A : Mat n) (d : ℕ) (i j : Coord d k) :
    (O U A d * A * K U A d) i j = (U * A^(i.1.val + j.1.val + 1) * Uᵀ) i.2 j.2 := by
  rw [Matrix.mul_assoc]
  have e : U * A^(i.1.val + j.1.val + 1) * Uᵀ =
      U * A^i.1.val * (A * (A^j.1.val * Uᵀ)) := by
    rw [show i.1.val + j.1.val + 1 = i.1.val + (j.1.val + 1) by omega, pow_add, pow_succ']
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.mul_apply, col]
  rfl

variable {e : ℕ}

lemma tail (U : Obs n k) (A : Mat n) (C : Obs n e) (d : ℕ) (i : Fin e) (j : Coord d k) :
    (C * K U A d) i j = (C * A^j.1.val * Uᵀ) i j.2 := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, col]

def fits (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n) (z : Coeff d k) :=
  (O U A d * A * K U A d) *ᵥ z = O U A d *ᵥ (A *ᵥ x) ∧
  (C * K U A d) *ᵥ z = C *ᵥ x

/-- The full system need not have a unique solution. -/
def consistent (A : Mat n) (C : Obs n e) (x y : Mask n) :=
  A *ᵥ y = A *ᵥ x ∧ C *ᵥ y = C *ᵥ x

abbrev Entry (k e : ℕ) := Mat k × Obs k e × Mask k × Mask e
abbrev Table (d k e : ℕ) := Fin (2 * d) → Entry k e
abbrev Block (n k : ℕ) := Matrix (Fin n) (Fin k) Bit
abbrev State (n d k e : ℕ) := Table d k e × Block n k × Mask n
abbrev Answer (n k e : ℕ) := Block n k × Obs k e × Mask n × Mask e

def line (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n) (i : ℕ) : Entry k e :=
  (U * A^(i + 1) * Uᵀ, C * A^i * Uᵀ, U *ᵥ (A^(i + 1) *ᵥ x), C *ᵥ x)

def data (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n) (d : ℕ) : Table d k e :=
  fun i => line U A C x i.val

def hank (t : Table d k e) : Matrix (Coord d k) (Coord d k) Bit :=
  Matrix.of fun i j => (t ⟨i.1.val + j.1.val, by omega⟩).1 i.2 j.2

def addRows (t : Table d k e) : Matrix (Fin e) (Coord d k) Bit :=
  Matrix.of fun i j => (t ⟨j.1.val, by omega⟩).2.1 i j.2

def rhs (t : Table d k e) : Coeff d k :=
  fun i => (t ⟨i.1.val, by omega⟩).2.2.1 i.2

def system (t : Table d k e) (z : Coeff d k) :=
  hank t *ᵥ z = rhs t ∧ addRows t *ᵥ z =
    if h : 0 < 2 * d then (t ⟨0, h⟩).2.2.2 else 0

/-- A fixed choice from the solutions of the compressed system using only the table. -/
def decode (t : Table d k e) :=
  if h : ∃ z, system t z then Classical.choose h else 0

theorem solves (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n) (d : ℕ)
    (hd : 0 < d) (z : Coeff d k) : system (data U A C x d) z ↔ fits U A C x z := by
  have h1 : hank (data U A C x d) = O U A d * A * K U A d := by
    ext i j; exact (block U A d i j).symm
  have h2 : addRows (data U A C x d) = C * K U A d := by
    ext i j; exact (tail U A C d i j).symm
  have h3 : rhs (data U A C x d) = O U A d *ᵥ (A *ᵥ x) := by
    funext i
    change (U *ᵥ (A^(i.1.val + 1) *ᵥ x)) i.2 =
      ((U * A^i.1.val) *ᵥ (A *ᵥ x)) i.2
    rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [system, h1, h2, h3, dif_pos (show 0 < 2 * d by omega)]
  rfl

lemma expand (U : Obs n k) (A : Mat n) (d : ℕ) (z : Coeff d k) :
    K U A d *ᵥ z =
      ∑ j : Fin d, (A^j.val * Uᵀ) *ᵥ (fun i => z (j, i)) := by
  funext i
  change (∑ j : Fin d × Fin k, K U A d i j * z j) = _
  rw [Fintype.sum_prod_type, Finset.sum_apply]
  simp only [col]
  rfl

theorem decoded (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n) (d : ℕ) (hd : 0 < d)
    (h : A ∉ bad d (kernel U)) (t : Aᵀ ∉ bad d (kernel U)) :
    consistent A C x (K U A d *ᵥ decode (data U A C x d)) := by
  obtain ⟨z, hz⟩ := K_surjective U A d t x
  have he : ∃ v, system (data U A C x d) v := by
    refine ⟨z, (solves _ _ _ _ _ hd z).mpr ?_⟩
    simp only [fits, ← mulVec_mulVec, hz, and_self]
  rw [decode, dif_pos he]
  have hw := (solves _ _ _ _ _ hd _).mp (Classical.choose_spec he)
  simp only [fits, ← mulVec_mulVec] at hw
  exact ⟨O_injective U A d h hw.1, hw.2⟩

end
end ParityPasses.Krylov
