import ParityPasses.Upper.Passes

/-!
# Implementing each matrix product one row at a time and counting all states
-/

namespace ParityPasses.Krylov

open Finset Matrix
open scoped Classical
noncomputable section

variable {n r d k : ℕ}
variable {e : ℕ}
variable (U : Obs n k) (A : Mat n) (C : Obs n e) (x : Mask n)

abbrev Mem (n d k e : ℕ) := State n d k e × Answer n k e

def tape := (List.ofFn (fun i => A i) ++ List.ofFn (fun i => C i)).map (ParityPasses.label x)

@[simp] lemma length : (tape A C x).length = n + e := by simp [tape]

lemma top (i : Fin n) (t : ℕ) (ht : t < (tape A C x).length)
    (hi : i.val = t) : (tape A C x)[t] = ParityPasses.label x (A i) := by
  subst t
  unfold tape
  rw [List.getElem_map, List.getElem_append_left (by simp), List.getElem_ofFn]

lemma bottom (i : Fin e) (t : ℕ) (ht : t < (tape A C x).length)
    (hi : n + i.val = t) : (tape A C x)[t] = ParityPasses.label x (C i) := by
  subst t
  unfold tape
  rw [List.getElem_map, List.getElem_append_right (by simp), List.getElem_ofFn]
  congr 3
  simp

def update (p t : ℕ) (s : State n d k e) (q : Answer n k e) (y : Mask n × Bit) :
    Answer n k e :=
  (Matrix.of fun i => if i.val = t then y.1 ᵥ* s.2.1 else q.1 i,
   Matrix.of fun i => if n + i.val = t then y.1 ᵥ* s.2.1 else q.2.1 i,
   fun i => if i.val = t then (if p = 0 then y.2 else y.1 ⬝ᵥ s.2.2) else q.2.2.1 i,
   fun i => if n + i.val = t then y.2 else q.2.2.2 i)

def filled (t : ℕ) (q : Answer n k e) : Answer n k e :=
  (Matrix.of fun i => if i.val < t then q.1 i else 0,
   Matrix.of fun i => if n + i.val < t then q.2.1 i else 0,
   fun i => if i.val < t then q.2.2.1 i else 0,
   fun i => if n + i.val < t then q.2.2.2 i else 0)

lemma slot {α : Type} [Zero α] (i t : ℕ) (a b : α) (h : i = t → a = b) :
    (if i = t then a else if i < t then b else 0) = if i < t + 1 then b else 0 := by
  by_cases g : i = t
  · simp [g, h g]
  simp [g, show i < t + 1 ↔ i < t by omega]

theorem growing (p t : ℕ) (s : State n d k e) (ht : t < (tape A C x).length) :
    update p t s (filled t (ask A C x p s)) (tape A C x)[t] =
      filled (t + 1) (ask A C x p s) := by
  apply Prod.ext
  · funext i
    apply slot
    intro hi
    rw [top A C x i t ht hi]
    rfl
  apply Prod.ext
  · funext i
    apply slot
    intro hi
    rw [bottom A C x i t ht hi]
    rfl
  apply Prod.ext
  · funext i
    apply slot
    intro hi
    rw [top A C x i t ht hi]
    by_cases g : p = 0
    · simp only [ParityPasses.label, ask, g, ite_true, mulVec, dotProduct_comm x]
    · simp only [ParityPasses.label, ask, g, ite_false, mulVec]
  funext i
  apply slot
  intro hi
  rw [bottom A C x i t ht hi]
  exact dotProduct_comm x (C i)

/-- Fill the buffers one row at a time, then update the persistent state. -/
def online (d e : ℕ) : ParityPasses.Machine (Mask n × Bit) (Mem n d k e) :=
  fun p t z y =>
    let s := prepare U p z.1
    let q := update p t s z.2 y
    if t + 1 = n + e then (advance U p s q, 0) else (z.1, q)

lemma start (q : Answer n k e) : filled 0 q = 0 := by simp [filled]; exact ⟨rfl, rfl, rfl, rfl⟩

lemma finish (q : Answer n k e) : filled (n + e) q = q := by
  have a (i : Fin n) : i.val < n + e := by omega
  simp [filled, a]; rfl

lemma sweep (p : ℕ) (s : State n d k e) (h : 0 < n + e) (j : ℕ) (hj : j ≤ n + e) :
    ParityPasses.walk (online U d e p) 0 (s, 0) ((tape A C x).take j) =
      if j = n + e then
        (advance U p (prepare U p s) (ask A C x p (prepare U p s)), 0)
      else (s, filled j (ask A C x p (prepare U p s))) := by
  induction j with
  | zero => simp [h.ne, ParityPasses.walk, start]
  | succ j ih =>
    have ht : j < (tape A C x).length := by rw [length]; omega
    rw [List.take_succ_eq_append_getElem ht, ParityPasses.walk_append, ih (by omega),
        if_neg (show j ≠ n + e by omega), List.length_take, min_eq_left ht.le, Nat.zero_add]
    simp only [ParityPasses.walk, online, growing]
    by_cases he : j + 1 = n + e
    · simp [he, finish]
    simp [he]

def initial (d e : ℕ) : Mem n d k e := (beginState U d e, 0)

def output (z : Mem n d k e) : Mask n := z.1.2.2

theorem execution (d p : ℕ) (h : 0 < n + e) :
    ParityPasses.origin (online U d e) (initial U d e) (tape A C x) p = (run U A C x d p, 0) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [ParityPasses.origin, ih]
    have a := sweep U A C x p (run U A C x d p) h (n + e) le_rfl
    rw [List.take_of_length_le (by rw [length]), if_pos rfl] at a
    exact a

theorem result (d : ℕ) (hd : 0 < d) (pos : 0 < n + e)
    (h : A ∉ bad d (kernel U)) (t : Aᵀ ∉ bad d (kernel U)) :
    consistent A C x
      (output (ParityPasses.origin (online U d e) (initial U d e) (tape A C x) (2 * d + d))) := by
  rw [execution U A C x d _ pos]
  exact readout U A C x d hd h t

def bits (n d k e : ℕ) := 2 * d * (k * k + e * k + k + e) + n * k + n + n * k + e * k + n + e

/-- All bits, including the buffers used while scanning a row. -/
theorem width (n d k e : ℕ) : Fintype.card (Mem n d k e) = 2^bits n d k e := by
  simp only [Mem, State, Table, Entry, Answer, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, show Mat k = Obs k k by rfl, show Block n k = Obs k n by rfl,
      card_matrix, show ∀ i, Fintype.card (Mask i) = 2^i by intro i; simp [Mask, Bit, ZMod.card]]
  simp only [← pow_mul, ← pow_add, bits]
  congr 1
  ring

def selectRows (h : k ≤ n) : Obs n k := Matrix.of fun i => Pi.single (Fin.castLE h i) 1

theorem selects (h : k ≤ n) : Function.Surjective (selectRows h).mulVec := by
  intro z
  refine ⟨fun i => if g : i.val < k then z ⟨i.val, g⟩ else 0, ?_⟩
  funext i
  simp [mulVec, selectRows]

theorem kernel_density (hs : Function.Surjective U.mulVec) :
    (kernel U).card / (2 : ℝ)^n ≤ 1 / (2 : ℝ)^k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hn : (kernel U).card * 2^k ≤ 2^n :=
    fibre_bound U hs 0
  exact_mod_cast hn

end
end ParityPasses.Krylov
