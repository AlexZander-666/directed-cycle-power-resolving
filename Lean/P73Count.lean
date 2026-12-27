import P73Trace

/-! Equivalence of labelled subsets with closed state arrays and their polynomial weights. -/

set_option autoImplicit false
noncomputable section
namespace P73
open Finset Polynomial
open scoped Classical

variable {n t s f k : ℕ}

abbrev State (t : ℕ) := Fin t → Bool
abbrev States (n t : ℕ) := ZMod n → State t

def lastBit (ht : 2 ≤ t) (a : State t) : Bool := a ⟨t-1, by omega⟩

def Shift (a b : State t) : Prop :=
  ∀ i : ℕ, ∀ h : i+1 < t, b ⟨i, by omega⟩ = a ⟨i+1, h⟩

def Legal (ht : 2 ≤ t) (k : ℕ) (a b : State t) : Prop :=
  Shift a b ∧ k ≤ (∑ i, (a i).toNat) + (lastBit ht b).toNat

/-- Cyclic time indexing includes the transition back to the initial state. -/
def Closed (ht : 2 ≤ t) (k : ℕ) (a : States n t) : Prop :=
  ∀ j, Legal ht k (a j) (a (j + 1))

def blocks (t : ℕ) (x : Word n) : States n t := fun j i ↦ x (j + i.val)

def readHead (ht : 2 ≤ t) (a : States n t) : Word n := fun j ↦ a j ⟨0, by omega⟩

@[simp] theorem head_blocks (ht : 2 ≤ t) (x : Word n) :
    readHead ht (blocks t x) = x := by
  funext j
  simp [readHead, blocks]

theorem closed_recovery {ht : 2 ≤ t} {a : States n t} (ha : Closed ht k a) :
    blocks t (readHead ht a) = a := by
  have aux (i : ℕ) (hi : i < t) (j : ZMod n) :
      readHead ht a (j + i) = a j ⟨i, hi⟩ := by
    induction i generalizing j with
    | zero => simp [readHead]
    | succ i ih =>
      rw [show j + ((i.succ : ℕ) : ZMod n) = j + 1 + i by
        rw [Nat.cast_succ]; ring]
      exact (ih (by omega) (j+1)).trans ((ha j).1 i hi)
  funext j i
  exact aux i.val i.isLt j

theorem charged_bit (ht : 2 ≤ t) (x : Word n) (j : ZMod n) :
    lastBit ht (blocks t x (j+1)) = x (j + t) := by
  change x (j + 1 + ((t-1 : ℕ) : ZMod n)) = _
  rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  congr 1
  ring

theorem legal_block (ht : 2 ≤ t) (k : ℕ) (x : Word n) (j : ZMod n) :
    Legal ht k (blocks t x j) (blocks t x (j+1)) ↔ k ≤ win t x j := by
  have hshift : Shift (blocks t x j) (blocks t x (j+1)) := by
    intro i hi
    change x (j + 1 + i) = x (j + ((i+1 : ℕ) : ZMod n))
    rw [Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [Legal, and_iff_right hshift, charged_bit, win, sum_range_succ,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (x (j + i)).toNat) t]
  rfl

theorem closed_blocks (ht : 2 ≤ t) (k : ℕ) (x : Word n) :
    Closed ht k (blocks t x) ↔ Valid t k x :=
  forall_congr' (legal_block ht k x)

/-- The transfer matrix charges the appended bit exactly once. -/
def transfer (ht : 2 ≤ t) (k : ℕ) : Matrix (State t) (State t) ℕ[X] :=
  Matrix.of fun a b ↦ if Legal ht k a b then X ^ (lastBit ht b).toNat else 0

variable [NeZero n]

def family (n : ℕ) [NeZero n] (s f : ℕ) : Finset (Finset (ZMod n)) :=
  univ.filter (Good s f)

def poly (n : ℕ) [NeZero n] (s f : ℕ) : ℕ[X] :=
  ∑ S ∈ family n s f, X ^ S.card

def trajectories (n : ℕ) [NeZero n] (ht : 2 ≤ t) (k : ℕ) : Finset (States n t) :=
  univ.filter (Closed ht k)

theorem trace_valid (ht : 2 ≤ t) (k : ℕ) (n : ℕ) [NeZero n] :
    (transfer ht k ^ n).trace =
      ∑ a ∈ trajectories n ht k, ∏ j, transfer ht k (a j) (a (j+1)) := by
  rw [trace_anchored]
  symm
  apply sum_subset (subset_univ _)
  intro a _ ha
  have hc : ¬Closed ht k a := fun h ↦ ha (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨j, hj⟩ := not_forall.mp hc
  apply prod_eq_zero (mem_univ j)
  exact if_neg hj

theorem product_blocks (ht : 2 ≤ t) (x : Word n) (hx : Valid t k x) :
    (∏ j, transfer ht k (blocks t x j) (blocks t x (j+1))) = X ^ weight x := by
  calc
    _ = ∏ j : ZMod n, (X : ℕ[X]) ^ (x (j + t)).toNat := by
      apply prod_congr rfl
      intro j _
      rw [transfer, Matrix.of_apply, if_pos ((closed_blocks ht k x).mpr hx j), charged_bit]
    _ = _ := by
      rw [prod_pow_eq_pow_sum]
      exact congrArg (fun d : ℕ ↦ (X : ℕ[X]) ^ d)
        (Equiv.sum_comp (Equiv.addRight (t : ZMod n)) (fun j ↦ (x j).toNat))

/-- Full equality of natural-coefficient polynomials from the actual failure definition. -/
theorem poly_eq_trace (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1) (f : ℕ) :
    poly n s f = (transfer ht (f+1) ^ n).trace := by
  rw [poly, trace_valid]
  apply sum_bij (fun (S : Finset (ZMod n)) _ ↦ blocks t (relabel (perm hn) S))
  · intro S hS
    have h := (good_iff_windows ht hs hn S).mp (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_univ _, (closed_blocks ht (f+1) _).mpr h⟩
  · intro S _ T _ he
    apply (relabel (perm hn)).injective
    simpa only [head_blocks] using congrArg (readHead ht) he
  · intro a ha
    have hclosed := (mem_filter.mp ha).2
    have he := closed_recovery hclosed
    let S := (relabel (perm hn)).symm (readHead ht a)
    have e : relabel (perm hn) S = readHead ht a := Equiv.apply_symm_apply _ _
    refine ⟨S, mem_filter.mpr ⟨mem_univ _, (good_iff_windows ht hs hn S).mpr ?_⟩, ?_⟩
    · rw [e, ← closed_blocks ht, he]
      exact hclosed
    · rw [e, he]
  · intro S hS
    have hv := (good_iff_windows ht hs hn S).mp (mem_filter.mp hS).2
    rw [product_blocks ht _ hv, weight_relabel]

/-- Coefficient by labelled size, with no quotient or period factor. -/
theorem coeff_count (s f r : ℕ) :
    (poly n s f).coeff r = ((family n s f).filter fun S ↦ S.card = r).card := by
  rw [poly, finsetSum_coeff, card_filter]
  apply sum_congr rfl
  intro S _
  simp only [coeff_X_pow, eq_comm]

end P73
