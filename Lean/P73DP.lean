import P73Count

/-! The integer recurrence with bounds on intermediate entries and the returned coefficients. -/

set_option autoImplicit false
noncomputable section
namespace P73
open Finset Polynomial
open scoped Classical

variable {n t s f k : ℕ}

def inputs (ht : 2 ≤ t) (k : ℕ) (v : State t) : Finset (State t) :=
  univ.filter fun a ↦ Legal ht k a v

def outputs (ht : 2 ≤ t) (k : ℕ) (u : State t) : Finset (State t) :=
  univ.filter (Legal ht k u)

theorem input_count (ht : 2 ≤ t) (k : ℕ) (v : State t) : (inputs ht k v).card ≤ 2 := by
  suffices (inputs ht k v).card ≤ (univ : Finset Bool).card by simpa using this
  apply card_le_card_of_injOn (fun (a : State t) ↦ a ⟨0, by omega⟩)
    (fun _ _ ↦ mem_univ _)
  intro a ha b hb he
  have h1 := (mem_filter.mp ha).2.1
  have h2 := (mem_filter.mp hb).2.1
  funext i
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => exact he
  | succ i => exact (h1 i hi).symm.trans (h2 i hi)

theorem output_count (ht : 2 ≤ t) (k : ℕ) (u : State t) : (outputs ht k u).card ≤ 2 := by
  suffices (outputs ht k u).card ≤ (univ : Finset Bool).card by simpa using this
  apply card_le_card_of_injOn (lastBit ht) (fun _ _ ↦ mem_univ _)
  intro a ha b hb he
  have h1 := (mem_filter.mp ha).2.1
  have h2 := (mem_filter.mp hb).2.1
  funext i
  obtain ⟨i, hi⟩ := i
  by_cases h : i+1 < t
  · exact (h1 i h).trans (h2 i h).symm
  · have e : i = t-1 := by omega
    subst i
    exact he

@[simp] theorem state_count (t : ℕ) : Fintype.card (State t) = 2^t := by
  simp [State]

/-- B_h^u(v,r) counts ways to append r ones on h legal steps. -/
def dp (ht : 2 ≤ t) (k : ℕ) (u : State t) : ℕ → State t → ℕ → ℕ
  | 0, v, r => if u = v ∧ r = 0 then 1 else 0
  | h+1, v, r =>
    ∑ a ∈ inputs ht k v, if (lastBit ht v).toNat ≤ r then
      dp ht k u h a (r - (lastBit ht v).toNat) else 0

theorem dp_eq (ht : 2 ≤ t) (k : ℕ) (u : State t) (h : ℕ) (v : State t) (r : ℕ) :
    dp ht k u h v r = ((transfer ht k ^ h) u v).coeff r := by
  induction h generalizing v r with
  | zero =>
    rw [dp, pow_zero, Matrix.one_apply]
    by_cases hu : u = v <;> simp [hu, coeff_one]
  | succ h ih =>
    rw [dp, pow_succ, Matrix.mul_apply, finsetSum_coeff, inputs, sum_filter]
    apply sum_congr rfl
    intro a _
    rw [transfer, Matrix.of_apply]
    by_cases he : Legal ht k a v
    · rw [if_pos he, if_pos he, coeff_mul_X_pow', ih]
      rfl
    · rw [if_neg he, if_neg he, mul_zero, coeff_zero]

theorem dp_support (ht : 2 ≤ t) (k : ℕ) (u : State t) (h : ℕ) (v : State t) (r : ℕ)
    (hr : h < r) : dp ht k u h v r = 0 := by
  induction h generalizing v r with
  | zero => simp [dp, Nat.ne_of_gt hr]
  | succ h ih =>
    rw [dp]
    apply sum_eq_zero
    intro a _
    split
    · have he := Bool.toNat_le (lastBit ht v)
      exact ih _ _ (by omega)
    · rfl

theorem dp_bound (ht : 2 ≤ t) (k : ℕ) (u : State t) (h : ℕ) (v : State t) (r : ℕ) :
    dp ht k u h v r ≤ 2^h := by
  induction h generalizing v r with
  | zero => rw [dp, pow_zero]; split <;> omega
  | succ h ih =>
    rw [dp, pow_succ']
    apply le_trans (sum_le_card_nsmul _ _ (2^h) ?_)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (input_count ht k v)
    · intro a _
      split
      · exact ih _ _
      · exact Nat.zero_le _

/-- Read the diagonals. Files of binary digits need only distinguish f>t from f≤t. -/
def coefficient (ht : 2 ≤ t) (n f r : ℕ) : ℕ :=
  if f ≤ t then ∑ u : State t, dp ht (f+1) u n u r else 0

variable [NeZero n]

theorem family_empty (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (hf : t < f) :
    family n s f = ∅ :=
  filter_eq_empty_iff.mpr fun S _ ↦ empty_of_excess ht hs hn hf S

theorem zero_poly (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (hf : t < f) :
    poly n s f = 0 := by
  rw [poly, family_empty ht hs hn hf, sum_empty]

/-- All coefficients of the original graph polynomial, including over-capacity inputs. -/
theorem coefficient_eq (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f r : ℕ) :
    coefficient ht n f r = (poly n s f).coeff r := by
  unfold coefficient
  split
  · rw [poly_eq_trace ht hs hn, Matrix.trace, finsetSum_coeff]
    apply sum_congr rfl
    intro u _
    rw [Matrix.diag_apply, dp_eq]
  · next hf => rw [zero_poly ht hs hn (by omega), coeff_zero]

theorem coefficient_count (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f r : ℕ) :
    coefficient ht n f r = ((family n s f).filter fun S ↦ S.card = r).card := by
  rw [coefficient_eq ht hs hn, coeff_count]

theorem coefficient_bound (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f r : ℕ) :
    coefficient ht n f r ≤ 2^n := by
  rw [coefficient_count ht hs hn]
  exact (card_le_univ _).trans (by rw [Fintype.card_finset, ZMod.card])

theorem coefficient_positive (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f r : ℕ) :
    0 < coefficient ht n f r ↔ r ≤ n ∧ ceilQ (n * (f+1)) (t+1) ≤ r := by
  rw [coefficient_count ht hs hn, card_pos, ← size_iff ht hs hn f r]
  simp [Finset.Nonempty, family]

end P73
