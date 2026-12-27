import P73Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Double-counting, exact support and an explicit balanced word of every feasible size. -/

set_option autoImplicit false
namespace P73
open Finset

variable {n t s f k r : ℕ}

/-- At most t+1 landmarks in any window. -/
theorem win_le (t : ℕ) (x : Word n) (j : ZMod n) : win t x j ≤ t + 1 := by
  unfold win
  simpa using (sum_le_card_nsmul (range (t+1))
    (fun i : ℕ ↦ (x (j + i)).toNat) 1 (fun _ _ ↦ Bool.toNat_le _))

/-- The carries of consecutive multiples of r modulo n. -/
def balanced (n r : ℕ) : Word n := fun j ↦ decide (n ≤ (j * (r : ZMod n)).val + r)

variable [NeZero n]

theorem total_windows (x : Word n) (t : ℕ) :
    ∑ j, win t x j = weight x * (t + 1) := by
  unfold win
  rw [sum_comm]
  have hr : ∀ i : ℕ, ∑ j : ZMod n, (x (j + i)).toNat = weight x := by
    intro i
    exact Equiv.sum_comp (Equiv.addRight (i : ZMod n)) (fun j ↦ (x j).toNat)
  simp_rw [hr]
  simp [Nat.mul_comm]

theorem lower_bound {x : Word n} (hx : Valid t k x) :
    n * k ≤ weight x * (t + 1) := by
  have h := sum_le_sum (s := univ) (fun j _ ↦ hx j)
  rw [total_windows, sum_const, card_univ, ZMod.card, smul_eq_mul] at h
  exact h

/-- The modular carry equals the difference of two successive floors, including r=n. -/
theorem carry (hr : r ≤ n) (i : ℕ) :
    i*r/n + (balanced n r (i : ZMod n)).toNat = (i+1)*r/n := by
  have hn : 0 < n := NeZero.pos n
  unfold balanced
  rw [← Nat.cast_mul, ZMod.val_natCast, Nat.succ_mul]
  rcases hr.eq_or_lt with he | hl
  · subst r
    rw [Nat.add_div_right _ hn]
    simp
  · rw [Nat.add_div hn, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, Nat.add_zero]
    by_cases h : n ≤ i * r % n + r <;> simp [h]

theorem telescope (hr : r ≤ n) (j l : ℕ) :
    j*r/n + ∑ i ∈ range l, (balanced n r ((j : ZMod n) + i)).toNat =
      (j+l)*r/n := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ← Nat.add_assoc, ih, ← Nat.cast_add, ← Nat.add_assoc]
    exact carry hr (j+l)

def enum (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun j := ⟨j.val, j.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv j := ZMod.natCast_zmod_val j

theorem weight_range (x : Word n) :
    weight x = ∑ i ∈ range n, (x (i : ZMod n)).toNat := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (x (i : ZMod n)).toNat) n]
  exact (Equiv.sum_comp (enum n) (fun j ↦ (x j).toNat)).symm

theorem weight_balanced (hr : r ≤ n) : weight (balanced n r) = r := by
  rw [weight_range]
  have h := telescope hr 0 n
  simpa [Nat.mul_div_cancel_left _ (NeZero.pos n)] using h

/-- A single balanced word works for every cyclic start, also when the window wraps. -/
theorem valid_balanced (hr : r ≤ n) (hk : n * k ≤ r * (t+1)) :
    Valid t k (balanced n r) := by
  intro j
  have ht := telescope hr j.val (t+1)
  rw [ZMod.natCast_zmod_val, Nat.add_mul] at ht
  have h := @Nat.div_add_div_le_add_div (j.val * r) ((t+1)*r) n
  have hw : k ≤ (t+1)*r/n :=
    (Nat.le_div_iff_mul_le (NeZero.pos n)).mpr (by simpa [Nat.mul_comm] using hk)
  unfold win
  omega

/-- Each feasible size occurs, and no size outside that interval occurs. -/
theorem size_iff (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1) (f r : ℕ) :
    (∃ S : Finset (ZMod n), Good s f S ∧ S.card = r) ↔
      r ≤ n ∧ ceilQ (n * (f+1)) (t+1) ≤ r := by
  rw [ceilQ_le (Nat.succ_pos _)]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have h := lower_bound ((good_iff_windows ht hs hn S).mp hS)
    rw [weight_relabel] at h
    exact ⟨by simpa only [ZMod.card] using card_le_univ S, h⟩
  · rintro ⟨hr, h⟩
    let S := (relabel (perm hn)).symm (balanced n r)
    have hS : relabel (perm hn) S = balanced n r := Equiv.apply_symm_apply _ _
    refine ⟨S, (good_iff_windows ht hs hn S).mpr ?_, ?_⟩
    · rw [hS]
      exact valid_balanced hr h
    · rw [← weight_relabel (perm hn) S, hS, weight_balanced hr]

theorem empty_of_excess (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1)
    (hf : t < f) (S : Finset (ZMod n)) : ¬Good s f S := by
  intro h
  have hw := (good_iff_windows ht hs hn S).mp h 0
  have hl := win_le t (relabel (perm hn) S) 0
  omega

/-- The claimed minimum is attained in the original labelled graph. -/
theorem least_size (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1) (hf : f ≤ t) :
    IsLeast {r : ℕ | ∃ S : Finset (ZMod n), Good s f S ∧ S.card = r}
      (ceilQ (n * (f+1)) (t+1)) := by
  constructor
  · exact (size_iff ht hs hn f _).mpr
      ⟨(ceilQ_le (Nat.succ_pos _) _ _).mpr (Nat.mul_le_mul_left _ (by omega)), le_rfl⟩
  · exact fun r h ↦ ((size_iff ht hs hn f r).mp h).2

end P73
