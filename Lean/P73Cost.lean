import P73Binary
import Mathlib.Data.Nat.Log

/-! Bit widths and finite bounds for a layered table. Charges refer to the mathematical
    recurrence, with one fixed-width pass per addition, not to a particular Python VM. -/

set_option autoImplicit false
noncomputable section
namespace P73
open Finset

variable {n t s f : ℕ}

/-- Zero occupies a single digit. -/
def width (a : ℕ) : ℕ := a.log2 + 1

theorem width_le {a d : ℕ} (ha : a ≤ 2^d) : width a ≤ d+1 := by
  unfold width
  by_cases h : a = 0
  · simp [h]
  · have hl := (Nat.log2_lt h (k := d+1)).mpr
      (lt_of_le_of_lt ha (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d)))
    omega

theorem dp_width (ht : 2 ≤ t) (k : ℕ) (u : State t) (h : ℕ) (v : State t) (r : ℕ) :
    width (dp ht k u h v r) ≤ h+1 :=
  width_le (dp_bound ht k u h v r)

theorem diagonal_width (ht : 2 ≤ t) (n k r : ℕ) (U : Finset (State t)) :
    width (∑ u ∈ U, dp ht k u n u r) ≤ n+t+1 := by
  apply width_le
  have h := sum_le_card_nsmul U (fun u ↦ dp ht k u n u r)
    (2^n) (fun u _ ↦ dp_bound ht k u n u r)
  rw [smul_eq_mul] at h
  rw [pow_add, Nat.mul_comm (2^n)]
  exact h.trans (Nat.mul_le_mul_right _ ((card_le_univ U).trans (state_count t).le))

/-- All additions in the recurrent part if we visit the incoming list once per entry.
    For output layer h+1 there are h+2 possible coefficient indices. -/
def additions (ht : 2 ≤ t) (n k : ℕ) : ℕ :=
  ∑ _u : State t, ∑ h ∈ range n, ∑ v : State t, (inputs ht k v).card * (h+2)

theorem additions_le (ht : 2 ≤ t) (n k : ℕ) :
    additions ht n k ≤ 2^t * (n * (2^t * (2 * (n+1)))) := by
  have haux (h : ℕ) (hh : h ∈ range n) :
      (∑ v : State t, (inputs ht k v).card * (h+2)) ≤ 2^t * (2 * (n+1)) := by
    have hle : h+2 ≤ n+1 := by have := mem_range.mp hh; omega
    apply le_trans (sum_le_card_nsmul _ _ (2 * (n+1))
      (fun v _ ↦ Nat.mul_le_mul (input_count ht k v) hle))
    rw [smul_eq_mul, card_univ, state_count]
  have hsum := sum_le_card_nsmul (range n)
    (fun h ↦ ∑ v : State t, (inputs ht k v).card * (h+2)) _ haux
  rw [card_range, smul_eq_mul] at hsum
  rw [additions, sum_const, card_univ, state_count, smul_eq_mul]
  exact Nat.mul_le_mul_left _ hsum

/-- The coefficient payload plus an option tag, minimum slot and count slot. -/
def outputWidth (ht : 2 ≤ t) (n f : ℕ) : ℕ :=
  (∑ r ∈ range (n+1), width (coefficient ht n f r)) +
    1 + width ((minimum? t n f).getD 0) + width (numBest ht n f)

theorem output_le [NeZero n] (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f : ℕ) :
    outputWidth ht n f ≤ (n+1)*(n+1) + 1 + (n+1) + (n+1) := by
  have hc : ∀ r, width (coefficient ht n f r) ≤ n+1 :=
    fun r ↦ width_le (coefficient_bound ht hs hn f r)
  have hsum := sum_le_card_nsmul (range (n+1)) (fun r ↦ width (coefficient ht n f r))
    (n+1) (fun r _ ↦ hc r)
  rw [card_range, smul_eq_mul] at hsum
  have hm : width ((minimum? t n f).getD 0) ≤ n+1 := by
    apply width_le
    unfold minimum?
    split
    · next hf =>
      exact le_trans ((ceilQ_le (Nat.succ_pos _) _ _).mpr
        (Nat.mul_le_mul_left n (Nat.succ_le_succ hf))) (Nat.lt_two_pow_self.le)
    · exact Nat.zero_le _
  have hb : width (numBest ht n f) ≤ n+1 := by
    rw [numBest_eq ht hs hn]
    exact width_le ((card_le_univ _).trans (by rw [Fintype.card_finset, ZMod.card]))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hsum 1) hm) hb

/-- A bit-column count for the input scan, recurrence, trace sums and output payload. -/
def bitColumns (ht : 2 ≤ t) (n : ℕ) (bits : List Bool) : ℕ :=
  let k := (scan t (clip t 0) bits).1.getD 0 + 1
  (scan t (clip t 0) bits).2 * (t+2) +
    (additions ht n k + 2^t * (n+1)) * (n+t+1) + outputWidth ht n (readBits 0 bits)

/-- Explicit upper bound, cubic in n and linear in the input length for fixed t. -/
theorem bitColumns_le [NeZero n] (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1)
    (bits : List Bool) :
    bitColumns ht n bits ≤
      bits.length * (t+2) +
      (2^t * (n * (2^t * (2 * (n+1)))) + 2^t * (n+1)) * (n+t+1) +
      ((n+1)*(n+1) + 1 + (n+1) + (n+1)) := by
  unfold bitColumns
  rw [scan_spec]
  apply Nat.add_le_add _ (output_le ht hs hn _)
  exact Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ (Nat.add_le_add (additions_le ht _ _) le_rfl))

end P73
