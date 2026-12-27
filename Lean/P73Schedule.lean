import P73Run

/-! Size of the materialized layers of the executable recurrence. All t-bit
    initial states may be tabulated together. The bounds allow processing
    them one by one as well. Units are coefficient slots and bit columns. -/
set_option autoImplicit false
namespace P73
open Finset
variable {t s n h : ℕ}

/-- Each state u indexes a store of vectors, each with h+1 cells. -/
def slots (A : Layer t h) : ℕ :=
  total t (fun u => leafCount (fetch A u) * (h+1))

theorem slots_eq (A : Layer t h) : slots A = 2^t * (2^t * (h+1)) := by
  simp only [slots, total_eq, leaves, sum_const, card_univ, state_count, smul_eq_mul]

/-- A row schedule writes the base layer and exactly n further layers.
    Its size instrumentation does not require retaining them all at once. -/
def writes (ht : 2 ≤ t) (n k : ℕ) : ℕ :=
  ∑ h ∈ range (n+1), slots (layers ht k h)

theorem writes_le (ht : 2 ≤ t) (n k : ℕ) :
    writes ht n k ≤ (n+1) * (2^t * (2^t * (n+1))) := by
  unfold writes
  apply le_trans (sum_le_card_nsmul _ _ (2^t * (2^t * (n+1))) ?_)
  · rw [card_range, smul_eq_mul]
  · intro h hh
    rw [slots_eq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mem_range.mp hh))

def liveColumns (t n : ℕ) : ℕ :=
  (2 * (2^t * (2^t * (n+1))) + (n+1)) * (n+t+1)

/-- Both live layers, plus one row of the trace placed in the same width. -/
theorem pair_fits (a : Layer t h) (b : Layer t (h+1)) (hn : h < n) :
    (slots a + slots b + (n+1)) * (n+t+1) ≤ liveColumns t n := by
  unfold liveColumns
  rw [slots_eq, slots_eq, Nat.two_mul]
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem liveColumns_le (t n : ℕ) :
    liveColumns t n ≤ (2 * (2^t * 2^t) + 1) * (t+1) * (n+1)^2 := by
  have he : n+t+1 ≤ (t+1)*(n+1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  unfold liveColumns
  apply le_trans (Nat.mul_le_mul_left _ he)
  exact le_of_eq (by ring)

/-- No table entries are needed at all after detecting an over-capacity input. -/
def written (ht : 2 ≤ t) (n : ℕ) (bits : List Bool) : ℕ :=
  match readCap t (clip t 0) bits with
  | none => 0
  | some f => writes ht n (f+1)

theorem written_over (ht : 2 ≤ t) (n : ℕ) (bits : List Bool)
    (hf : t < readBits 0 bits) : written ht n bits = 0 := by
  rw [written, readCap_eq, scan_spec]
  simp only [clip, if_neg (Nat.not_le.mpr hf)]

theorem written_le (ht : 2 ≤ t) (n : ℕ) (bits : List Bool) :
    written ht n bits ≤ (n+1) * (2^t * (2^t * (n+1))) := by
  unfold written
  split
  · exact Nat.zero_le _
  · exact writes_le _ _ _

/-- Binary lengths of the three outputs, including one tag and a minimum slot. -/
def returnedWidth (out : List ℕ × Option ℕ × ℕ) : ℕ :=
  (out.1.map width).sum + 1 + width (out.2.1.getD 0) + width out.2.2

theorem returned_eq (ht : 2 ≤ t) (s : ℕ) (bits : List Bool) :
    returnedWidth (run ht s bits) = outputWidth ht (t*s+1) (readBits 0 bits) := by
  rw [run_eq, answer_eq]
  dsimp only [returnedWidth, outputWidth]
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

/-- Payload charges: input, two source slots and one result per table write,
    a reduction over initial states per degree, and all three outputs. -/
def tableColumns (ht : 2 ≤ t) (s : ℕ) (bits : List Bool) : ℕ :=
  let n := t*s+1
  (scan t (clip t 0) bits).2 * (t+2) +
    (3 * written ht n bits + 2^t * (n+1)) * (n+t+1) +
    returnedWidth (run ht s bits)

theorem tableColumns_le (ht : 2 ≤ t) (hs : 0 < s) (bits : List Bool) :
    let n := t*s+1
    tableColumns ht s bits ≤
      bits.length * (t+2) +
      (3 * ((n+1) * (2^t * (2^t * (n+1)))) + 2^t * (n+1)) * (n+t+1) +
      ((n+1)*(n+1) + 1 + (n+1) + (n+1)) := by
  dsimp only [tableColumns]
  rw [scan_spec, returned_eq]
  apply Nat.add_le_add _ (output_le ht hs rfl _)
  exact Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (written_le ht _ _)) le_rfl))

end P73
