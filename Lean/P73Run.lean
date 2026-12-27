import P73Table

/-! Executable output and its agreement with the original graph, without an
    externally supplied size, distance formula or order-n positivity hypothesis. -/
set_option autoImplicit false
namespace P73
variable {t s : ℕ}

/-- Tail recursion needs only the clipped value, with no length counter. -/
def readCap (t : ℕ) : Option ℕ → List Bool → Option ℕ
  | a, [] => a
  | a, b :: bs => readCap t (step t a b) bs

theorem readCap_eq (t : ℕ) (a : Option ℕ) (bits : List Bool) :
    readCap t a bits = (scan t a bits).1 := by
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih => rw [readCap, scan, ih]

def run (ht : 2 ≤ t) (s : ℕ) (bits : List Bool) : List ℕ × Option ℕ × ℕ :=
  let n := t*s+1
  match readCap t (clip t 0) bits with
  | none => ((List.range (n+1)).map (fun _ => 0), none, 0)
  | some f =>
    let coeffs := allCoeffs ht n f
    let m := ceilQ (n * (f+1)) (t+1)
    (coeffs, some m, coeffs[m]?.getD 0)

theorem run_eq (ht : 2 ≤ t) (s : ℕ) (bits : List Bool) :
    run ht s bits = answer ht (t*s+1) bits := by
  let n := t*s+1
  dsimp only [run, answer]
  rw [readCap_eq]
  cases h : (scan t (clip t 0) bits).1 with
  | none => rfl
  | some f =>
    have hf := scan_bounded h
    let m := ceilQ (n * (f+1)) (t+1)
    have hm : m ≤ n := (ceilQ_le (Nat.succ_pos _) _ _).mpr
      (Nat.mul_le_mul_left n (Nat.succ_le_succ hf))
    have hread : ((List.range (n+1)).map (coefficient ht n f))[m]? =
        some (coefficient ht n f m) := by
      rw [List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hm),
        List.getElem_map, List.getElem_range]
    dsimp only
    rw [allCoeffs_eq ht _ _ hf]
    simp only [numBest, minimum?, if_pos hf]
    change (_, some m, ((List.range (n+1)).map (coefficient ht n f))[m]?.getD 0) = _
    rw [hread]
    rfl

/-- Complete solver contract, from binary digits to the three requested outputs. -/
theorem run_correct (ht : 2 ≤ t) (hs : 0 < s) (bits : List Bool) :
    let n := t*s+1
    let f := readBits 0 bits
    let out := run ht s bits
    out.1 = (List.range (n+1)).map (poly n s f).coeff ∧
    (out.2.1 = none ↔ family n s f = ∅) ∧
    (∀ m, out.2.1 = some m ↔
      IsLeast {r : ℕ | ∃ S : Finset (ZMod n), Good s f S ∧ S.card = r} m) ∧
    out.2.2 = (best n s f).card := by
  dsimp only
  rw [run_eq]
  exact answer_correct ht hs rfl bits

end P73
