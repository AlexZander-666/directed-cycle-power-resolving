import P73Answers

/-! Binary input: stop growing the numeric accumulator as soon as it exceeds t.
    The second component of scan counts exactly the number of bits inspected. -/

set_option autoImplicit false
namespace P73

variable {t s n : ℕ}

def readBits : ℕ → List Bool → ℕ
  | a, [] => a
  | a, b :: bs => readBits (2*a + b.toNat) bs

def clip (t a : ℕ) : Option ℕ := if a ≤ t then some a else none

def step (t : ℕ) (a : Option ℕ) (b : Bool) : Option ℕ :=
  match a with
  | none => none
  | some x => clip t (2*x + b.toNat)

def scan (t : ℕ) : Option ℕ → List Bool → Option ℕ × ℕ
  | a, [] => (a, 0)
  | a, b :: bs =>
    let out := scan t (step t a b) bs
    (out.1, out.2+1)

theorem step_clip (t a : ℕ) (b : Bool) :
    step t (clip t a) b = clip t (2*a + b.toNat) := by
  by_cases h : a ≤ t
  · simp [clip, h, step]
  · have hl : ¬ 2*a + b.toNat ≤ t := by omega
    simp [clip, h, step, hl]

theorem scan_spec (t a : ℕ) (bits : List Bool) :
    scan t (clip t a) bits = (clip t (readBits a bits), bits.length) := by
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih =>
    rw [scan, step_clip, ih]
    rfl

theorem scan_bounded {bits : List Bool} {x : ℕ}
    (hx : (scan t (clip t 0) bits).1 = some x) : x ≤ t := by
  rw [scan_spec] at hx
  simp only [clip] at hx
  split at hx
  · next h => exact Option.some.inj hx ▸ h
  · contradiction

/-- Return all n+1 coefficients in increasing order, optional least size and minimizer count. -/
noncomputable def answer (ht : 2 ≤ t) (n : ℕ) (bits : List Bool) :
    List ℕ × Option ℕ × ℕ :=
  match (scan t (clip t 0) bits).1 with
  | none => ((List.range (n+1)).map (fun _ ↦ 0), none, 0)
  | some f => ((List.range (n+1)).map (coefficient ht n f), minimum? t n f,
      numBest ht n f)

theorem answer_eq (ht : 2 ≤ t) (n : ℕ) (bits : List Bool) :
    answer ht n bits =
      ((List.range (n+1)).map (coefficient ht n (readBits 0 bits)),
        minimum? t n (readBits 0 bits), numBest ht n (readBits 0 bits)) := by
  rw [answer, scan_spec]
  by_cases h : readBits 0 bits ≤ t
  · simp [clip, h]
  · have he : coefficient ht n (readBits 0 bits) = fun _ ↦ 0 := by
      funext r
      simp [coefficient, h]
    simp [clip, h, he, minimum?, numBest]

/-- One unconditional statement for all three outputs, directly on the original graph. -/
theorem answer_correct [NeZero n] (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1)
    (bits : List Bool) :
    let f := readBits 0 bits
    let out := answer ht n bits
    out.1 = (List.range (n+1)).map (poly n s f).coeff ∧
    (out.2.1 = none ↔ family n s f = ∅) ∧
    (∀ m, out.2.1 = some m ↔
      IsLeast {r : ℕ | ∃ S : Finset (ZMod n), Good s f S ∧ S.card = r} m) ∧
    out.2.2 = (best n s f).card := by
  dsimp only
  rw [answer_eq]
  exact ⟨congrArg (fun g ↦ (List.range (n+1)).map g)
      (funext (coefficient_eq ht hs hn (readBits 0 bits))),
    no_minimum_iff ht hs hn _, minimum_iff ht hs hn _, numBest_eq ht hs hn _⟩

end P73
