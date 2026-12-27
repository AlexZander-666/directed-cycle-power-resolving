import P73
set_option autoImplicit false
namespace P73

def Geometry : Prop :=
  ∀ {t s : ℕ}, 2 ≤ t → 0 < s →
  let n := t*s+1
  (∀ a w : ZMod n, dist s w a ≠ dist s w (a+1) ↔
     ∃ i : ℕ, i ≤ t ∧ (a-w).val = i*s) ∧
  (∀ u v : ZMod n, u ≠ v → ∀ w,
     dist s w (anchor u v) ≠ dist s w (anchor u v+1) → dist s w u ≠ dist s w v) ∧
  (∀ (f : ℕ) (S : Finset (ZMod n)),
     (∀ F : Finset (ZMod n), F ⊆ S → F.card ≤ f → ∀ u v : ZMod n, u ≠ v →
       ∃ w ∈ S \ F, dist s w u ≠ dist s w v) ↔
       ∀ j, f+1 ≤ win t (relabel (perm (show n = t*s+1 from rfl)) S) j)

theorem geometry : Geometry := by
  intro t s ht hs
  exact ⟨adjacent_iff ht hs rfl, uniform_edge ht hs rfl,
     fun _ S => good_iff_windows ht hs rfl S⟩

def Bounds : Prop :=
  ∀ {t s : ℕ} (ht : 2 ≤ t), 0 < s →
    poly (t*s+1) s t = Polynomial.X ^ (t*s+1) ∧
    ∀ f r, coefficient ht (t*1+1) f r = if f+1 ≤ r then (t*1+1).choose r else 0

theorem boundaries : Bounds := by
  intro t s ht hs
  exact ⟨saturated_poly ht hs rfl, single_coeff ht rfl⟩

def Enumeration : Prop :=
  ∀ {t s : ℕ} (ht : 2 ≤ t), 0 < s → ∀ f : ℕ,
    let n := t*s+1
    let m := ceilQ (n*(f+1)) (t+1)
    poly n s f = (transfer ht (f+1) ^ n).trace ∧
    (∀ r, 0 < (poly n s f).coeff r ↔ r ≤ n ∧ m ≤ r) ∧
    (t < f → family n s f = ∅ ∧ poly n s f = 0 ∧
      minimum? t n f = none ∧ (best n s f).card = 0) ∧
    (f ≤ t →
      IsLeast {r : ℕ | ∃ S : Finset (ZMod n), Good s f S ∧ S.card = r} m ∧
      (best n s f).card = (poly n s f).coeff m ∧
      (t+1 ∣ n*(f+1) →
        (best n s f).card = (n.gcd (t+1)).choose ((f+1) * (n.gcd (t+1)) / (t+1))))

example : Enumeration := @solution

def Solver : Prop :=
  ∀ {t s : ℕ} (ht : 2 ≤ t), 0 < s → ∀ bits : List Bool,
    let n := t*s+1
    let f := readBits 0 bits
    let out := run ht s bits
    out.1 = (List.range (n+1)).map (poly n s f).coeff ∧
    (out.2.1 = none ↔ family n s f = ∅) ∧
    (∀ m, out.2.1 = some m ↔
      IsLeast {r : ℕ | ∃ S : Finset (ZMod n), Good s f S ∧ S.card = r} m) ∧
    out.2.2 = (best n s f).card

example : Solver := @run_correct

def Columns : Prop :=
  ∀ {t s : ℕ} (ht : 2 ≤ t), 0 < s → ∀ bits : List Bool,
    let n := t*s+1
    tableColumns ht s bits ≤
      bits.length * (t+2) +
      (3 * ((n+1) * (2^t * (2^t * (n+1)))) + 2^t * (n+1)) * (n+t+1) +
      ((n+1)*(n+1) + 1 + (n+1) + (n+1))

example : Columns := @tableColumns_le
end P73
