import P73Cost
import Mathlib.Data.Nat.Periodic

/-! Equality in the total window bound forces periodicity. -/

set_option autoImplicit false
noncomputable section
namespace P73
open Finset Function

variable {n t s g k f : ℕ}

theorem periodic_gcd {a b : ℕ} {x : ℕ → Bool}
    (ha : Periodic x a) (hb : Periodic x b) : Periodic x (a.gcd b) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    intro i
    have h : Periodic x (b / a * a) := by simpa using ha.nat_mul (b/a)
    have e := h (i + b%a)
    rw [Nat.add_assoc, Nat.mul_comm (b/a) a, Nat.mod_add_div] at e
    exact e.symm.trans (hb i)

/-- The difference of two consecutive windows leaves only the entering and leaving bits. -/
theorem slide (x : Word n) (j : ZMod n) (t : ℕ) :
    win t x j + (x (j + ((t+1 : ℕ) : ZMod n))).toNat =
      win t x (j + 1) + (x j).toNat := by
  unfold win
  rw [← sum_range_succ, sum_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  apply congrArg (· + (x j).toNat)
  apply sum_congr rfl
  intro i _
  rw [add_comm (i : ZMod n) 1, ← add_assoc]

def Flat (t k : ℕ) (x : Word n) : Prop := ∀ j, win t x j = k

theorem flat_period {x : Word n} (hx : Flat t k x) :
    Periodic (fun i : ℕ ↦ x i) (n.gcd (t+1)) := by
  apply periodic_gcd
  · intro i
    simp
  · intro i
    have h := slide x (i : ZMod n) t
    rw [hx, hx, Nat.add_left_cancel_iff] at h
    dsimp only
    rw [Nat.cast_add]
    have inj : Function.Injective Bool.toNat := by
      intro a b e
      cases a <;> cases b <;> simp_all only [Bool.toNat_false, Bool.toNat_true,
        Nat.zero_ne_one, Nat.one_ne_zero]
    exact inj h

def shrink (g : ℕ) (x : Word n) : Word g := fun i ↦ x i.val

def expand (n : ℕ) (y : Word g) : Word n := fun i ↦ y i.val

theorem shrink_expand [NeZero g] (hgn : g ≤ n) (y : Word g) :
    shrink g (expand n y) = y := by
  funext i
  unfold shrink expand
  rw [ZMod.val_natCast_of_lt (i.val_lt.trans_le hgn), ZMod.natCast_zmod_val]

theorem expand_shrink [NeZero n] {x : Word n} (hx : Flat t k x) :
    expand n (shrink (n.gcd (t+1)) x) = x := by
  funext i
  unfold expand shrink
  rw [ZMod.val_natCast]
  exact ((flat_period hx).map_mod_nat i.val).trans (by rw [ZMod.natCast_zmod_val])

theorem expand_nat (hgn : g ∣ n) (y : Word g) (i : ℕ) :
    expand n y i = y i := by
  unfold expand
  rw [ZMod.val_natCast, ← ZMod.natCast_mod (i % n) g,
    Nat.mod_mod_of_dvd _ hgn, ZMod.natCast_mod]

theorem sum_repeated [NeZero g] (y : Word g) (a q : ℕ) :
    (∑ i ∈ range (q*g), (y ((a : ZMod g) + i)).toNat) = q * weight y := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    apply congrArg (q * weight y + ·)
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rw [← weight_range (fun i : ZMod g ↦ y ((a : ZMod g) + i))]
    exact Equiv.sum_comp (Equiv.addLeft (a : ZMod g)) (fun j ↦ (y j).toNat)

theorem win_expand [NeZero n] [NeZero g] (hgn : g ∣ n) (hgl : g ∣ t+1)
    (y : Word g) (j : ZMod n) :
    win t (expand n y) j = ((t+1)/g) * weight y := by
  have h := sum_repeated y j.val ((t+1)/g)
  rw [Nat.div_mul_cancel hgl] at h
  rw [win, ← h]
  apply sum_congr rfl
  intro i _
  have he : j + i = (↑(j.val + i) : ZMod n) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [he, expand_nat hgn, Nat.cast_add]

end P73
