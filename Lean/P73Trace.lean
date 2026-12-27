import P73Min
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Coeff

/-! A time-indexed trace identity with no quotient by rotations. -/

set_option autoImplicit false
namespace P73
open Finset

variable {Q R : Type*} [Fintype Q] [DecidableEq Q] [CommSemiring R]

private def via {h : ℕ} (A : Matrix Q Q R) (a b : Q) (x : Fin h → Q) : R :=
  ∏ i : Fin (h + 1), A (Fin.cons (α := fun _ : Fin (h+1) ↦ Q) a x i)
    (Fin.snoc (α := fun _ : Fin (h+1) ↦ Q) x b i)

omit [Fintype Q] [DecidableEq Q] in
private theorem via_cons {h : ℕ} (A : Matrix Q Q R) (a b c : Q) (x : Fin h → Q) :
    via A a b (Fin.cons c x) = A a c * via A c b x := by
  unfold via
  rw [← Fin.cons_snoc_eq_snoc_cons c x b, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Matrix products enumerate all possible internal states in their original order. -/
private theorem path_power (A : Matrix Q Q R) (a b : Q) (h : ℕ) :
    (A ^ (h+1)) a b = ∑ x : Fin h → Q, via A a b x := by
  induction h generalizing a with
  | zero => simp [via, Fin.snoc_zero]
  | succ h ih =>
    rw [pow_succ', Matrix.mul_apply,
        ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (h+1) ↦ Q) (via A a b),
        Fintype.sum_prod_type]
    apply sum_congr rfl
    intro c _
    rw [ih, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    exact (via_cons A a b c x).symm

omit [Fintype Q] [DecidableEq Q] in
private theorem snoc_roll {h : ℕ} (a : Q) (x : Fin h → Q) (i : Fin (h + 1)) :
    Fin.snoc (α := fun _ : Fin (h+1) ↦ Q) x a i =
    Fin.cons (α := fun _ : Fin (h+1) ↦ Q) a x (i+1) := by
  cases i using Fin.lastCases with
  | last => simp
  | cast i =>
    have he : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one, if_neg (Fin.castSucc_ne_last i)]
      rfl
    rw [he, Fin.cons_succ, Fin.snoc_castSucc]

private theorem anchored_fin (A : Matrix Q Q R) (h : ℕ) :
    (A ^ (h+1)).trace =
      ∑ x : Fin (h+1) → Q, ∏ i, A (x i) (x (i+1)) := by
  unfold Matrix.trace
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (h+1) ↦ Q)
    (fun x ↦ ∏ i, A (x i) (x (i+1))), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, path_power]
  apply sum_congr rfl
  intro x _
  unfold via
  apply prod_congr rfl
  intro i _
  rw [snoc_roll]
  rfl

private theorem enum_succ {h : ℕ} (i : Fin (h+1)) :
    enum (h+1) (i+1) = enum (h+1) i + 1 := by
  change (((i + 1).val : ℕ) : ZMod (h+1)) = (i.val : ZMod (h+1)) + 1
  rw [Fin.val_add_one]
  split
  · next e =>
    subst i
    rw [Fin.val_last, Nat.cast_zero, ZMod.natCast_self']
  · rw [Nat.cast_add, Nat.cast_one]

/-- Time 0 is fixed in the cyclic state array. No division by the length. -/
theorem trace_anchored (A : Matrix Q Q R) (n : ℕ) [NeZero n] :
    (A ^ n).trace = ∑ x : ZMod n → Q, ∏ j, A (x j) (x (j+1)) := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ h =>
    rw [anchored_fin]
    symm
    apply Fintype.sum_equiv ((enum (h+1)).symm.arrowCongr (Equiv.refl Q))
    intro x
    symm
    apply Fintype.prod_equiv (enum (h+1))
    intro i
    simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply,
      Equiv.refl_apply, enum_succ]

end P73
