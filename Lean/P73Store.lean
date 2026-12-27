import P73Flat

/-! A concrete finite table. Keys are the actual t-bit states, with the first bit
    choosing the branch. No arbitrary choice of an ordering is needed. -/
set_option autoImplicit false
namespace P73
open Finset

variable {t : ℕ} {α : Type}

inductive Store (α : Type) : ℕ → Type
  | leaf (value : α) : Store α 0
  | node {t : ℕ} (yes no : Store α t) : Store α (t+1)

def prepend (b : Bool) (v : State t) : State (t+1) :=
  Fin.cons (α := fun _ => Bool) b v

def tab : (t : ℕ) → (State t → α) → Store α t
  | 0, f => .leaf (f (fun i => i.elim0))
  | t+1, f => .node (tab t fun v => f (prepend true v))
      (tab t fun v => f (prepend false v))

def fetch : {t : ℕ} → Store α t → State t → α
  | 0, .leaf a, _ => a
  | _+1, .node yes no, a =>
    if a 0 then fetch yes (Fin.tail a) else fetch no (Fin.tail a)

theorem fetch_tab (t : ℕ) (f : State t → α) (a : State t) :
    fetch (tab t f) a = f a := by
  induction t with
  | zero =>
    rw [tab, fetch]
    exact congrArg f (Subsingleton.elim _ _)
  | succ t ih =>
    rw [tab, fetch, ih, ih]
    have he : prepend (a 0) (Fin.tail a) = a := Fin.cons_self_tail a
    cases h : a 0 <;> rw [h] at he <;> simp only [he, Bool.false_eq_true, ↓reduceIte]

def leafCount : {t : ℕ} → Store α t → ℕ
  | 0, .leaf _ => 1
  | _+1, .node yes no => leafCount yes + leafCount no

theorem leaves (a : Store α t) : leafCount a = 2^t := by
  induction a with
  | leaf => rfl
  | node _ _ ih jh => rw [leafCount, ih, jh, pow_succ, Nat.mul_two]

def total : (t : ℕ) → (State t → ℕ) → ℕ
  | 0, f => f (fun i => i.elim0)
  | t+1, f => total t (fun v => f (prepend true v)) +
      total t (fun v => f (prepend false v))

theorem total_eq (t : ℕ) (f : State t → ℕ) : total t f = ∑ v, f v := by
  induction t with
  | zero =>
    rw [total, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ t ih =>
    rw [total, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rfl

def mass : (t : ℕ) → State t → ℕ
  | 0, _ => 0
  | t+1, a => (a 0).toNat + mass t (Fin.tail a)

theorem mass_eq (t : ℕ) (a : State t) : mass t a = ∑ i, (a i).toNat := by
  induction t with
  | zero => simp [mass]
  | succ t ih => rw [mass, ih, Fin.sum_univ_succ]; rfl

/-- The two possible predecessors of v differ in their first bit alone. -/
def before (v : State t) (b : Bool) : State t :=
  fun i => if i.val = 0 then b else v ⟨i.val-1, by omega⟩

theorem before_shift (v : State t) (b : Bool) : Shift (before v b) v := by
  intro i h
  simp [before]

theorem before_unique (ht : 2 ≤ t) (a v : State t) (ha : Shift a v) :
    before v (a ⟨0, by omega⟩) = a := by
  funext i
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => rfl
  | succ i => simpa [before] using ha i hi

def fromTwo (ht : 2 ≤ t) (k : ℕ) (v : State t) (g : State t → ℕ) : ℕ :=
  let take := fun b => if k ≤ mass t (before v b) + (v ⟨t-1, by omega⟩).toNat
    then g (before v b) else 0
  take true + take false

theorem fromTwo_eq (ht : 2 ≤ t) (k : ℕ) (v : State t) (g : State t → ℕ) :
    fromTwo ht k v g = ∑ a ∈ inputs ht k v, g a := by
  classical
  let take := fun b => if k ≤ mass t (before v b) + (v ⟨t-1, by omega⟩).toNat
    then g (before v b) else 0
  change take true + take false = _
  rw [← Fintype.sum_bool take, inputs, sum_filter]
  have hi : Function.Injective (before v) := by
    intro x y he
    exact congrFun he ⟨0, by omega⟩
  apply Fintype.sum_of_injective _ hi
  · intro a ha
    rw [if_neg]
    intro he
    exact ha ⟨_, before_unique ht a v he.1⟩
  · intro b
    simp only [take, Legal, before_shift, true_and, mass_eq, lastBit]

end P73
