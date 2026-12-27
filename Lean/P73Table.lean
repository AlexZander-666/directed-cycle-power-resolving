import P73Store

/-! The integer recurrence as finite tables of coefficient rows. Both indices in
    the table are binary words. Each entry in a new layer reads only the preceding
    layer. Reads outside the preceding degree range return zero. -/
set_option autoImplicit false
namespace P73
open Finset

variable {t h n k : ℕ}

abbrev Layer (t h : ℕ) := Store (Store (Vector ℕ (h+1)) t) t

def cell (A : Layer t h) (u v : State t) (r : ℕ) : ℕ :=
  if hr : r < h+1 then (fetch (fetch A u) v)[r] else 0

def makeLayer (t h : ℕ) (f : State t → State t → ℕ → ℕ) : Layer t h :=
  tab t fun u => tab t fun v => Vector.ofFn fun r : Fin (h+1) => f u v r

theorem cell_makeLayer (t h : ℕ) (f : State t → State t → ℕ → ℕ)
    (u v : State t) (r : ℕ) (hr : r ≤ h) :
    cell (makeLayer t h f) u v r = f u v r := by
  simp only [cell, makeLayer, dif_pos (Nat.lt_succ_of_le hr), fetch_tab, Vector.getElem_ofFn]

def baseLayer (t : ℕ) : Layer t 0 :=
  makeLayer t 0 fun u v r => if u = v ∧ r = 0 then 1 else 0

def advance (ht : 2 ≤ t) (k : ℕ) (A : Layer t h) : Layer t (h+1) :=
  makeLayer t (h+1) fun u v r =>
    let b := (v ⟨t-1, by omega⟩).toNat
    fromTwo ht k v fun a => if b ≤ r then cell A u a (r-b) else 0

def layers (ht : 2 ≤ t) (k : ℕ) : (h : ℕ) → Layer t h
  | 0 => baseLayer t
  | h+1 => advance ht k (layers ht k h)

theorem cell_layers (ht : 2 ≤ t) (k h : ℕ) (u v : State t) (r : ℕ) :
    cell (layers ht k h) u v r = dp ht k u h v r := by
  induction h generalizing v r with
  | zero =>
    by_cases hr : r ≤ 0
    · rw [layers, baseLayer, cell_makeLayer _ _ _ _ _ _ hr, dp]
    · rw [dp_support _ _ _ _ _ _ (by omega)]
      exact dif_neg (by omega)
  | succ h ih =>
    by_cases hr : r ≤ h+1
    · rw [layers, advance, cell_makeLayer _ _ _ _ _ _ hr, dp]
      dsimp only
      rw [fromTwo_eq]
      apply sum_congr rfl
      intro a _
      rw [ih]
      rfl
    · rw [dp_support _ _ _ _ _ _ (by omega)]
      exact dif_neg (by omega)

/-- Quantitative certificate for a row of the actual table. -/
theorem stored_width (ht : 2 ≤ t) (k h : ℕ) (u v : State t) (r : ℕ) :
    width (cell (layers ht k h) u v r) ≤ h+1 := by
  rw [cell_layers]
  exact dp_width ht k u h v r

def diag (A : Layer t n) (r : ℕ) : ℕ :=
  total t (fun u => cell A u u r)

theorem diag_eq (ht : 2 ≤ t) (n f r : ℕ) (hf : f ≤ t) :
    diag (layers ht (f+1) n) r = coefficient ht n f r := by
  simp only [diag, total_eq, cell_layers, coefficient, if_pos hf]

/-- Build the final layer once, then sum its diagonals at all requested degrees. -/
def allCoeffs (ht : 2 ≤ t) (n f : ℕ) : List ℕ :=
  let A := layers ht (f+1) n
  (List.range (n+1)).map (diag A)

theorem allCoeffs_eq (ht : 2 ≤ t) (n f : ℕ) (hf : f ≤ t) :
    allCoeffs ht n f = (List.range (n+1)).map (coefficient ht n f) := by
  dsimp only [allCoeffs]
  rw [show diag (layers ht (f+1) n) = coefficient ht n f from funext
    (fun r => diag_eq ht n f r hf)]

end P73
