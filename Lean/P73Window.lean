import P73Graph
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Equivalence between arbitrary landmark failures and all labelled cyclic windows. -/

set_option autoImplicit false
namespace P73
open Finset

variable {n t s f : ℕ}

/-- A failed landmark remains a target, and distances still use all original arcs. -/
def Good (s f : ℕ) (S : Finset (ZMod n)) : Prop :=
  ∀ F : Finset (ZMod n), F ⊆ S → F.card ≤ f → ∀ u v : ZMod n, u ≠ v →
    ∃ w ∈ S \ F, dist s w u ≠ dist s w v

/-- Selected sources that distinguish the adjacent pair starting at a. -/
noncomputable def selected (s : ℕ) (S : Finset (ZMod n)) (a : ZMod n) : Finset (ZMod n) :=
  S.filter fun w ↦ dist s w a ≠ dist s w (a + 1)

variable [NeZero n]

theorem good_iff_adjacent (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1)
    (S : Finset (ZMod n)) :
    Good s f S ↔ ∀ a, f + 1 ≤ (selected s S a).card := by
  constructor
  · intro h a
    by_contra! hc
    obtain ⟨w, hw, hd⟩ :=
      h (selected s S a) (filter_subset _ _) (by omega) a _ (adj_ne a (order_gt ht hs hn))
    exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, hd⟩)
  · intro h F _ hF u v huv
    have hns : ¬ selected s S (anchor u v) ⊆ F := by
      intro hh
      have := card_le_card hh
      have := h (anchor u v)
      omega
    obtain ⟨w, hw, hwF⟩ := not_subset.mp hns
    obtain ⟨hwS, hd⟩ := mem_filter.mp hw
    exact ⟨w, mem_sdiff.mpr ⟨hwS, hwF⟩, uniform_edge ht hs hn u v huv w hd⟩

omit [NeZero n] in
private theorem mul_inv (hn : n = t * s + 1) : (t : ZMod n) * -(s : ZMod n) = 1 := by
  have e := ZMod.natCast_self n
  have e' : ((t : ZMod n) * s + 1) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (show (↑(t * s + 1) : ZMod n) = 0 by rw [← hn]; exact e)
  rw [mul_neg, eq_neg_of_add_eq_zero_left e', neg_neg]

/-- At position j put the old label −s j. Its inverse multiplies by t. -/
def perm (hn : n = t * s + 1) : Equiv.Perm (ZMod n) where
  toFun j := -(s : ZMod n) * j
  invFun a := (t : ZMod n) * a
  left_inv j := by dsimp only; rw [← mul_assoc, mul_inv hn, one_mul]
  right_inv a := by dsimp only; rw [← mul_assoc, mul_comm (-(s : ZMod n)), mul_inv hn, one_mul]

abbrev Word (n : ℕ) := ZMod n → Bool

/-- Every labelled subset corresponds to exactly one time-indexed word. -/
def relabel (e : Equiv.Perm (ZMod n)) : Finset (ZMod n) ≃ Word n where
  toFun S j := decide (e j ∈ S)
  invFun x := univ.filter fun a ↦ x (e.symm a) = true
  left_inv S := by ext a; simp
  right_inv x := by funext j; simp

def weight (x : Word n) : ℕ := ∑ j, (x j).toNat

def win (t : ℕ) (x : Word n) (j : ZMod n) : ℕ :=
  ∑ h ∈ range (t + 1), (x (j + h)).toNat

def Valid (t k : ℕ) (x : Word n) : Prop := ∀ j, k ≤ win t x j

theorem bit_relabel (e : Equiv.Perm (ZMod n)) (S : Finset (ZMod n)) (j : ZMod n) :
    (relabel e S j).toNat = if e j ∈ S then 1 else 0 := by
  change (decide (e j ∈ S)).toNat = _
  by_cases h : e j ∈ S <;> simp [h]

theorem weight_relabel (e : Equiv.Perm (ZMod n)) (S : Finset (ZMod n)) :
    weight (relabel e S) = S.card := by
  unfold weight
  simp_rw [bit_relabel]
  rw [Equiv.sum_comp e (fun a ↦ if a ∈ S then (1 : ℕ) else 0), ← card_filter, filter_univ_mem]

omit [NeZero n] in
private theorem perm_displ (hn : n = t * s + 1) (j : ZMod n) (h : ℕ) :
    perm hn j - perm hn (j + h) = (↑(h * s) : ZMod n) := by
  change -(s : ZMod n) * j - -(s : ZMod n) * (j + h) = _
  rw [Nat.cast_mul]
  ring

/-- The selected sources at the adjacent pair are counted once each, even for s=1. -/
theorem win_card (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1)
    (S : Finset (ZMod n)) (j : ZMod n) :
    win t (relabel (perm hn) S) j = (selected s S (perm hn j)).card := by
  unfold win
  simp_rw [bit_relabel]
  rw [← card_filter]
  have hv : ∀ h : ℕ, h ≤ t → (perm hn j - perm hn (j + h)).val = h * s := by
    intro h hh
    have hle := Nat.mul_le_mul_right s hh
    rw [perm_displ, ZMod.val_natCast_of_lt (by omega)]
  apply card_bij (fun (h : ℕ) _ ↦ perm hn (j + h))
  · intro h hh
    obtain ⟨hr, hm⟩ := mem_filter.mp hh
    have hl := Nat.le_of_lt_succ (mem_range.mp hr)
    exact mem_filter.mpr ⟨hm, (adjacent_iff ht hs hn _ _).mpr ⟨h, hl, hv h hl⟩⟩
  · intro h hh l hl heq
    have h1 := hv h (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hh).1))
    have h2 := hv l (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hl).1))
    rw [heq, h2] at h1
    exact Nat.eq_of_mul_eq_mul_right hs h1.symm
  · intro w hw
    obtain ⟨hm, hd⟩ := mem_filter.mp hw
    obtain ⟨h, hl, he⟩ := (adjacent_iff ht hs hn _ _).mp hd
    have eq : perm hn (j + h) = w :=
      sub_right_injective (ZMod.val_injective n ((hv h hl).trans he.symm))
    exact ⟨h, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl), eq.symm ▸ hm⟩, eq⟩

/-- The original all-failures predicate and all n windows are equivalent. -/
theorem good_iff_windows (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1)
    (S : Finset (ZMod n)) :
    Good s f S ↔ Valid t (f + 1) (relabel (perm hn) S) := by
  rw [good_iff_adjacent ht hs hn, Valid]
  simp_rw [win_card ht hs hn]
  exact (perm hn).surjective.forall

end P73
