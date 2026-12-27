import P73DP

/-! Least size, number of minimizers, and the whole-window and saturated shortcuts. -/

set_option autoImplicit false
noncomputable section
namespace P73
open Finset Polynomial
open scoped Classical

variable {n t s f : ℕ} [NeZero n]

def best (n : ℕ) [NeZero n] (s f : ℕ) : Finset (Finset (ZMod n)) :=
  (family n s f).filter fun S ↦ ∀ T ∈ family n s f, S.card ≤ T.card

def minimum? (t n f : ℕ) : Option ℕ :=
  if f ≤ t then some (ceilQ (n * (f+1)) (t+1)) else none

def numBest (ht : 2 ≤ t) (n f : ℕ) : ℕ :=
  match minimum? t n f with
  | none => 0
  | some m => coefficient ht n f m

@[simp] theorem mem_family (s f : ℕ) (S : Finset (ZMod n)) :
    S ∈ family n s f ↔ Good s f S := by simp [family]

theorem no_minimum_iff (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f : ℕ) :
    minimum? t n f = none ↔ family n s f = ∅ := by
  by_cases hf : f ≤ t
  · obtain ⟨S, h, _⟩ := (least_size ht hs hn hf).1
    have hh := (mem_family s f S).mpr h
    have hne : family n s f ≠ ∅ := ne_empty_of_mem hh
    simp [minimum?, hf, hne]
  · simp [minimum?, hf, family_empty ht hs hn (not_le.mp hf)]

theorem minimum_iff (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f m : ℕ) :
    minimum? t n f = some m ↔
      IsLeast {r : ℕ | ∃ S : Finset (ZMod n), Good s f S ∧ S.card = r} m := by
  by_cases hf : f ≤ t
  · simp only [minimum?, if_pos hf, Option.some.injEq]
    exact ⟨fun e ↦ e ▸ least_size ht hs hn hf, fun h ↦ (least_size ht hs hn hf).unique h⟩
  · constructor
    · simp [minimum?, hf]
    · intro h
      obtain ⟨S, hS, _⟩ := h.1
      exact (empty_of_excess ht hs hn (not_le.mp hf) S hS).elim

theorem best_filter (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (hf : f ≤ t) :
    best n s f = (family n s f).filter fun S ↦ S.card = ceilQ (n * (f+1)) (t+1) := by
  have hmin := least_size ht hs hn hf
  obtain ⟨T, hT, htcard⟩ := hmin.1
  ext S
  rw [best, mem_filter, mem_filter]
  refine and_congr_right fun hS ↦ ?_
  constructor
  · intro h
    exact le_antisymm ((h T ((mem_family _ _ T).mpr hT)).trans htcard.le)
      (hmin.2 ⟨S, (mem_family _ _ S).mp hS, rfl⟩)
  · intro h U hu
    exact h.le.trans (hmin.2 ⟨U, (mem_family _ _ U).mp hu, rfl⟩)

/-- The number returned is exactly the number of minimizing original sets. -/
theorem numBest_eq (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) (f : ℕ) :
    numBest ht n f = (best n s f).card := by
  by_cases hf : f ≤ t
  · simp only [numBest, minimum?, if_pos hf, best_filter ht hs hn hf, coefficient_count ht hs hn]
  · simp [numBest, minimum?, hf, best, family_empty ht hs hn (not_le.mp hf)]

/-- The length-n window retains its starting position but contains every label once. -/
theorem whole_window (hn : n = t + 1) (x : Word n) (j : ZMod n) :
    win t x j = weight x := by
  have h := weight_range (fun z : ZMod n ↦ x (j + z))
  rw [win, ← hn, ← h]
  exact Equiv.sum_comp (Equiv.addLeft j) (fun z ↦ (x z).toNat)

theorem single_step (ht : 2 ≤ t) (hn : n = t*1+1) (f : ℕ) (S : Finset (ZMod n)) :
    Good 1 f S ↔ f+1 ≤ S.card := by
  rw [good_iff_windows ht (by decide : 0 < 1) hn, Valid]
  simp_rw [whole_window (by simpa using hn : n = t+1), weight_relabel]
  simp

theorem single_coeff (ht : 2 ≤ t) (hn : n = t*1+1) (f r : ℕ) :
    coefficient ht n f r = if f+1 ≤ r then n.choose r else 0 := by
  rw [coefficient_count ht (by decide : 0 < 1) hn]
  split
  · next hr =>
    have he : ((family n 1 f).filter fun S ↦ S.card = r) =
        powersetCard r (univ : Finset (ZMod n)) := by
      ext S
      rw [mem_filter, mem_family, single_step ht hn, mem_powersetCard]
      simp only [subset_univ, true_and]
      exact ⟨And.right, fun h ↦ ⟨h.symm ▸ hr, h⟩⟩
    rw [he, card_powersetCard, card_univ, ZMod.card]
  · next hr =>
    rw [filter_eq_empty_iff.mpr, card_empty]
    intro S hS he
    exact hr (he ▸ (single_step ht hn f S).mp ((mem_family _ _ S).mp hS))

theorem saturated_family (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) :
    family n s t = {univ} := by
  have hu : ∀ S : Finset (ZMod n), Good s t S → S = univ := by
    intro S h
    have hl := ((size_iff ht hs hn t S.card).mp ⟨S, h, rfl⟩).2
    rw [ceilQ_le (Nat.succ_pos _)] at hl
    have hx := Nat.le_of_mul_le_mul_right hl (Nat.succ_pos _)
    exact eq_univ_of_card S (le_antisymm (card_le_univ _) (by rwa [ZMod.card]))
  obtain ⟨S, h, _⟩ := (least_size ht hs hn (le_refl t)).1
  rw [hu S h] at h
  ext T
  rw [mem_family, mem_singleton]
  exact ⟨hu T, fun e ↦ e.symm ▸ h⟩

theorem saturated_poly (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1) :
    poly n s t = X ^ n := by
  rw [poly, saturated_family ht hs hn, sum_singleton, card_univ, ZMod.card]

end P73
