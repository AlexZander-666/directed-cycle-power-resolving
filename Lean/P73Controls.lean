import P73Schedule

/-! Required examples and single-condition negative controls, stated at the original
    directed distances. Finite reductions are checked in the kernel. -/
set_option autoImplicit false
namespace P73

theorem r13_adjacent (w : ZMod 13) :
    dist 6 w 0 ≠ dist 6 w 1 ↔ w = 0 ∨ w = 7 ∨ w = 1 := by
  revert w
  simp only [dist_eq (by decide : 0 < 6)]
  decide +kernel

/-- M1. Even excluding only the terminal endpoint would discard a valid set. -/
theorem endpoint_control :
    let S : Finset (ZMod 13) := {1,3,6,8,11}
    Good 6 0 S ∧ ¬ ∃ w ∈ S, w ≠ 1 ∧ dist 6 w 0 ≠ dist 6 w 1 := by
  dsimp only
  constructor
  · rw [good_iff_windows (t:=2) (by decide) (by decide) rfl, Valid]
    decide +kernel
  · simp only [r13_adjacent]
    decide +kernel

theorem half_turn :
    let S : Finset (ZMod 10) := {0,2,4,6,8}
    Good 3 1 S ∧ anchor (4 : ZMod 10) 9 = 9 ∧
    (∀ w : ZMod 10, dist 3 w 9 ≠ dist 3 w 0 ↔ w = 9 ∨ w = 6 ∨ w = 3 ∨ w = 0) ∧
    (∀ w : ZMod 10, dist 3 w 9 ≠ dist 3 w 0 → dist 3 w 9 ≠ dist 3 w 4) := by
  dsimp only
  constructor
  · rw [good_iff_windows (t:=3) (by decide) (by decide) rfl, Valid]
    decide +kernel
  · simp only [dist_eq (by decide : 0 < 3)]
    decide +kernel

/-- M2. Every pair has one selected source, yet the single failure 6 defeats (9,0). -/
theorem one_source_control :
    let S : Finset (ZMod 10) := {2,4,6,8}
    Good 3 0 S ∧ ¬ Good 3 1 S ∧
      (∀ w ∈ S \ {6}, dist 3 w 9 = dist 3 w 0) := by
  dsimp only
  have h : ∀ w ∈ ({2,4,6,8} : Finset (ZMod 10)) \ {6}, dist 3 w 9 = dist 3 w 0 := by
    simp only [dist_eq (by decide : 0 < 3)]
    decide +kernel
  refine ⟨?_, ?_, h⟩
  · rw [good_iff_windows (t:=3) (by decide) (by decide) rfl, Valid]
    decide +kernel
  · intro hg
    obtain ⟨w, hw, hd⟩ := hg {6} (by decide) (by decide) 9 0 (by decide)
    exact hd (h w hw)

def ExactFailures {n : ℕ} (s f : ℕ) (S : Finset (ZMod n)) : Prop :=
  ∀ F : Finset (ZMod n), F ⊆ S → F.card = f → ∀ u v : ZMod n, u ≠ v →
    ∃ w ∈ S \ F, dist s w u ≠ dist s w v

/-- M3. There is no legal failure set of size exactly two inside a singleton. -/
theorem exact_control :
    let S : Finset (ZMod 3) := {0}
    ExactFailures 1 2 S ∧ ¬ Good 1 2 S := by
  dsimp only
  constructor
  · intro F hF he
    have := Finset.card_le_card hF
    rw [Finset.card_singleton] at this
    omega
  · intro h
    obtain ⟨w, hw, _⟩ := h {0} (by decide) (by decide) 0 1 (by decide)
    simp at hw

theorem full_window_control : Good 1 1 ({0,1} : Finset (ZMod 3)) := by
  rw [single_step (t:=2) (by decide) rfl]
  decide

/-- The two alternating words count separately. -/
theorem short_period_count : (best 10 3 1).card = 2 := by
  rw [best_binomial (t:=3) (s:=3) (n:=10) (f:=1) (by decide) (by decide) rfl (by decide) (by decide)]
  decide

end P73
