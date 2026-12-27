import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-! Shortest directed walks, adjacent distinguishers and a uniform short-arc witness. -/

set_option autoImplicit false
namespace P73

variable {n t s : ℕ}

/-- A walk in the original graph, appending exactly one allowed step at a time. -/
inductive Walk (s : ℕ) (w : ZMod n) : ZMod n → ℕ → Prop
  | nil : Walk s w w 0
  | step {a : ZMod n} {h : ℕ} (p : Walk s w a h)
      {b : ℕ} (hb : 0 < b) (hbs : b ≤ s) : Walk s w (a + b) (h + 1)

/-- The infimum of the lengths of actual walks. Reachability is proved below. -/
noncomputable def dist (s : ℕ) (w v : ZMod n) : ℕ :=
  sInf {h | Walk s w v h}

variable {w v : ZMod n} {h : ℕ}

/-- The representative of the displacement cannot exceed the total step budget. -/
theorem Walk.bound (p : Walk s w v h) : (v - w).val ≤ h * s := by
  induction p with
  | nil => simp
  | @step a l _ b _ hb ih =>
    rw [show a + (b : ZMod n) - w = a - w + b by ring, Nat.succ_mul]
    refine (ZMod.val_add_le _ _).trans (Nat.add_le_add ih ?_)
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hb

/-- Any displacement within budget can be achieved using at most that many steps. -/
theorem walk_budget (s : ℕ) (w : ZMod n) (h r : ℕ) (hr : r ≤ h * s) :
    ∃ d ≤ h, Walk s w (w + r) d := by
  induction h generalizing r with
  | zero =>
    simp at hr
    exact ⟨0, le_rfl, by simpa [hr] using (Walk.nil (s := s) (w := w))⟩
  | succ h ih =>
    rw [Nat.succ_mul] at hr
    by_cases hc : r ≤ h * s
    · obtain ⟨d, hd, p⟩ := ih r hc
      exact ⟨d, by omega, p⟩
    · obtain ⟨d, hd, p⟩ := ih (h * s) le_rfl
      have q := p.step (b := r - h * s) (by omega) (by omega)
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega : h * s ≤ r)] at q
      exact ⟨d + 1, by omega, q⟩

variable [NeZero n]

theorem walk_reaches (hs : 0 < s) (w v : ZMod n) :
    {h | Walk s w v h}.Nonempty := by
  let r := (v - w).val
  obtain ⟨d, _, p⟩ := walk_budget s w r r (Nat.le_mul_of_pos_right r hs)
  exact ⟨d, by simpa [r, add_comm] using p⟩

theorem dist_walk (hs : 0 < s) (w v : ZMod n) : Walk s w v (dist s w v) :=
  Nat.sInf_mem (walk_reaches hs w v)

/-- Full shortest-path characterization. -/
theorem dist_le_iff (hs : 0 < s) (w v : ZMod n) (h : ℕ) :
    dist s w v ≤ h ↔ (v - w).val ≤ h * s := by
  constructor
  · exact fun hle ↦ (dist_walk hs w v).bound.trans (Nat.mul_le_mul_right _ hle)
  · intro hle
    obtain ⟨d, hd, p⟩ := walk_budget s w h (v - w).val hle
    have pp : Walk s w v d := by simpa [add_comm] using p
    exact le_trans (Nat.sInf_le (s := {j | Walk s w v j}) pp) hd

/-- Natural-number ceiling with a denominator known positive at every use. -/
def ceilQ (a b : ℕ) : ℕ := (a + (b - 1)) / b

theorem ceilQ_le {b : ℕ} (hb : 0 < b) (a d : ℕ) : ceilQ a b ≤ d ↔ a ≤ d * b := by
  rw [ceilQ, Nat.div_le_iff_le_mul hb]
  omega

theorem dist_eq (hs : 0 < s) (w v : ZMod n) : dist s w v = ceilQ (v - w).val s := by
  apply le_antisymm
  · exact (dist_le_iff hs w v _).2 ((ceilQ_le hs _ _).1 le_rfl)
  · exact (ceilQ_le hs _ _).2 (dist_walk hs w v).bound

/-- At all non-wrapping positions, adjacency changes a layer exactly at a multiple. -/
private theorem layer_jump (hs : 0 < s) (r : ℕ) :
    ceilQ r s ≠ ceilQ (r+1) s ↔ ∃ i : ℕ, r = i * s := by
  have hr := (ceilQ_le hs r _).mp le_rfl
  have hr' := (ceilQ_le hs (r+1) _).mp le_rfl
  constructor
  · intro hne
    refine ⟨ceilQ r s, ?_⟩
    by_contra hno
    have h1 := (ceilQ_le hs (r+1) (ceilQ r s)).mpr (by omega)
    have h2 := (ceilQ_le hs r (ceilQ (r+1) s)).mpr (by omega)
    omega
  · rintro ⟨i, hi⟩ he
    have hle := (ceilQ_le hs r i).mpr hi.le
    rw [he] at hle
    have := (ceilQ_le hs (r+1) i).mp hle
    omega

omit [NeZero n] in
theorem order_gt (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1) : 1 < n := by
  have h := Nat.mul_le_mul_right s ht
  omega

omit [NeZero n] in
theorem val_one (hn : 1 < n) : (1 : ZMod n).val = 1 := by
  simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (a := 1) hn

omit [NeZero n] in
theorem adj_ne (a : ZMod n) (hn : 1 < n) : a ≠ a + 1 := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by simpa using (add_left_cancel (a := a)
    (show a + 1 = a + 0 by simpa using h.symm))
  have hv := val_one hn
  rw [h1, ZMod.val_zero] at hv
  omega

/-- All adjacent distinguishing sources, including both endpoints. -/
theorem adjacent_iff (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1) (a w : ZMod n) :
    dist s w a ≠ dist s w (a + 1) ↔ ∃ i : ℕ, i ≤ t ∧ (a - w).val = i * s := by
  have hn1 := order_gt ht hs hn
  have ha := (a - w).val_lt
  have h1 := val_one hn1
  rw [dist_eq hs, dist_eq hs, show a + 1 - w = (a - w) + 1 by ring]
  by_cases h : (a - w).val + (1 : ZMod n).val < n
  · rw [ZMod.val_add_of_lt h, h1, layer_jump hs]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Nat.le_of_mul_le_mul_right (by omega) hs, hi⟩
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
  · rw [ZMod.val_add_of_le (not_lt.mp h), h1,
        show (a-w).val + 1 - n = 0 by omega]
    have hz : ceilQ 0 s = 0 := Nat.eq_zero_of_le_zero ((ceilQ_le hs 0 0).mpr (by simp))
    have hne : ceilQ (a-w).val s ≠ 0 := by
      intro he
      have := (ceilQ_le hs (a-w).val 0).mp he.le
      simp only [zero_mul] at this
      omega
    rw [hz]
    exact iff_of_true hne ⟨t, le_rfl, by omega⟩

private theorem ceil_mono (hs : 0 < s) {r q : ℕ} (h : r ≤ q) :
    ceilQ r s ≤ ceilQ q s :=
  (ceilQ_le hs _ _).mpr (h.trans ((ceilQ_le hs _ _).mp le_rfl))

private theorem ceil_separate (hs : 0 < s) {r q : ℕ} (h : r + s ≤ q) :
    ceilQ r s < ceilQ q s := by
  have hm := ceil_mono hs h
  have hj : ceilQ (r + s) s = ceilQ r s + 1 := by
    rw [ceilQ, ceilQ, show r + s + (s - 1) = r + (s - 1) + s by omega,
      Nat.add_div_right _ hs]
  omega

/-- The first edge of the chosen short arc works simultaneously for every source. -/
theorem short_arc (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1)
    (a b : ZMod n) (hab : a ≠ b) (hq : 2 * (b - a).val ≤ n) :
    ∀ w, dist s w a ≠ dist s w (a + 1) → dist s w a ≠ dist s w b := by
  intro w hdiff heq
  rw [dist_eq hs, dist_eq hs] at heq hdiff
  have he : b - w = (a - w) + (b - a) := by ring
  have hq0 := (ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr hab.symm)
  have hn1 := order_gt ht hs hn
  have h1 := val_one hn1
  have hsmall : (a - w).val + (b - a).val < n := by
    by_contra! hw
    have hb : (b - w).val = (a - w).val + (b - a).val - n := by
      rw [he, ZMod.val_add_of_le hw]
    have hts := Nat.mul_le_mul_right s ht
    have hl : (b - w).val + s ≤ (a - w).val := by omega
    exact (ceil_separate hs hl).ne heq.symm
  have hb : (b - w).val = (a - w).val + (b - a).val := by
    rw [he, ZMod.val_add_of_lt hsmall]
  have hev : (a + 1 - w).val = (a - w).val + 1 := by
    rw [show a + 1 - w = a - w + 1 by ring,
      ZMod.val_add_of_lt (by omega : (a - w).val + (1 : ZMod n).val < n), h1]
  exact hdiff (le_antisymm (ceil_mono hs (by omega))
    ((ceil_mono hs (show (a + 1 - w).val ≤ (b - w).val by omega)).trans heq.ge))

/-- On a half-turn tie, take the endpoint with the larger standard representative. -/
def anchor (u v : ZMod n) : ZMod n :=
  if 2 * (v - u).val < n ∨ (2 * (v - u).val = n ∧ v.val < u.val) then u else v

theorem uniform_edge (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t * s + 1)
    (u v : ZMod n) (hne : u ≠ v) :
    ∀ w, dist s w (anchor u v) ≠ dist s w (anchor u v + 1) → dist s w u ≠ dist s w v := by
  unfold anchor
  split
  · next h => exact short_arc ht hs hn u v hne (by omega)
  · next h =>
    have : NeZero (v - u) := ⟨sub_ne_zero.mpr hne.symm⟩
    have hq := ZMod.val_neg_of_ne_zero (v - u)
    rw [neg_sub] at hq
    exact fun w hw ↦ (short_arc ht hs hn v u hne.symm (by omega) w hw).symm

end P73
