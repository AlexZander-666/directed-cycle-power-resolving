import P73Period

/-! Closed binomial count when the double counting lower bound is integral. -/

set_option autoImplicit false
noncomputable section
namespace P73
open Finset

variable {n t s f : ℕ} [NeZero n]

theorem exact_ceil {a b : ℕ} (hb : 0 < b) (hd : b ∣ a) : ceilQ a b * b = a := by
  have e := Nat.div_mul_cancel hd
  exact le_antisymm
    ((Nat.mul_le_mul_right _ ((ceilQ_le hb a _).mpr e.ge)).trans e.le)
    ((ceilQ_le hb a _).mp le_rfl)

theorem best_flat (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1)
    (hf : f ≤ t) (hd : t+1 ∣ n*(f+1)) (S : Finset (ZMod n)) :
    S ∈ best n s f ↔ Flat t (f+1) (relabel (perm hn) S) := by
  rw [best_filter ht hs hn hf, mem_filter, mem_family, good_iff_windows ht hs hn,
    ← weight_relabel (perm hn) S]
  have he := exact_ceil (Nat.succ_pos _) hd
  constructor
  · rintro ⟨hv, hw⟩
    have ha := sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ hv j)
    have hh := ha.mp (by
      rw [total_windows, hw, he, sum_const, card_univ, ZMod.card, smul_eq_mul])
    exact fun j ↦ (hh j (mem_univ _)).symm
  · intro h
    refine ⟨fun j ↦ (h j).ge, Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t) ?_⟩
    rw [← total_windows, he]
    simp_rw [h _]
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- In the integral case each free residue class must be repeated in its original position. -/
theorem best_binomial (ht : 2 ≤ t) (hs : 0 < s) (hn : n = t*s+1)
    (hf : f ≤ t) (hd : t+1 ∣ n*(f+1)) :
    (best n s f).card =
      (n.gcd (t+1)).choose ((f+1) * (n.gcd (t+1)) / (t+1)) := by
  let g := n.gcd (t+1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n (Nat.succ_pos t)
  have : NeZero g := ⟨hg.ne'⟩
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgl : g ∣ t+1 := Nat.gcd_dvd_right _ _
  have hle := Nat.le_of_dvd (NeZero.pos n) hgn
  let R := relabel (perm hn)
  let Q := relabel (Equiv.refl (ZMod g))
  let c := (f+1)*g/(t+1)
  have hfwd (S : Finset (ZMod n)) (h : S ∈ best n s f) : Flat t (f+1) (R S) :=
    (best_flat ht hs hn hf hd S).mp h
  have he (S : Finset (ZMod n)) (h : S ∈ best n s f) :
      (t+1)/g * weight (shrink g (R S)) = f+1 := by
    rw [← win_expand hgn hgl _ (0 : ZMod n), expand_shrink (hfwd S h)]
    exact hfwd S h 0
  have hc (S : Finset (ZMod n)) (h : S ∈ best n s f) :
      weight (shrink g (R S)) = c := by
    unfold c
    have hmul : (f+1)*g = weight (shrink g (R S)) * (t+1) := by
      calc
        _ = ((t+1)/g * weight (shrink g (R S))) * g := by rw [he S h]
        _ = weight (shrink g (R S)) * ((t+1)/g * g) := by ring
        _ = _ := by rw [Nat.div_mul_cancel hgl]
    rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have hk : (t+1)/g * c = f+1 := by
    obtain ⟨S, hS, hcard⟩ := (least_size ht hs hn hf).1
    have h : S ∈ best n s f := by
      rw [best_filter ht hs hn hf, mem_filter, mem_family]
      exact ⟨hS, hcard⟩
    rw [← hc S h, he S h]
  calc
    _ = (powersetCard c (univ : Finset (ZMod g))).card := by
      apply card_bij (fun (S : Finset (ZMod n)) _ ↦ Q.symm (shrink g (R S)))
      · intro S h
        refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
        rw [← weight_relabel (Equiv.refl (ZMod g))]
        change weight (Q (Q.symm (shrink g (R S)))) = c
        rw [Equiv.apply_symm_apply, hc S h]
      · intro S hS T hT h
        have hu := congrArg (expand n) (Q.symm.injective h)
        rw [expand_shrink (hfwd S hS), expand_shrink (hfwd T hT)] at hu
        exact R.injective hu
      · intro T hT
        let S := R.symm (expand n (Q T))
        have e : R S = expand n (Q T) := R.apply_symm_apply _
        have hcT : weight (Q T) = c :=
          (weight_relabel _ T).trans (mem_powersetCard.mp hT).2
        refine ⟨S, (best_flat ht hs hn hf hd S).mpr ?_, ?_⟩
        · change Flat t (f+1) (R S)
          intro j
          rw [e, win_expand hgn hgl, hcT, hk]
        · rw [e, shrink_expand hle, Q.symm_apply_apply]
    _ = _ := by rw [card_powersetCard, card_univ, ZMod.card]

end P73
