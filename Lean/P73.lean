import P73Controls

/-! Public mathematical conclusion. P73.run_correct gives the corresponding
    executable solver on a binary string. -/
set_option autoImplicit false
namespace P73

theorem solution {t s : ℕ} (ht : 2 ≤ t) (hs : 0 < s) (f : ℕ) :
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
        (best n s f).card = (n.gcd (t+1)).choose ((f+1) * (n.gcd (t+1)) / (t+1)))) := by
  dsimp only
  refine ⟨poly_eq_trace ht hs rfl f, ?_, ?_, ?_⟩
  · intro r
    rw [← coefficient_eq ht hs rfl f r]
    exact coefficient_positive ht hs rfl f r
  · intro hf
    have he := family_empty ht hs rfl hf
    refine ⟨he, zero_poly ht hs rfl hf, (no_minimum_iff ht hs rfl f).mpr he, ?_⟩
    simp [best, he]
  · intro hf
    refine ⟨least_size ht hs rfl hf, ?_, best_binomial ht hs rfl hf⟩
    rw [← numBest_eq ht hs rfl, numBest, minimum?, if_pos hf]
    exact coefficient_eq ht hs rfl f _

end P73
