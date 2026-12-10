import Target

open Polynomial

/-! Proof of branch recovery. P_k is monic of degree k and the variation Pdot_k has no
coefficient in degree k or higher. If Pdot_(m+1) = Pdot_(m+2) = 0, the recurrence gives
qd_m P_m + q_m Pdot_m = 0; the degree-m coefficient gives qd_m = 0, then q_m ≠ 0 gives
Pdot_m = 0, and induction on m finishes. -/

theorem branch_cont_coeff (q : ℕ → ℝ) :
    ∀ k, (KO_cont q k).coeff k = 1 ∧ ∀ j, k < j → (KO_cont q k).coeff j = 0
  | 0 => by
    simp only [KO_cont]
    exact ⟨coeff_one_zero, fun j hj => by rw [coeff_one, ite_eq_right (by omega)]⟩
  | 1 => by
    simp only [KO_cont]
    exact ⟨coeff_X_one, fun j hj => coeff_X_of_ne_one (by omega)⟩
  | k + 2 => by
    obtain ⟨h1, h2⟩ := branch_cont_coeff q (k + 1)
    obtain ⟨_, h4⟩ := branch_cont_coeff q k
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [KO_cont, coeff_sub, coeff_C_mul]
      rw [show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, h1, h4 (k + 1 + 1) (by omega)]
      ring
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [KO_cont, coeff_sub, coeff_C_mul, coeff_X_mul]
      rw [h2 j' (by omega), h4 (j' + 1) (by omega)]
      ring

theorem branch_contDot_coeff (q qd : ℕ → ℝ) : ∀ k j, k ≤ j → (KO_contDot q qd k).coeff j = 0
  | 0, j, _ => by simp only [KO_contDot, coeff_zero]
  | 1, j, _ => by simp only [KO_contDot, coeff_zero]
  | k + 2, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [KO_contDot, coeff_sub, coeff_C_mul, coeff_X_mul]
    rw [branch_contDot_coeff q qd (k + 1) j' (by omega), (branch_cont_coeff q k).2 (j' + 1) (by omega),
      branch_contDot_coeff q qd k (j' + 1) (by omega)]
    ring

theorem branch_main_rec : ∀ m (q qd : ℕ → ℝ), (∀ k, k < m → q k ≠ 0) →
    KO_contDot q qd m = 0 → KO_contDot q qd (m + 1) = 0 → ∀ k, k < m → qd k = 0
  | 0 => fun _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero k)
  | m + 1 => fun q qd hq h1 h2 k hk => by
    have h2' : KO_contDot q qd (m + 2) = 0 := h2
    rw [show KO_contDot q qd (m + 2) = X * KO_contDot q qd (m + 1) - C (qd m) * KO_cont q m
      - C (q m) * KO_contDot q qd m by simp only [KO_contDot], h1, mul_zero, zero_sub] at h2'
    have hc := congrArg (fun p => Polynomial.coeff p m) h2'
    simp only [coeff_sub, coeff_neg, coeff_C_mul, (branch_cont_coeff q m).1,
      branch_contDot_coeff q qd m m le_rfl, coeff_zero, mul_zero, mul_one, sub_zero] at hc
    have hqdm : qd m = 0 := by linarith
    simp only [hqdm, map_zero, zero_mul, neg_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      C_eq_zero] at h2'
    have hPm : KO_contDot q qd m = 0 := h2'.resolve_left (hq m (by omega))
    have ih := branch_main_rec m q qd (fun k hk => hq k (by omega)) hPm h1
    by_cases hk' : k < m
    · exact ih k hk'
    · have hkm : k = m := by omega
      rw [hkm]
      exact hqdm

theorem wishpool_solution : wishpool_target_prop :=
  fun m q qd hq h1 h2 => branch_main_rec m q qd hq h1 h2
