import OMAStatements.S_oeis_a294115

open PowerSeries OMA.S_oeis_a294115

private lemma constantCoeff_subst_zero {f g : ℚ⟦X⟧} (hg0 : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  have hg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hg,
      finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro d hd
    have h0 : coeff 0 (g ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_pow, hg0, zero_pow hd]
    simp [h0]

private lemma subst_one_eq {g : ℚ⟦X⟧} (hg : HasSubst g) : (1 : ℚ⟦X⟧).subst g = 1 := by
  rw [← coe_substAlgHom hg, map_one]

private lemma one_add_X_mul_deriv_log :
    (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (log ℚ) = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp [deriv_log, coeff_zero_X_mul]
  · simp [deriv_log, coeff_succ_X_mul, pow_succ]

private lemma exp_subst_log : (exp ℚ).subst (log ℚ) = 1 + X := by
  set E : ℚ⟦X⟧ := (exp ℚ).subst (log ℚ)
  have hE0 : constantCoeff E = 1 := by
    rw [constantCoeff_subst_zero constantCoeff_log, constantCoeff_exp]
  have hEd : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ E = E := by
    calc
      (1 + X) * d⁄dX ℚ E
          = (1 + X) * ((d⁄dX ℚ (exp ℚ)).subst (log ℚ) * d⁄dX ℚ (log ℚ)) := by
              rw [derivative_subst HasSubst.log]
      _ = E * ((1 + X) * d⁄dX ℚ (log ℚ)) := by
              rw [derivative_exp]; ring
      _ = E := by rw [one_add_X_mul_deriv_log, mul_one]
  have hcoeff : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * coeff (n + 1) E =
      (1 - (n : ℚ)) * coeff n E := by
    intro n
    have h1 := congrArg (coeff n) hEd
    rw [add_mul, one_mul, map_add, coeff_derivative] at h1
    rcases n with _ | n
    · rw [coeff_zero_X_mul, add_zero] at h1
      simp only [Nat.cast_zero, sub_zero, one_mul, Nat.zero_add, Nat.cast_one] at h1 ⊢
      linarith
    · rw [coeff_succ_X_mul, coeff_derivative] at h1
      push_cast at h1 ⊢
      linarith
  ext n
  rcases n with _ | _ | n
  · rw [coeff_zero_eq_constantCoeff, hE0]; simp
  · have h0 := hcoeff 0
    rw [coeff_zero_eq_constantCoeff, hE0] at h0
    simp only [Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero] at h0
    simp [h0]
  · have hz : ∀ k : ℕ, coeff (k + 2) E = 0 := by
      intro k
      induction k with
      | zero =>
        have h1 := hcoeff 1
        norm_num at h1
        exact h1
      | succ k ih =>
        have hk := hcoeff (k + 2)
        rw [ih, mul_zero] at hk
        have hne : ((k + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hk).resolve_left hne
    have hzn := hz n
    rw [show n + 2 = (n + 1) + 1 from rfl] at hzn ⊢
    rw [hzn, map_add, coeff_one, if_neg (by omega), zero_add, coeff_X, if_neg (by omega)]

private lemma exp_subst_logOf {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) :
    (exp ℚ).subst (logOf f) = f := by
  have hf1 : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hsub := subst_comp_subst_apply (R := ℚ) (S := ℚ) (T := ℚ) HasSubst.log hf1 (exp ℚ)
  rw [logOf_eq, ← hsub, exp_subst_log, subst_add hf1, subst_one_eq hf1, subst_X hf1, add_sub_cancel]

private lemma deriv_weighted_eq (m : ℕ) (G R : ℚ⟦X⟧)
    (hG : G = 1 + X * G ^ m)
    (hR0 : constantCoeff R = 0)
    (hlog : (logOf G).subst R = X) :
    R = rescale (-((m : ℚ) - 1)) (exp ℚ) - rescale (-(m : ℚ)) (exp ℚ) := by
  have hR : HasSubst R := HasSubst.of_constantCoeff_zero' hR0
  have hG0 : constantCoeff G = 1 := by
    have := congrArg constantCoeff hG
    simpa using this
  have hL : HasSubst (logOf G) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_logOf hG0)
  have hGR : G.subst R = exp ℚ := by
    have h1 : PowerSeries.subst R ((exp ℚ).subst (logOf G)) = G.subst R := by
      rw [exp_subst_logOf hG0]
    have h2 := subst_comp_subst_apply (R := ℚ) (S := ℚ) (T := ℚ) hL hR (exp ℚ)
    rw [← h1, h2]
    change (exp ℚ).subst ((logOf G).subst R) = exp ℚ
    rw [hlog, X_subst]
  have hsub : exp ℚ = 1 + R * rescale (m : ℚ) (exp ℚ) := by
    have h1 := congrArg (substAlgHom hR) hG
    rw [map_add, map_one, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at h1
    rw [hGR, exp_pow_eq_rescale_exp] at h1
    exact h1
  have hmul := congrArg (fun z => rescale (-(m : ℚ)) (exp ℚ) * z) hsub
  rw [mul_add, mul_one, ← mul_assoc, mul_comm (rescale (-(m : ℚ)) (exp ℚ)) R,
      mul_assoc, exp_mul_exp_eq_exp_add] at hmul
  conv_lhs at hmul =>
    rhs
    rw [show (exp ℚ) = rescale (1 : ℚ) (exp ℚ) from by simp]
  rw [exp_mul_exp_eq_exp_add] at hmul
  have h0 : rescale (-(m : ℚ) + (m : ℚ)) (exp ℚ) = 1 := by
    simp [neg_add_cancel]
  rw [h0, mul_one] at hmul
  have h1 : (-(m : ℚ) + 1) = -((m : ℚ) - 1) := by ring
  rw [h1] at hmul
  rw [hmul, add_sub_cancel_left]

private lemma deriv_weighted_id (m : ℕ) (G R : ℚ⟦X⟧)
    (hG : G = 1 + X * G ^ m)
    (hR0 : constantCoeff R = 0)
    (hlog : (logOf G).subst R = X) :
    linear (m : ℚ) * linear ((m : ℚ) - 1) * d⁄dX ℚ (weighted R) = 1 := by
  have hR := deriv_weighted_eq m G R hG hR0 hlog
  have hw : weighted R = rescale (m : ℚ) (log ℚ) - rescale ((m : ℚ) - 1) (log ℚ) := by
    ext n
    rcases n with _ | n
    · simp [weighted, map_sub, coeff_rescale, coeff_log]
    · simp only [weighted, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, coeff_mk, hR, map_sub, coeff_rescale, coeff_exp, coeff_log,
        Algebra.algebraMap_self, RingHom.id_apply, one_div]
      have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac_ne : (n.factorial : ℚ) ≠ 0 := by positivity
      have hn_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hfac]
      have hp1 : (-((m : ℚ) - 1)) ^ (n + 1) = (-1 : ℚ) ^ (n + 1) * ((m : ℚ) - 1) ^ (n + 1) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hp2 : (-(m : ℚ)) ^ (n + 1) = (-1 : ℚ) ^ (n + 1) * (m : ℚ) ^ (n + 1) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hp3 : (-1 : ℚ) ^ (n + 1 + 1) = -((-1 : ℚ) ^ (n + 1)) := by
        rw [pow_succ]; ring
      rw [hp1, hp2, hp3]
      field_simp
      ring
  have hlin_log : ∀ a : ℚ, linear a * d⁄dX ℚ (rescale a (log ℚ)) = C a := by
    intro a
    rw [rescale_eq_subst]
    have ha : HasSubst (a • X : ℚ⟦X⟧) := HasSubst.smul_X' a
    rw [derivative_subst ha]
    have hdax : d⁄dX ℚ (a • X : ℚ⟦X⟧) = C a := by
      ext k
      rw [coeff_derivative, smul_eq_C_mul, coeff_C_mul, coeff_X, coeff_C]
      rcases k with _ | k <;> simp
    rw [hdax]
    have hmul_sub : linear a * (d⁄dX ℚ (log ℚ)).subst (a • X) = 1 := by
      have h1 := congrArg (substAlgHom ha) one_add_X_mul_deriv_log
      simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h1
      simpa [linear, smul_eq_C_mul] using h1
    calc
      linear a * ((d⁄dX ℚ (log ℚ)).subst (a • X) * C a)
          = (linear a * (d⁄dX ℚ (log ℚ)).subst (a • X)) * C a := by ring
      _ = 1 * C a := by rw [hmul_sub]
      _ = C a := one_mul _
  rw [hw, map_sub]
  calc
    linear (m : ℚ) * linear ((m : ℚ) - 1) * (d⁄dX ℚ (rescale (m : ℚ) (log ℚ)) - d⁄dX ℚ (rescale ((m : ℚ) - 1) (log ℚ)))
        = linear ((m : ℚ) - 1) * (linear (m : ℚ) * d⁄dX ℚ (rescale (m : ℚ) (log ℚ))) -
          linear (m : ℚ) * (linear ((m : ℚ) - 1) * d⁄dX ℚ (rescale ((m : ℚ) - 1) (log ℚ))) := by ring
    _ = linear ((m : ℚ) - 1) * C (m : ℚ) - linear (m : ℚ) * C ((m : ℚ) - 1) := by
          rw [hlin_log (m : ℚ), hlin_log ((m : ℚ) - 1)]
    _ = 1 := by
          simp only [linear, map_sub, map_one]
          ring

theorem OMA.solution : type_of% @OMA.S_oeis_a294115.main := by
  intro m G R hG hR0 hlog
  set W : ℚ⟦X⟧ := weighted R
  have hW0 : constantCoeff W = 0 := by
    simp [W, weighted, ← coeff_zero_eq_constantCoeff_apply]
  have hW : HasSubst W := HasSubst.of_constantCoeff_zero' hW0
  set E : ℚ⟦X⟧ := output R
  have hE_eq : E = (exp ℚ).subst W := rfl
  set F : ℚ⟦X⟧ := E * linear ((m : ℚ) - 1)
  have hE0 : constantCoeff E = 1 := by
    rw [hE_eq, constantCoeff_subst_zero hW0, constantCoeff_exp]
  have hF0 : constantCoeff F = 1 := by
    simp [F, hE0, linear]
  have hEd : linear (m : ℚ) * linear ((m : ℚ) - 1) * d⁄dX ℚ E = E := by
    calc
      linear (m : ℚ) * linear ((m : ℚ) - 1) * d⁄dX ℚ E
          = linear (m : ℚ) * linear ((m : ℚ) - 1) * ((d⁄dX ℚ (exp ℚ)).subst W * d⁄dX ℚ W) := by
              rw [hE_eq, derivative_subst hW]
      _ = E * (linear (m : ℚ) * linear ((m : ℚ) - 1) * d⁄dX ℚ W) := by
              rw [derivative_exp, hE_eq]; ring
      _ = E := by rw [deriv_weighted_id m G R hG hR0 hlog, mul_one]
  have hFd : linear (m : ℚ) * d⁄dX ℚ F = C (m : ℚ) * F := by
    have hdl : d⁄dX ℚ (linear ((m : ℚ) - 1)) = C ((m : ℚ) - 1) := by
      simp [linear]
    calc
      linear (m : ℚ) * d⁄dX ℚ F
          = linear (m : ℚ) * (E * d⁄dX ℚ (linear ((m : ℚ) - 1)) + linear ((m : ℚ) - 1) * d⁄dX ℚ E) := by
              rw [show F = E * linear ((m : ℚ) - 1) from rfl, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      _ = linear (m : ℚ) * linear ((m : ℚ) - 1) * d⁄dX ℚ E +
            E * linear (m : ℚ) * C ((m : ℚ) - 1) := by
              rw [hdl]; ring
      _ = E + E * linear (m : ℚ) * C ((m : ℚ) - 1) := by rw [hEd]
      _ = E * (1 + linear (m : ℚ) * C ((m : ℚ) - 1)) := by ring
      _ = E * (C (m : ℚ) * linear ((m : ℚ) - 1)) := by
            congr 1; simp only [linear, map_sub, map_one]; ring
      _ = C (m : ℚ) * F := by simp [F]; ring
  have hcoeff : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * coeff (n + 1) F =
      (m : ℚ) * (1 - (n : ℚ)) * coeff n F := by
    intro n
    have h1 := congrArg (coeff n) hFd
    simp only [linear, add_mul, one_mul] at h1
    rw [map_add, mul_assoc (C (m : ℚ)) X (d⁄dX ℚ F), coeff_C_mul] at h1
    rcases n with _ | n
    · rw [coeff_zero_X_mul, mul_zero, add_zero, coeff_derivative, coeff_C_mul] at h1
      simp only [Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero, mul_one] at h1 ⊢
      linarith
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, coeff_C_mul] at h1
      push_cast at h1 ⊢
      linarith
  ext n
  rcases n with _ | _ | n
  · rw [coeff_zero_eq_constantCoeff, hF0]; simp [linear]
  · have h0 := hcoeff 0
    rw [coeff_zero_eq_constantCoeff, hF0] at h0
    simp only [Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero, mul_one] at h0
    rw [h0, linear, map_add, coeff_one, if_neg (by decide), zero_add, coeff_C_mul,
        coeff_X, if_pos rfl, mul_one]
  · have hz : ∀ k : ℕ, coeff (k + 2) F = 0 := by
      intro k
      induction k with
      | zero =>
        have h1 := hcoeff 1
        norm_num at h1
        exact h1
      | succ k ih =>
        have hk := hcoeff (k + 2)
        rw [ih, mul_zero] at hk
        have hne : ((k + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hk).resolve_left hne
    have hzn := hz n
    rw [show n + 2 = (n + 1) + 1 from rfl] at hzn ⊢
    rw [hzn, linear, map_add, coeff_one, if_neg (by omega), zero_add, coeff_C_mul,
        coeff_X, if_neg (by omega), mul_zero]
