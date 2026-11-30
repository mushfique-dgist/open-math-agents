import OMAStatements.S_mo_20713

open OMA.S_mo_20713

private theorem polyMap_injective : Function.Injective polyMap := by
  have hS : S ≤ nonZeroDivisors R :=
    Submonoid.closure_le.mpr fun _ hp => mem_nonZeroDivisors_iff_ne_zero.mpr hp.1
  have hD : denominators ≤ nonZeroDivisors PowerSeriesRing := by
    rintro _ ⟨p, hp, rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    change (p : PowerSeriesRing) ≠ 0
    exact fun h => mem_nonZeroDivisors_iff_ne_zero.mp (hS hp)
      (MvPolynomial.coe_eq_zero_iff.mp h)
  exact (IsLocalization.injective Localized hD).comp (MvPolynomial.coe_injective (Fin 2) ℚ)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20713.main) := by
  rintro ⟨m, h⟩
  letI : Module R ModConstants := m
  have hOne : QuotientAddGroup.mk' constants 1 = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨1, (polyMap.comp MvPolynomial.C).map_one⟩
  let x : R := MvPolynomial.X 0
  have hX : QuotientAddGroup.mk' constants (polyMap x) = 0 := by
    simpa only [mul_one, hOne, smul_zero] using h x 1
  obtain ⟨q, hq⟩ := (QuotientAddGroup.eq_zero_iff (N := constants) _).mp hX
  have heq : MvPolynomial.C q = x := polyMap_injective hq
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) heq
  change MvPolynomial.coeff _ (MvPolynomial.C q) =
    MvPolynomial.coeff _ (MvPolynomial.X (0 : Fin 2) : R) at hcoeff
  rw [MvPolynomial.coeff_C_of_ne_zero (by simp), MvPolynomial.coeff_X_same] at hcoeff
  exact zero_ne_one hcoeff
