import OMAStatements.S_mo_209129

namespace OMA.S_mo_209129

open Polynomial IntermediateField
open scoped NumberField

/-- Eisenstein at a maximal ideal of the ring of integers gives every positive degree. -/
private theorem exists_monic_irreducible_degree (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) : ∃ p : K[X], p.Monic ∧ Irreducible p ∧ p.natDegree = m := by
  obtain ⟨P, hP0, hP⟩ := Ring.exists_maximal_of_not_isField (NumberField.RingOfIntegers.not_isField K)
  obtain ⟨a, ha, ha2⟩ := SetLike.exists_of_lt (P.pow_lt_self hP0 hP.ne_top 2 (by decide))
  let f : (𝓞 K)[X] := X ^ m + C a
  have hmon : f.Monic := monic_X_pow_add_C _ hm.ne'
  have hdeg : f.natDegree = m := natDegree_X_pow_add_C
  have hE : f.IsEisensteinAt P := by
    apply hmon.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro i hi
      rw [hdeg] at hi
      by_cases h : i = 0
      · subst i
        simpa [f, coeff_X_pow, hm.ne', Ne.symm hm.ne'] using ha
      · simp [f, coeff_X_pow, coeff_C, h, hi.ne]
    · simpa [f, coeff_X_pow, hm.ne', Ne.symm hm.ne'] using ha2
  refine ⟨f.map (algebraMap (𝓞 K) K), hmon.map _, hmon.irreducible_iff_irreducible_map_fraction_map.mp
    (hE.irreducible hP.isPrime hmon.isPrimitive (hdeg ▸ hm)), (hmon.natDegree_map _).trans hdeg⟩

private theorem ambient_degree_iff {z : ℂ} {d : ℕ} (hi : IsIntegral ℚ z) (hd : 0 < d) :
    (∃ F : IntermediateField ℚ ℂ, z ∈ F ∧ Module.finrank ℚ F = d) ↔
    (minpoly ℚ z).natDegree ∣ d := by
  let K := ℚ⟮z⟯
  have hK : Module.finrank ℚ K = (minpoly ℚ z).natDegree := adjoin.finrank hi
  constructor
  · rintro ⟨F, hzF, rfl⟩
    rw [← hK]
    exact finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr hzF)
  · rintro ⟨m, hdg⟩
    have hm : 0 < m := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hdg
      omega
    let _ : NumberField K := { to_finiteDimensional := adjoin.finiteDimensional hi }
    obtain ⟨p, hmon, hirr, hdeg⟩ := exists_monic_irreducible_degree K hm
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
      (natDegree_pos_iff_degree_pos.mp (hdeg ▸ hm)).ne'
    have hmin := minpoly.eq_of_irreducible_of_monic hirr hw hmon
    refine ⟨(K⟮w⟯).restrictScalars ℚ, ?_, ?_⟩
    · exact (K⟮w⟯).algebraMap_mem ⟨z, mem_adjoin_simple_self ℚ z⟩
    · change Module.finrank ℚ K⟮w⟯ = d
      rw [← Module.finrank_mul_finrank ℚ K K⟮w⟯, hK, adjoin.finrank (show IsIntegral K w from
        ⟨p, hmon, hw⟩), ← hmin, hdeg, ← hdg]

private theorem mem_Q_iff {n d : ℕ} {z : ℂ} (hd : 0 < d) :
    z ∈ Q n d ↔ IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ∣ d ∧
      ∀ w ∈ (minpoly ℚ z).aroots ℂ, ‖w‖ = (n : ℝ) := by
  constructor
  · rintro ⟨hi, hF, hr⟩
    exact ⟨hi, (ambient_degree_iff hi.tower_top hd).mp hF, hr⟩
  · rintro ⟨hi, hdeg, hr⟩
    exact ⟨hi, (ambient_degree_iff hi.tower_top hd).mpr hdeg, hr⟩

private theorem mem_box_of_roots {n : ℕ} {p : ℤ[X]} (hp : p.Monic)
    (hr : ∀ w ∈ p.aroots ℂ, ‖w‖ = (n : ℝ)) :
    p ∈ (coefficientBox n p.natDegree).image (Polynomial.ofFn (p.natDegree + 1)) := by
  apply Finset.mem_image.mpr
  refine ⟨Polynomial.toFn (p.natDegree + 1) p, Fintype.mem_piFinset.mpr ?_,
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_self _)⟩
  intro i
  let b := n ^ (p.natDegree - i.val) * p.natDegree.choose i.val
  have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) i.val hp (IsAlgClosed.splits _)
    (fun w hw => (hr w hw).le)
  simp only [coeff_map, eq_intCast, Complex.norm_intCast] at h
  have hb : |p.coeff i| ≤ (b : ℤ) := by exact_mod_cast h
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  apply Finset.mem_image.mpr
  refine ⟨(p.coeff i + b).toNat, Finset.mem_range.mpr ?_, ?_⟩
  · omega
  · change _ = p.coeff i
    omega

private theorem enumeration_eq (n d : ℕ) (hd : 0 < d) :
    Q n d = (enumerate n d : Set ℂ) := by
  classical
  ext z
  rw [mem_Q_iff hd]
  simp only [Finset.mem_coe, enumerate, Finset.mem_biUnion,
    Nat.mem_divisors, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨hz, hdeg, hr⟩
    let p := minpoly ℤ z
    have hp : p.Monic := minpoly.monic hz
    have hm : minpoly ℚ z = p.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
    rw [hm, hp.natDegree_map] at hdeg
    rw [hm, aroots_map] at hr
    refine ⟨p.natDegree, ⟨hdeg, hd.ne'⟩, p,
      ⟨mem_box_of_roots hp hr, hp, rfl, ?_, hr⟩, ?_⟩
    · rw [← hm]
      exact minpoly.irreducible (hz.tower_top (A := ℚ))
    · exact mem_aroots.mpr ⟨hp.ne_zero, minpoly.aeval ℤ z⟩
  · rintro ⟨k, ⟨hk, -⟩, p, ⟨-, hp, hdg, hi, hr⟩, hz⟩
    have he := (mem_aroots.mp hz).2
    have hm : p.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
      minpoly.eq_of_irreducible_of_monic hi (by rwa [aeval_map_algebraMap]) (hp.map _)
    rw [← hm, hp.natDegree_map, hdg, aroots_map]
    exact ⟨⟨p, hp, he⟩, hk, hr⟩

private theorem unit_classification (d : ℕ) (hdpos : 0 < d) (z : ℂ) :
    z ∈ Q 1 d ↔ ∃ m : ℕ, 0 < m ∧ m.totient ∣ d ∧ IsPrimitiveRoot z m := by
  rw [mem_Q_iff hdpos]
  constructor
  · rintro ⟨hi, hd, hr⟩
    let p := minpoly ℤ z
    have hp : p.Monic := minpoly.monic hi
    have hz : z ∈ p.aroots ℂ := mem_aroots.mpr ⟨hp.ne_zero, minpoly.aeval ℤ z⟩
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, aroots_map] at hr
    have hnorm (w : ℂ) (hw : w ∈ p.aroots ℂ) : ‖w‖ = 1 := by simpa using hr w hw
    have hM : (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hp.map _).leadingCoeff, norm_one, one_mul]
      apply Multiset.prod_eq_one
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
      simp [hnorm w hw]
    have hne : z ≠ 0 := by
      intro he
      simpa [he] using hnorm z hz
    obtain ⟨m, hm, hprim⟩ := isPrimitiveRoot_of_mahlerMeasure_eq_one hM hne hz
    rw [← cyclotomic_eq_minpoly_rat hprim hm, natDegree_cyclotomic] at hd
    exact ⟨m, hm, hd, hprim⟩
  · rintro ⟨m, hm, hd, hprim⟩
    refine ⟨hprim.isIntegral hm, ?_, ?_⟩
    · rwa [← cyclotomic_eq_minpoly_rat hprim hm, natDegree_cyclotomic]
    · intro w hw
      rw [← cyclotomic_eq_minpoly_rat hprim hm, aroots_def, map_cyclotomic,
        mem_roots (cyclotomic_ne_zero _ _), isRoot_cyclotomic_iff_charZero hm] at hw
      simpa using hw.norm'_eq_one hm.ne'

/-- For a nonreal quadratic integer, twice its real part is its integral trace. -/
private theorem integer_trace {n : ℕ} {z : ℂ} (hz : z ∈ Q n 2) :
    ∃ t : ℤ, (t : ℝ) = 2 * z.re := by
  obtain ⟨hi, hd, hr⟩ := (mem_Q_iff (by decide : 0 < 2)).mp hz
  have hq : IsIntegral ℚ z := hi.tower_top
  have hnorm := hr z (mem_aroots.mpr ⟨minpoly.ne_zero hq, minpoly.aeval ℚ z⟩)
  by_cases him : z.im = 0
  · have hre : |z.re| = n := by
      have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa only [Complex.ofReal_im] using him.symm)
      calc
        |z.re| = ‖(z.re : ℂ)‖ := by simp
        _ = n := he ▸ hnorm
    rcases le_or_gt 0 z.re with hs | hs
    · rw [abs_of_nonneg hs] at hre
      exact ⟨2 * (n : ℤ), by simp [hre]⟩
    · rw [abs_of_neg hs] at hre
      refine ⟨-(2 * (n : ℤ)), ?_⟩
      push_cast
      linarith
  · have hlo : 2 ≤ (minpoly ℚ z).natDegree := by
      apply (minpoly.two_le_natDegree_iff hq).mpr
      rintro ⟨a, rfl⟩
      exact him (by simp)
    have heq := hlo.antisymm' (Nat.le_of_dvd (by decide : 0 < 2) hd)
    let p := minpoly ℤ z
    have hp : p.Monic := minpoly.monic hi
    have hdeg : p.natDegree = 2 := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi] at heq
      exact (hp.natDegree_map _).symm.trans heq
    have hp2 : p.coeff 2 = 1 := hdeg ▸ hp.coeff_natDegree
    have he : p = C (p.coeff 0) + C (p.coeff 1) * X + X ^ 2 := by
      calc
        p = _ := p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
        _ = _ := by simp [Finset.sum_range_succ, hp2]
    have hroot : aeval z p = 0 := minpoly.aeval ℤ z
    rw [he] at hroot
    have himag := congrArg Complex.im hroot
    simp [pow_two, Complex.mul_im] at himag
    refine ⟨-p.coeff 1, ?_⟩
    push_cast
    apply (mul_left_inj' him).mp
    nlinarith only [himag]

private theorem quadratic_eq_of_trace {n : ℕ} {z : ℂ} {t : ℤ}
    (hr : ‖z‖ = (n : ℝ)) (ht : (t : ℝ) = 2 * z.re) :
    z ^ 2 - (t : ℂ) * z + (n : ℂ) ^ 2 = 0 := by
  have hs := Complex.sq_norm_sub_sq_re z
  rw [hr] at hs
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im] <;> rw [ht] <;> nlinarith only [hs]

private theorem norm_of_quadratic_eq {n : ℕ} {z : ℂ} {t : ℤ}
    (ht : |t| ≤ 2 * (n : ℤ)) (he : z ^ 2 - (t : ℂ) * z + (n : ℂ) ^ 2 = 0) :
    ‖z‖ = (n : ℝ) := by
  have hreal := congrArg Complex.re he
  have himag := congrArg Complex.im he
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hreal himag
  have hab : |(t : ℝ)| ≤ 2 * (n : ℝ) := by exact_mod_cast ht
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab
  have hprod : (2 * z.re - (t : ℝ)) * z.im = 0 := by linarith only [himag]
  have htrace : 2 * z.re = (t : ℝ) := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · rw [h] at hreal
      have hdisc := mul_nonneg (sub_nonneg.mpr hhi)
        (show 0 ≤ 2 * (n : ℝ) + (t : ℝ) by linarith)
      nlinarith only [hreal, hdisc, sq_nonneg (2 * z.re - (t : ℝ))]
  apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg n)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  rw [← htrace] at hreal
  nlinarith only [hreal]

private theorem quadratic_classification (n : ℕ) (z : ℂ) :
    z ∈ Q n 2 ↔ ∃ t : ℤ, |t| ≤ 2 * (n : ℤ) ∧ z ^ 2 - (t : ℂ) * z + (n : ℂ) ^ 2 = 0 := by
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := integer_trace hz
    have hi : IsIntegral ℚ z := hz.1.tower_top
    have hr := hz.2.2 z (mem_aroots.mpr ⟨minpoly.ne_zero hi, minpoly.aeval ℚ z⟩)
    refine ⟨t, ?_, quadratic_eq_of_trace hr ht⟩
    have h : |(t : ℝ)| ≤ 2 * (n : ℝ) := by
      rw [ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← hr]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    exact_mod_cast h
  · rintro ⟨t, ht, he⟩
    let p : ℤ[X] := C 1 * X ^ 2 + C (-t) * X + C ((n : ℤ) ^ 2)
    have hp : p.Monic := leadingCoeff_quadratic one_ne_zero
    have hdeg : p.natDegree = 2 := natDegree_quadratic one_ne_zero
    have heval (w : ℂ) : aeval w p = w ^ 2 - (t : ℂ) * w + (n : ℂ) ^ 2 := by
      simp [p, sub_eq_add_neg]
    have hz : aeval z p = 0 := (heval z).trans he
    have hi : IsIntegral ℤ z := ⟨p, hp, hz⟩
    let q := p.map (algebraMap ℤ ℚ)
    have hdvd : minpoly ℚ z ∣ q := minpoly.dvd ℚ z (by rwa [aeval_map_algebraMap])
    apply (mem_Q_iff (by decide : 0 < 2)).mpr
    refine ⟨hi, ?_, fun w hw => norm_of_quadratic_eq ht ?_⟩
    · have hle := natDegree_le_of_dvd hdvd (hp.map _).ne_zero
      have hpos := minpoly.natDegree_pos (hi.tower_top (A := ℚ))
      change _ ≤ (p.map _).natDegree at hle
      rw [hp.natDegree_map, hdeg] at hle
      interval_cases (minpoly ℚ z).natDegree <;> decide
    · have hroot := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (mem_aroots.mp hw).2
      change aeval w (p.map _) = 0 at hroot
      rwa [aeval_map_algebraMap, heval] at hroot

end OMA.S_mo_209129

open OMA.S_mo_209129 in
theorem OMA.solution : type_of% @OMA.S_mo_209129.main :=
  ⟨fun n d _ hd => enumeration_eq n d hd, fun d hd => unit_classification d hd,
    fun n _ => quadratic_classification n⟩
