import OMAStatements.S_arxiv_2609_33420

open Set MeasureTheory Metric
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_arxiv_2609_33420

namespace SegmentCounterexample

noncomputable section

private def axis (t : ℝ) : Space 2 := PiLp.single 2 0 t

private theorem axis_iso : Isometry axis := by
  intro x y
  exact PiLp.edist_single_same _ _ _ _ _

@[simp] private theorem axis_zero (t : ℝ) : axis t 0 = t := by
  simp [axis]

@[simp] private theorem axis_one (t : ℝ) : axis t 1 = 0 := by
  simp [axis]

private theorem on_axis (x : Space 2) (h : x 1 = 0) : axis (x 0) = x := by
  ext i
  fin_cases i <;> simp [h]

private def lengthMeasure (b : ℝ) : Measure ℝ := volume.restrict (Icc 0 b)

private instance (b : ℝ) : IsFiniteMeasure (lengthMeasure b) :=
  isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])

private theorem length_mono {a b : ℝ} (h : a ≤ b) : lengthMeasure a ≤ lengthMeasure b :=
  Measure.restrict_mono_set _ (Icc_subset_Icc_right h)

private theorem length_support {b : ℝ} (hb : 0 < b) :
    (lengthMeasure b).support = Icc 0 b := by
  apply Subset.antisymm
  · exact (Measure.support_restrict_subset.trans inter_subset_left).trans
      isClosed_Icc.closure_subset
  · rw [← closure_Ioo hb.ne]
    apply (Measure.isClosed_support).closure_subset_iff.mpr
    have h := Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Icc 0 b)
    simpa [interior_Icc, Measure.support_eq_univ, lengthMeasure] using h

private theorem support_map_axis (μ : Measure ℝ) :
    (μ.map axis).support = axis '' μ.support := by
  have hm := axis_iso.continuous.measurable
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed
    · exact axis_iso.isClosedEmbedding.isClosedMap _ Measure.isClosed_support
    · rw [mem_ae_iff, Measure.map_apply hm]
      · simpa [preimage_compl, preimage_image_eq _ axis_iso.injective] using μ.measure_compl_support
      · exact (axis_iso.isClosedEmbedding.isClosedMap _ Measure.isClosed_support).measurableSet.compl
  · rintro _ ⟨t, ht, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hU hOpen
    rw [Measure.map_apply hm hOpen.measurableSet]
    exact (Measure.mem_support_iff_forall _).mp ht _ ((hOpen.preimage axis_iso.continuous).mem_nhds hU)

private theorem line_reference (b : ℝ) :
    (lengthMeasure b).map axis =
      (Measure.hausdorffMeasure 1).restrict (axis '' Icc 0 b) := by
  ext U hU
  rw [Measure.map_apply axis_iso.continuous.measurable hU, lengthMeasure,
      Measure.restrict_apply (axis_iso.continuous.measurable hU), Measure.restrict_apply hU]
  rw [← hausdorffMeasure_real, ← axis_iso.hausdorffMeasure_image (Or.inl zero_le_one)]
  congr 1
  exact image_preimage_inter _ _ _

/-- Normalizing a measure comparable to length on [0,b] gives an admissible
probability on the horizontal segment. -/
private theorem on_segment {μ : Measure ℝ} [IsFiniteMeasure μ] {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hl : lengthMeasure b ≤ μ) (hu : μ ≪ lengthMeasure b) :
    let ν := (((μ univ)⁻¹ • μ).map axis)
    Admissible ν ∧ ν.support = axis '' Icc 0 b := by
  have hmass : μ univ ≠ 0 := by
    apply ne_of_gt
    exact (show 0 < lengthMeasure b univ by simpa [lengthMeasure, Real.volume_Icc] using hb).trans_le
      (hl univ)
  have hc : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  haveI : NeZero μ := ⟨fun h => hmass (by simp [h])⟩
  let ν := (((μ univ)⁻¹ • μ).map axis)
  have hs : ν.support = axis '' Icc 0 b := by
    rw [show ν.support = axis '' (((μ univ)⁻¹ • μ).support) from support_map_axis _]
    congr 1
    apply Eq.trans _ (length_support hb)
    exact Subset.antisymm ((hu.smul_left _).support_mono)
      ((Measure.absolutelyContinuous_of_le hl).smul_right hc).support_mono
  change Admissible ν ∧ _
  refine ⟨?_, hs⟩
  have hmeas := axis_iso.continuous.measurable
  have hac : ν ≪ (lengthMeasure b).map axis := (hu.smul_left _).map hmeas
  have hdom : (μ univ)⁻¹ • (lengthMeasure b).map axis ≤ ν := by
    rw [← Measure.map_smul]
    exact Measure.map_mono (by exact fun s => mul_le_mul_right (hl s) _) hmeas
  rw [line_reference] at hdom hac
  refine ⟨Measure.isProbabilityMeasure_map hmeas.aemeasurable, hs ▸ isCompact_Icc.image axis_iso.continuous,
    {MvPolynomial.X 1}, {MvPolynomial.X 0, MvPolynomial.C b - MvPolynomial.X 0}, 1, by decide,
    ?_, ?_, ?_, ?_⟩
  · have hZ : {x : Space 2 | ∀ p ∈ ({MvPolynomial.X 1} : Finset (MvPolynomial (Fin 2) ℝ)),
          MvPolynomial.eval (fun i => x i) p = 0} = axis '' univ := by
      ext x
      simp only [Finset.mem_singleton, forall_eq, MvPolynomial.eval_X, mem_setOf_eq, image_univ,
        mem_range]
      exact ⟨fun hx => ⟨x 0, on_axis x hx⟩, by rintro ⟨t, rfl⟩; simp⟩
    rw [hZ, axis_iso.dimH_image, Real.dimH_univ]
    simp
  · rw [hs]
    ext x
    simp only [mem_setOf_eq, Finset.mem_singleton, forall_eq, Finset.mem_insert, forall_eq_or_imp,
      MvPolynomial.eval_X, map_sub, MvPolynomial.eval_C]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨axis_one _, (fun i => ?_), by simpa using ht.1, by simpa using sub_nonneg.mpr ht.2⟩
      fin_cases i
      · simpa [abs_of_nonneg ht.1] using ht.2.trans hb1
      · simp
    · rintro ⟨hline, _, hx, hxb⟩
      exact ⟨x 0, ⟨hx, sub_nonneg.mp hxb⟩, on_axis x hline⟩
  · simpa only [Nat.cast_one, hs] using hac
  · refine ⟨((μ univ)⁻¹).toNNReal, ENNReal.toNNReal_pos hc (ENNReal.inv_ne_top.mpr hmass), ?_⟩
    simpa only [Nat.cast_one, hs, ENNReal.smul_def, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hmass)]
      using hdom

private def powerMoment (μ : Measure ℝ) (k : ℕ) := ∫ x, x ^ k ∂μ

private theorem moment_length {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    powerMoment (lengthMeasure b) k = b ^ (k+1) / (k+1) := by
  rw [powerMoment, lengthMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb, integral_pow]
  simp

private theorem integrable_power (b : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (lengthMeasure b) :=
  (continuous_id.pow k).integrableOn_Icc

/-- A finite positive combination of lengths on nested intervals. -/
private def mixture {m : ℕ} (r : Fin m → ℝ) (w : Fin m → ℝ≥0) : Measure ℝ :=
  ∑ i, w i • lengthMeasure (r i)

private instance {m : ℕ} (r : Fin m → ℝ) (w : Fin m → ℝ≥0) : IsFiniteMeasure (mixture r w) := by
  constructor
  simp only [mixture, Measure.finsetSum_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

private theorem mixture_ac {m : ℕ} (r : Fin m → ℝ) (w : Fin m → ℝ≥0) {b : ℝ}
    (hr : ∀ i, r i ≤ b) : mixture r w ≪ lengthMeasure b := by
  intro s hs
  simp only [mixture, Measure.finsetSum_apply, Measure.smul_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [nonpos_iff_eq_zero.mp ((length_mono (hr i) s).trans hs.le), smul_zero]

private theorem mixture_int {m : ℕ} (r : Fin m → ℝ) (w : Fin m → ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (mixture r w) :=
  integrable_finsetSum_measure.mpr fun i _ => (integrable_power _ _).smul_measure ENNReal.coe_ne_top

private theorem moment_mixture {m : ℕ} (r : Fin m → ℝ) (w : Fin m → ℝ≥0)
    (hr : ∀ i, 0 ≤ r i) (k : ℕ) :
    powerMoment (mixture r w) k = (∑ i, (w i : ℝ) * (r i)^(k+1)) / (k+1) := by
  rw [powerMoment, mixture, integral_finsetSum_measure]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_nnreal_measure]
    change (w i : ℝ) * powerMoment (lengthMeasure (r i)) k = _
    rw [moment_length (hr _)]; ring
  · exact fun i _ => (integrable_power _ _).smul_measure ENNReal.coe_ne_top

private theorem moment_add (μ ν : Measure ℝ) (k : ℕ)
    (hf : Integrable (fun x : ℝ => x ^ k) μ) (hg : Integrable (fun x : ℝ => x ^ k) ν) :
    powerMoment (μ + ν) k = powerMoment μ k + powerMoment ν k := integral_add_measure hf hg

/-- Evaluation at 1 is a signed linear combination of evaluations at small
radii, on polynomials through the specified degree. -/
private theorem extrapolate (K : ℕ) :
    ∃ (r a : Fin (K+2) → ℝ), (∀ i, 0 ≤ r i ∧ r i ≤ 1/2) ∧
      ∀ k ≤ K, ∑ i, a i * (r i)^(k+1) = 1 := by
  classical
  let D : ℝ := 2 * ((K : ℝ) + 2)
  have hD : 0 < D := by dsimp [D]; positivity
  let r (i : Fin (K+2)) : ℝ := (i.val : ℝ) / D
  have hi : Function.Injective r := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (div_left_inj' hD.ne').mp h
  refine ⟨r, fun i => (Lagrange.basis Finset.univ r i).eval 1, ?_, ?_⟩
  · intro i
    have h : (i.val : ℝ) < (K : ℝ) + 2 := by exact_mod_cast i.isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hD.le,
      (div_le_iff₀ hD).mpr (by dsimp [D]; linarith)⟩
  · intro k hk
    have hdeg : ((Polynomial.X : Polynomial ℝ) ^ (k+1)).degree <
        (Finset.univ : Finset (Fin (K+2))).card := by
      simp only [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
      exact_mod_cast (show k+1 < K+2 by omega)
    have he := congrArg (Polynomial.eval (1 : ℝ)) (Lagrange.eq_interpolate hi.injOn hdeg)
    simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm] using he.symm

private theorem matching_moments (K : ℕ) :
    ∃ μ ν : Measure (Space 2), Admissible μ ∧ Admissible ν ∧
      μ.support = axis '' Icc 0 (1/2) ∧ ν.support = axis '' Icc 0 1 ∧
      moments K μ = moments K ν := by
  classical
  obtain ⟨r, a, hr, ha⟩ := extrapolate K
  let p (i : Fin (K+2)) := (a i).toNNReal
  let q (i : Fin (K+2)) := (-a i).toNNReal
  have hpq (i) : (p i : ℝ) - (q i : ℝ) = a i := by
    simp only [p, q, Real.coe_toNNReal']
    rcases le_total 0 (a i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  let μ := lengthMeasure (1/2) + mixture r p
  let ν := lengthMeasure 1 + (lengthMeasure (1/2) + mixture r q)
  have eqmom (k : ℕ) (hk : k ≤ K) : powerMoment μ k = powerMoment ν k := by
    have hs : (∑ i, (p i : ℝ) * (r i)^(k+1)) - (∑ i, (q i : ℝ) * (r i)^(k+1)) = 1 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [← sub_mul, hpq] using (show ∑ i, a i * r i ^ (k+1) = 1 from ha k hk)
    have h1 := integrable_power (1/2) k
    have h2 := mixture_int r q k
    dsimp only [μ, ν]
    rw [moment_add _ _ _ h1 (mixture_int r p k),
      moment_add _ _ _ (integrable_power _ _) (integrable_add_measure.mpr ⟨h1, h2⟩),
      moment_add _ _ _ h1 h2, moment_length (by norm_num : (0 : ℝ) ≤ 1),
      moment_mixture _ _ (fun i => (hr i).1), moment_mixture _ _ (fun i => (hr i).1), one_pow]
    rw [sub_eq_iff_eq_add.mp hs, add_div]
    ring
  have hmass : μ univ = ν univ := by
    have h := eqmom 0 (Nat.zero_le _)
    simpa [powerMoment, Measure.real, ENNReal.toReal_eq_toReal_iff', measure_ne_top] using h
  have low := on_segment (μ := μ) (b := 1/2) (by norm_num) (by norm_num)
    (Measure.le_add_right le_rfl) (Measure.AbsolutelyContinuous.rfl.add_left (mixture_ac r p fun i => (hr i).2))
  have high := on_segment (μ := ν) (b := 1) (by norm_num) le_rfl (Measure.le_add_right le_rfl)
    (Measure.AbsolutelyContinuous.rfl.add_left
      ((Measure.absolutelyContinuous_of_le (length_mono (by norm_num : (1/2 : ℝ) ≤ 1))).add_left
      (mixture_ac r q fun i => (hr i).2.trans (by norm_num))))
  refine ⟨_, _, low.1, high.1, low.2, high.2, ?_⟩
  funext α
  simp only [moments, axis_iso.isClosedEmbedding.measurableEmbedding.integral_map,
    Fin.prod_univ_two, axis_zero, axis_one, integral_mul_const, integral_smul_measure, hmass]
  have hk : α.val 0 ≤ K := by have := α.property; rw [Fin.sum_univ_two] at this; omega
  have h := eqmom _ hk
  unfold powerMoment at h
  rw [h]

/-- No finite order allows a uniform error below one quarter: the endpoint
at 1 is half a unit from the shorter support. -/
theorem failure (K : ℕ) (recover : (Index 2 K → ℝ) → Finset (Space 2)) :
    ¬ ∀ μ : Measure (Space 2), Admissible μ →
      hausdorffEDist μ.support (recover (moments K μ) : Set (Space 2)) < ((1/4 : ℝ≥0) : ℝ≥0∞) := by
  intro h
  obtain ⟨μ, ν, hμ, hν, hS, hT, he⟩ := matching_moments K
  have hlow := h μ hμ
  have hhigh := h ν hν
  rw [hS, he, hausdorffEDist_comm] at hlow
  rw [hT] at hhigh
  have ht : axis 1 ∈ axis '' Icc 0 1 := ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
  obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt ht hhigh
  obtain ⟨_, ⟨t, hLt, rfl⟩, hyt⟩ := exists_edist_lt_of_hausdorffEDist_lt hy hlow
  have hshort := (edist_triangle (axis 1) y (axis t)).trans_lt (ENNReal.add_lt_add hxy hyt)
  rw [axis_iso.edist_eq, edist_dist, Real.dist_eq] at hshort
  have heq : ((1/4 : ℝ≥0) : ℝ≥0∞) + ((1/4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
    rw [← ENNReal.coe_add]
    apply ENNReal.coe_inj.mpr
    apply NNReal.eq
    norm_num [Real.coe_toNNReal']
  rw [heq, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hshort
  have := hLt.2
  linarith [le_abs_self (1-t)]

end

end SegmentCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_33420.main) := by
  intro h
  obtain ⟨recover, hr⟩ := h 2 1 (1/4) (by norm_num)
  exact SegmentCounterexample.failure _ recover hr
