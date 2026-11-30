import OMAStatements.S_mo_322446

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace OMA.ImaginaryFlow

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] (Φ : Flow ℝ M)

def pull (t : ℝ) : C(M, ℂ) →L[ℂ] C(M, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨Φ t, Φ.continuous_toFun t⟩

omit [CompactSpace M] in
lemma pull_cont (f : C(M, ℂ)) : Continuous (fun t ↦ pull Φ t f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp Φ.cont')

lemma pull_bound (t : ℝ) (f : C(M, ℂ)) : ‖pull Φ t f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun x ↦ f.norm_coe_le_norm (Φ t x))

omit [CompactSpace M] in
lemma pull_add (t s : ℝ) (f : C(M, ℂ)) : pull Φ t (pull Φ s f) = pull Φ (s+t) f := by
  ext x
  exact congrArg f (Φ.map_add s t x).symm

omit [CompactSpace M] in
@[simp] lemma pull_zero (f : C(M, ℂ)) : pull Φ 0 f = f := by
  ext x
  exact congrArg f (Φ.map_zero_apply x)

/-- Entire orbit maps with the real translation law, including at nonreal base points. -/
def lifts : Submodule ℂ (ℂ → C(M, ℂ)) where
  carrier := {F | Differentiable ℂ F ∧ ∀ z (t : ℝ), F (z+t) = pull Φ t (F z)}
  zero_mem' := ⟨differentiable_const _, by simp⟩
  add_mem' := by
    rintro F G ⟨hF, eF⟩ ⟨hG, eG⟩
    exact ⟨hF.add hG, fun z t ↦ by simp [eF, eG]⟩
  smul_mem' := by
    rintro c F ⟨hF, eF⟩
    exact ⟨hF.const_smul c, fun z t ↦ by simp [eF]⟩

def initial : lifts Φ →ₗ[ℂ] C(M, ℂ) where
  toFun F := F.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma initial_inj : Function.Injective (initial Φ) := by
  intro F G h
  apply Subtype.ext
  have hreal (t : ℝ) : F.val t = G.val t := by
    simpa using (F.property.2 0 t).trans
      ((congrArg (pull Φ t) h).trans (G.property.2 0 t).symm)
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [← Complex.ofReal_zero] at ⊢
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ _ ↦ by simp_all
  exact (Complex.analyticOnNhd_univ_iff_differentiable.2 F.property.1).eq_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.2 G.property.1)
    (ht.frequently (Eventually.of_forall hreal).frequently)

def shift (w : ℂ) : lifts Φ →ₗ[ℂ] lifts Φ where
  toFun F := ⟨fun z ↦ F.val (w+z), F.property.1.comp (differentiable_const w |>.add differentiable_id),
    fun z t ↦ by simpa only [← add_assoc] using F.property.2 (w+z) t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The translated Gaussian at complex time. -/
def kernel (z : ℂ) (s : ℝ) := Complex.exp (-((s : ℂ)-z)^2)

lemma kernel_zero (s : ℝ) : kernel 0 s = (Real.exp (-s^2) : ℂ) := by
  simp [kernel, Complex.ofReal_exp]

lemma kernel_deriv (z : ℂ) (s : ℝ) :
    HasDerivAt (kernel · s) (2 * ((s : ℂ)-z) * kernel z s) z := by
  have h : HasDerivAt (fun w : ℂ ↦ -((s : ℂ)-w)^2) (2*((s : ℂ)-z)) z := by
    apply (((hasDerivAt_const z (s : ℂ)).sub (hasDerivAt_id z)).pow 2).neg.congr_deriv
    change -(2 * ((s : ℂ)-z)^(2-1) * (0-1)) = _
    ring
  simpa [kernel, mul_comm] using h.cexp

lemma kernel_bound {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (s : ℝ) :
    ‖kernel z s‖ ≤ Real.exp (R^2) * Real.exp (-(1/2 : ℝ)*s^2) := by
  rw [kernel, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have hsq := sq_le_sq' (by linarith [norm_nonneg z] : -R ≤ ‖z‖) hz
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp [pow_two, Complex.mul_re]
  nlinarith [sq_nonneg (s - 2*z.re)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def smooth (g : ℝ → E) (z : ℂ) := ∫ s : ℝ, kernel z s • g s

lemma gaussian_int {g : ℝ → E} (hg : Continuous g) {B : ℝ}
    (hB : ∀ s, ‖g s‖ ≤ B) (z : ℂ) : Integrable (fun s ↦ kernel z s • g s) := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    (Real.exp (‖z‖^2))
  apply (h.mul_const B).mono'
  · exact ((by unfold kernel; fun_prop : Continuous (kernel z)).smul hg).aestronglyMeasurable
  · exact ae_of_all _ fun s ↦ (norm_smul _ _).le.trans
      (mul_le_mul (kernel_bound (le_refl ‖z‖) s) (hB s) (norm_nonneg _) (by positivity))

lemma smooth_entire {g : ℝ → E} (hg : Continuous g) {B : ℝ}
    (hB : ∀ s, ‖g s‖ ≤ B) : Differentiable ℂ (smooth g) := by
  intro z₀
  let R := ‖z₀‖ + 1
  let K := Real.exp (R^2)
  let b := fun s : ℝ ↦ Real.exp (-(1/2 : ℝ)*s^2)
  have hb : Integrable b := integrable_exp_neg_mul_sq (by norm_num)
  have hsb : Integrable (fun s : ℝ ↦ |s| * b s) := by
    simpa [b, abs_mul, abs_of_pos (Real.exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).abs
  let bound := fun s : ℝ ↦ ((|s| * b s + R * b s) * (2*K)) * B
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hbpos (s : ℝ) : 0 ≤ b s := (Real.exp_pos _).le
  have hi : Integrable bound := ((hsb.add (hb.const_mul R)).mul_const (2*K)).mul_const B
  have hloc : {z : ℂ | ‖z‖ < R} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z₀‖ < R from lt_add_one _)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z s ↦ kernel z s • g s)
      (F' := fun z s ↦ (2 * ((s : ℂ)-z) * kernel z s) • g s)
      (bound := bound) hloc _ (gaussian_int hg hB z₀) _ _ hi _).2.differentiableAt
  · exact Eventually.of_forall fun z ↦ (gaussian_int hg hB z).aestronglyMeasurable
  · apply Continuous.aestronglyMeasurable
    unfold kernel
    fun_prop
  · apply ae_of_all
    intro s z hz
    have hz' : ‖z‖ ≤ R := le_of_lt hz
    have hsz : ‖(s : ℂ)-z‖ ≤ |s| + R :=
      (norm_sub_le _ _).trans (by simpa using add_le_add_left hz' |s|)
    calc
      _ = ((2 * ‖(s : ℂ)-z‖) * ‖kernel z s‖) * ‖g s‖ := by simp [norm_smul]
      _ ≤ ((2 * (|s|+R)) * (K * b s)) * B := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsz (by norm_num))
          (kernel_bound hz' s) (norm_nonneg _) (by positivity)) (hB s) (norm_nonneg _) (by positivity)
      _ = bound s := by dsimp [bound]; ring
  · exact ae_of_all _ fun s z _ ↦ (kernel_deriv z s).smul_const (g s)

/-- Gaussian averages along a rescaled real orbit extend to complex time. -/
def gaussianLift (f : C(M, ℂ)) (a : ℝ) (ha : a ≠ 0) : lifts Φ := by
  let g := fun s : ℝ ↦ pull Φ (s/a) f
  have hg : Continuous g := (pull_cont Φ f).comp (continuous_id.div_const a)
  have hB (s) : ‖g s‖ ≤ ‖f‖ := pull_bound Φ _ _
  refine ⟨fun z ↦ smooth g (a*z), (smooth_entire hg hB).comp
    (differentiable_const (a : ℂ) |>.mul differentiable_id), ?_⟩
  intro z t
  change smooth g (a*(z+t)) = pull Φ t (smooth g (a*z))
  unfold smooth
  rw [← (pull Φ t).integral_comp_comm (gaussian_int hg hB _)]
  rw [← integral_add_right_eq_self (fun s : ℝ ↦ kernel (a*(z+t)) s • g s) (a*t)]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change kernel (a*(z+t)) (s+a*t) • g (s+a*t) = pull Φ t (kernel (a*z) s • g s)
  rw [map_smul]
  have hk : kernel (a*(z+t)) (s+a*t) = kernel (a*z) s := by
    unfold kernel
    push_cast
    ring_nf
  rw [hk]
  congr 1
  change pull Φ ((s+a*t)/a) f = pull Φ t (pull Φ (s/a) f)
  rw [pull_add, add_div, mul_div_cancel_left₀ _ ha]

lemma dense_initial : Dense ((initial Φ).range : Set C(M, ℂ)) := by
  intro f
  let mass : ℂ := (Real.sqrt Real.pi : ℝ)
  have hm : mass ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  let v := mass⁻¹ • f
  let a := fun n : ℕ ↦ (n : ℝ) + 1
  let g := fun n (s : ℝ) ↦ pull Φ (s/a n) v
  have hg (n) : Continuous (g n) := (pull_cont Φ v).comp (continuous_id.div_const _)
  have hB (n s) : ‖g n s‖ ≤ ‖v‖ := pull_bound Φ _ _
  have hnorm (s : ℝ) : ‖kernel 0 s‖ = Real.exp (-s^2) := by
    rw [kernel_zero]
    exact Complex.norm_of_nonneg (Real.exp_pos _).le
  have hconv := tendsto_integral_of_dominated_convergence
    (F := fun n s ↦ kernel 0 s • g n s) (f := fun s ↦ kernel 0 s • v)
    (fun s : ℝ ↦ Real.exp (-s^2)*‖v‖)
    (fun n ↦ (gaussian_int (hg n) (hB n) 0).aestronglyMeasurable)
    (by simpa using (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).mul_const ‖v‖)
    (fun n ↦ ae_of_all _ fun s ↦ by
      rw [norm_smul, hnorm]; exact mul_le_mul_of_nonneg_left (hB n s) (Real.exp_pos _).le)
    (ae_of_all _ fun s ↦ by
      have hzero : Tendsto (fun n ↦ s/a n) atTop (𝓝 0) := by
        simpa [a, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s
      have hlim := ((pull_cont Φ v).tendsto 0).comp hzero
      simpa [g, Function.comp_def] using hlim.const_smul (kernel 0 s))
  have heval : (∫ s : ℝ, kernel 0 s • v) = f := by
    rw [integral_smul_const]
    simp_rw [kernel_zero]
    rw [integral_complex_ofReal]
    have hgauss : (∫ s : ℝ, Real.exp (-s^2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian 1
    rw [hgauss]
    change mass • (mass⁻¹ • f) = f
    simp [smul_smul, hm]
  rw [heval] at hconv
  apply mem_closure_of_tendsto hconv
  apply Eventually.of_forall
  intro n
  refine ⟨gaussianLift Φ v (a n) (by dsimp [a]; positivity), ?_⟩
  change smooth (g n) ((a n : ℂ)*0) = _
  simp [smooth]

end OMA.ImaginaryFlow

open OMA.ImaginaryFlow in
theorem OMA.solution : type_of% @OMA.S_mo_322446.main := by
  intro M _ _ Φ
  let e := LinearEquiv.ofInjective (initial Φ) (initial_inj Φ)
  let U := fun z ↦ e.toLinearMap ∘ₗ shift Φ z ∘ₗ e.symm.toLinearMap
  refine ⟨_, dense_initial Φ, U, ?_, ?_, ?_, ?_⟩
  · intro f
    change e (shift Φ 0 (e.symm f)) = f
    rw [← e.apply_symm_apply f] at ⊢
    simp only [LinearEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    apply Subtype.ext
    funext z
    change (e.symm f).val (0+z) = _
    rw [zero_add]
  · intro z w f
    change e (shift Φ (z+w) (e.symm f)) = e (shift Φ z (e.symm (e (shift Φ w (e.symm f)))))
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    funext u
    change (e.symm f).val ((z+w)+u) = (e.symm f).val (w+(z+u))
    rw [add_comm z w, add_assoc]
  · intro f
    change Differentiable ℂ (fun z ↦ (e.symm f).val (z+0))
    simpa using (e.symm f).property.1
  · intro t f x
    have h := (e.symm f).property.2 0 t
    have h₀ : (e.symm f).val 0 = f.val :=
      LinearEquiv.ofInjective_symm_apply (initial Φ) f
    change (e.symm f).val ((t : ℂ)+0) x = _
    simpa [h₀, pull] using congrArg (fun q : C(M,ℂ) ↦ q x) h
