import OMAStatements.S_mo_471051

namespace OMA.S_mo_471051

open scoped InnerProductSpace
open NormedSpace

private noncomputable abbrev raw (p : Polys) (x : Sphere) : Ambient :=
  WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => (x : Ambient) j) (p i))

private theorem continuous_polyTangent (p : Polys) : Continuous (polyTangent p) := by
  have hc : Continuous (fun x : Sphere => fun j => (x : Ambient) j) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hv : Continuous (raw p) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (p i).continuous_eval.comp hc)
  exact hv.sub ((continuous_subtype_val.inner (𝕜 := ℝ) hv).smul continuous_subtype_val)

private theorem tangential_orth (x : Sphere) (v : Ambient) :
    ⟪(x : Ambient), tangential x v⟫_ℝ = 0 := by
  simp [tangential, inner_sub_right, real_inner_smul_right, norm_eq_of_mem_sphere x]

private theorem inner_tangential (x : Sphere) (w v : Ambient) (hw : ⟪(x : Ambient), w⟫_ℝ = 0) :
    ⟪w, tangential x v⟫_ℝ = ⟪w, v⟫_ℝ := by
  have wh : ⟪w, (x : Ambient)⟫_ℝ = 0 := (real_inner_comm (x : Ambient) w).trans hw
  simp [tangential, inner_sub_right, real_inner_smul_right, wh]

/-- Coordinate polynomials uniformly approximate a scalar function on the compact closure. -/
private theorem approx_coord {Ω : Set Sphere} (f : C(↥(closure Ω), ℝ)) :
    ∃ p : MvPolynomial (Fin 3) ℝ, ∀ x : ↥(closure Ω),
      ‖MvPolynomial.eval (fun j => (x.val : Ambient) j) p - f x‖ < 1 / 4 := by
  let : CompactSpace (↥(closure Ω)) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let c (i : Fin 3) : C(↥(closure Ω), ℝ) :=
    ⟨fun x => (x.val : Ambient) i, (EuclideanSpace.proj i).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
  let a : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] C(↥(closure Ω), ℝ) := MvPolynomial.aeval c
  have hsep : a.range.SeparatesPoints := by
    intro x y hxy
    have hi : ∃ i, c i x ≠ c i y := by
      by_contra! h
      apply hxy
      apply Subtype.ext
      apply Subtype.ext
      ext i
      exact h i
    obtain ⟨i, hi⟩ := hi
    exact ⟨_, ⟨c i, ⟨MvPolynomial.X i, MvPolynomial.aeval_X c i⟩, rfl⟩, hi⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    a.range hsep f f.continuous (1 / 4) (by norm_num)
  obtain ⟨p, hp⟩ := g.property
  refine ⟨p, fun x => ?_⟩
  have hev : a p x = MvPolynomial.eval (fun j => (x.val : Ambient) j) p :=
    MvPolynomial.comp_aeval_apply c (ContinuousMap.evalAlgHom ℝ ℝ x) p
  change a p = (g : C(↥(closure Ω), ℝ)) at hp
  rw [← hev, hp]
  exact hg x

private theorem approx_vector {Ω : Set Sphere} (F : C(↥(closure Ω), Ambient)) :
    ∃ p : Polys, ∀ x : ↥(closure Ω), ‖raw p x.val - F x‖ < 1 := by
  have coord (i : Fin 3) := approx_coord (Ω := Ω)
    (⟨fun x => F x i, (EuclideanSpace.proj i).continuous.comp F.continuous⟩ : C(_, ℝ))
  choose p hp using coord
  refine ⟨p, fun x => ?_⟩
  let d := raw p x.val - F x
  have hi (i : Fin 3) : ‖d i‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (hp i x).le
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← EuclideanSpace.norm_sq_eq d] at hs
  norm_num at hs
  change ‖d‖ < 1
  nlinarith

private theorem positive_approx {Ω : Set Sphere} (F : C(↥(closure Ω), Ambient))
    (hF : ∀ x, ⟪(x.val : Ambient), F x⟫_ℝ = 0 ∧ ‖F x‖ = 1)
    (p : Polys) (hp : ∀ x : ↥(closure Ω), ‖raw p x.val - F x‖ < 1) (x : ↥(closure Ω)) :
    0 < ⟪F x, polyTangent p x.val⟫_ℝ := by
  change 0 < ⟪F x, tangential x.val (raw p x.val)⟫_ℝ
  rw [inner_tangential _ _ _ (hF x).1]
  have h := neg_le_of_abs_le (abs_real_inner_le_norm (F x) (raw p x.val - F x))
  rw [inner_sub_right, real_inner_self_eq_norm_sq, (hF x).2] at h
  linarith [hp x]

/-- Starting with a tangent direction positively aligned on the boundary, lift the boundary
field to the affine lines of tangent vectors having inner product one with that direction. -/
private theorem extend_of_poly {Ω : Set Sphere} (G : C(↥(frontier Ω), Ambient))
    (hG : ∀ y, ⟪(y.val : Ambient), G y⟫_ℝ = 0 ∧ ‖G y‖ = 1)
    (p : Polys) (hn : ∀ x ∈ closure Ω, polyTangent p x ≠ 0)
    (hb : ∀ y : ↥(frontier Ω), 0 < ⟪G y, polyTangent p y.val⟫_ℝ) :
    ∃ F : C(↥(closure Ω), Ambient),
      (∀ x, ⟪(x.val : Ambient), F x⟫_ℝ = 0 ∧ ‖F x‖ = 1) ∧
      ∀ y, F (Set.inclusion frontier_subset_closure y) = G y := by
  let : TietzeExtension Ambient :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  let b (y : ↥(frontier Ω)) := ⟪G y, polyTangent p y.val⟫_ℝ
  have bc : Continuous b := G.continuous.inner (𝕜 := ℝ) ((continuous_polyTangent p).comp continuous_subtype_val)
  let g : C(↥(frontier Ω), Ambient) :=
    ⟨fun y => (b y)⁻¹ • G y, (bc.inv₀ (fun y => (hb y).ne')).smul G.continuous⟩
  obtain ⟨H, hH⟩ := g.exists_restrict_eq isClosed_frontier
  let q (x : ↥(closure Ω)) := polyTangent p x.val
  have qc : Continuous q := (continuous_polyTangent p).comp continuous_subtype_val
  have qorth (x : ↥(closure Ω)) : ⟪(x.val : Ambient), q x⟫_ℝ = 0 :=
    tangential_orth x.val _
  have qnz (x : ↥(closure Ω)) : ⟪q x, q x⟫_ℝ ≠ 0 :=
    (real_inner_self_pos.mpr (hn x.val x.property)).ne'
  let t (x : ↥(closure Ω)) := tangential x.val (H x.val)
  have hc := H.continuous.comp (continuous_subtype_val (p := fun x => x ∈ closure Ω))
  have xc : Continuous (fun x : ↥(closure Ω) => (x.val : Ambient)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have tc : Continuous t := hc.sub ((xc.inner (𝕜 := ℝ) hc).smul xc)
  let a (x : ↥(closure Ω)) := (1 - ⟪t x, q x⟫_ℝ) / ⟪q x, q x⟫_ℝ
  have ac : Continuous a := (continuous_const.sub (tc.inner (𝕜 := ℝ) qc)).div (qc.inner (𝕜 := ℝ) qc) qnz
  let v (x : ↥(closure Ω)) := t x + a x • q x
  have vc : Continuous v := tc.add (ac.smul qc)
  have vn (x : ↥(closure Ω)) : v x ≠ 0 := by
    have hv : ⟪v x, q x⟫_ℝ = 1 := by
      simp only [v, inner_add_left, real_inner_smul_left, a]
      rw [div_mul_cancel₀ _ (qnz x)]
      ring
    intro h
    simp [h] at hv
  refine ⟨⟨fun x => normalize (v x), (vc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (vn x))).smul vc⟩,
    fun x => ⟨?_, norm_normalize (vn x)⟩, fun y => ?_⟩
  · change ⟪(x.val : Ambient), ‖v x‖⁻¹ • (t x + a x • q x)⟫_ℝ = 0
    simp [real_inner_smul_right, inner_add_right, t, tangential_orth, qorth]
  · let z : ↥(closure Ω) := Set.inclusion frontier_subset_closure y
    have he : H y.val = (b y)⁻¹ • G y := DFunLike.congr_fun hH y
    have ht : t z = (b y)⁻¹ • G y := by
      change tangential y.val (H y.val) = _
      simp [he, tangential, real_inner_smul_right, (hG y).1]
    have htq : ⟪t z, q z⟫_ℝ = 1 := by
      rw [ht, real_inner_smul_left]
      change (b y)⁻¹ * b y = 1
      exact inv_mul_cancel₀ (hb y).ne'
    have ha : a z = 0 := by simp [a, htq]
    change normalize (t z + a z • q z) = G y
    rw [ha, zero_smul, add_zero, ht, normalize_smul_of_pos (inv_pos.mpr (hb y)),
      normalize_eq_self_of_norm_eq_one (hG y).2]

end OMA.S_mo_471051

open OMA.S_mo_471051 in
theorem OMA.solution : type_of% @OMA.S_mo_471051.main := by
  intro Ω _ _ G hG
  constructor
  · rintro ⟨F, hF, he⟩
    obtain ⟨p, hp⟩ := approx_vector F
    have h := positive_approx F hF p hp
    refine ⟨p, fun x hx hz => ?_, fun y => ?_⟩
    · have hh := h ⟨x, hx⟩
      change 0 < inner ℝ (F ⟨x, hx⟩) (polyTangent p x) at hh
      simp [hz] at hh
    · simpa only [he y] using h (Set.inclusion frontier_subset_closure y)
  · rintro ⟨p, hn, hb⟩
    exact extend_of_poly G hG p hn hb
