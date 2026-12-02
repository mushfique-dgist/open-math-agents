import OMAStatements.S_mo_164861

namespace OMA.Proof_mo_164861

open OMA.S_mo_164861
open scoped BigOperators

section Part1

private lemma eq_of_monotone_multiset_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (hmap : (Finset.univ : Finset (Fin m)).val.map f =
      (Finset.univ : Finset (Fin m)).val.map g) : f = g := by
  by_contra hne
  have hex : ∃ i : Fin m, f i ≠ g i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let S : Finset (Fin m) := Finset.univ.filter fun i => f i ≠ g i
  have hS : S.Nonempty := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i0 := S.min' hS
  have hi0_mem : i0 ∈ S := Finset.min'_mem S hS
  have hi0_ne : f i0 ≠ g i0 := (Finset.mem_filter.mp hi0_mem).2
  have hcount_le (a b : Fin m → ℝ) (hmap_ab : (Finset.univ : Finset (Fin m)).val.map a =
      (Finset.univ : Finset (Fin m)).val.map b) (x : ℝ) :
      (Finset.univ.filter fun j => a j ≤ x).card =
        (Finset.univ.filter fun j => b j ≤ x).card := by
    have h1 := congr_arg (Multiset.countP (fun y : ℝ => decide (y ≤ x))) hmap_ab
    rw [Multiset.countP_map, Multiset.countP_map] at h1
    simpa only [Finset.card_def, Multiset.countP_eq_card_filter, Finset.filter_val,
      Function.comp_def, decide_eq_true_eq] using h1
  rcases lt_or_gt_of_ne hi0_ne with hlt | hgt
  · have hc := hcount_le f g hmap (f i0)
    have hsub1 : Finset.Iic i0 ⊆ Finset.univ.filter (fun j => f j ≤ f i0) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf (Finset.mem_Iic.mp hj)⟩
    have hsub2 : Finset.univ.filter (fun j => g j ≤ f i0) ⊆ Finset.Iio i0 := by
      intro j hj
      have hgj : g j ≤ f i0 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_Iio.mpr ?_
      by_contra hle
      have hij : i0 ≤ j := not_lt.mp hle
      have : f i0 < g j := lt_of_lt_of_le hlt (hg hij)
      linarith
    have hc1 : i0.val + 1 ≤ (Finset.univ.filter (fun j => f j ≤ f i0)).card := by
      have := Finset.card_le_card hsub1
      rwa [Fin.card_Iic] at this
    have hc2 : (Finset.univ.filter (fun j => g j ≤ f i0)).card ≤ i0.val := by
      have := Finset.card_le_card hsub2
      rwa [Fin.card_Iio] at this
    omega
  · have hc := hcount_le f g hmap (g i0)
    have hsub1 : Finset.Iic i0 ⊆ Finset.univ.filter (fun j => g j ≤ g i0) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg (Finset.mem_Iic.mp hj)⟩
    have hsub2 : Finset.univ.filter (fun j => f j ≤ g i0) ⊆ Finset.Iio i0 := by
      intro j hj
      have hfj : f j ≤ g i0 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_Iio.mpr ?_
      by_contra hle
      have hij : i0 ≤ j := not_lt.mp hle
      have : g i0 < f j := lt_of_lt_of_le hgt (hf hij)
      linarith
    have hc1 : i0.val + 1 ≤ (Finset.univ.filter (fun j => g j ≤ g i0)).card := by
      have := Finset.card_le_card hsub1
      rwa [Fin.card_Iic] at this
    have hc2 : (Finset.univ.filter (fun j => f j ≤ g i0)).card ≤ i0.val := by
      have := Finset.card_le_card hsub2
      rwa [Fin.card_Iio] at this
    omega

private lemma rational_polytope_eq_convexHull {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Fin N → ℚ) (b : ι → ℚ)
    (P : Set (Fin N → ℝ))
    (hP_def : P = {x | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)})
    (hP_bdd : ∀ x ∈ P, ∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ V : Finset (Fin N → ℚ),
      P = convexHull ℝ ((fun (v : Fin N → ℚ) (i : Fin N) => (v i : ℝ)) '' (V : Set (Fin N → ℚ))) := by
  subst hP_def
  let castVec : (Fin N → ℚ) → (Fin N → ℝ) := fun v i => (v i : ℝ)
  have hconv : Convex ℝ {x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)} := by
    intro x hx y hy c d hc hd hcd k
    calc
      ∑ i : Fin N, (A k i : ℝ) * (c • x + d • y) i
          = c * (∑ i : Fin N, (A k i : ℝ) * x i) + d * (∑ i : Fin N, (A k i : ℝ) * y i) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
              Finset.mul_sum]
            refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
              (Finset.sum_congr rfl fun i _ => by ring)
      _ ≤ c * (b k : ℝ) + d * (b k : ℝ) := by
            gcongr
            · exact hx k
            · exact hy k
      _ = (b k : ℝ) := by linear_combination (b k : ℝ) * hcd
  have hclosed : IsClosed {x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)} := by
    have hset : {x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)} =
        ⋂ k : ι, {x : Fin N → ℝ | (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)} := by
      ext x; simp
    rw [hset]
    refine isClosed_iInter fun k => isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hcomp : IsCompact {x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)} := by
    refine (isCompact_univ_pi fun _ : Fin N =>
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).of_isClosed_subset hclosed ?_
    intro x hx i _
    exact hP_bdd x hx i
  let act : (Fin N → ℝ) → Finset ι := fun x =>
    Finset.univ.filter fun k => (∑ i : Fin N, (A k i : ℝ) * x i) = (b k : ℝ)
  have hker_zero : ∀ x ∈ ({x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)}).extremePoints ℝ,
      ∀ v : Fin N → ℝ, (∀ k ∈ act x, (∑ i : Fin N, (A k i : ℝ) * v i) = 0) → v = 0 := by
    intro x hx v hv
    by_contra hv0
    have hx_mem : ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ) := hx.1
    let S : Finset ℝ := insert 1
      ((Finset.univ.filter fun k => k ∉ act x).image
        fun k => ((b k : ℝ) - ∑ i : Fin N, (A k i : ℝ) * x i) /
          (|∑ i : Fin N, (A k i : ℝ) * v i| + 1))
    let ε : ℝ := S.min' (Finset.insert_nonempty _ _)
    have hε_pos : 0 < ε := by
      refine (Finset.lt_min'_iff S _).mpr fun r hr => ?_
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · norm_num
      · rcases Finset.mem_image.mp hr' with ⟨k, hk, rfl⟩
        have hlt : (∑ i : Fin N, (A k i : ℝ) * x i) < (b k : ℝ) := by
          have hle := hx_mem k
          have hne : (∑ i : Fin N, (A k i : ℝ) * x i) ≠ (b k : ℝ) := by
            intro heq
            exact (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          exact lt_of_le_of_ne hle hne
        positivity
    have h_in (s : ℝ) (hs : s = ε ∨ s = -ε) :
        ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * (x + s • v) i) ≤ (b k : ℝ) := by
      intro k
      have hsum : (∑ i : Fin N, (A k i : ℝ) * (x + s • v) i) =
          (∑ i : Fin N, (A k i : ℝ) * x i) + s * (∑ i : Fin N, (A k i : ℝ) * v i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      by_cases hk : k ∈ act x
      · have hxk : (∑ i : Fin N, (A k i : ℝ) * x i) = (b k : ℝ) := (Finset.mem_filter.mp hk).2
        rw [hxk, hv k hk, mul_zero, add_zero]
      · have hk' : k ∈ Finset.univ.filter fun k => k ∉ act x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        have hε_le : ε ≤ ((b k : ℝ) - ∑ i : Fin N, (A k i : ℝ) * x i) /
            (|∑ i : Fin N, (A k i : ℝ) * v i| + 1) :=
          Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk'))
        have habs_s : |s| = ε := by
          rcases hs with rfl | rfl <;> simp [abs_of_pos hε_pos]
        have h1 : s * (∑ i : Fin N, (A k i : ℝ) * v i) ≤
            ε * |∑ i : Fin N, (A k i : ℝ) * v i| := by
          calc s * (∑ i : Fin N, (A k i : ℝ) * v i)
              ≤ |s * (∑ i : Fin N, (A k i : ℝ) * v i)| := le_abs_self _
            _ = ε * |∑ i : Fin N, (A k i : ℝ) * v i| := by rw [abs_mul, habs_s]
        have hden : 0 < |∑ i : Fin N, (A k i : ℝ) * v i| + 1 := by positivity
        have h2 : ε * |∑ i : Fin N, (A k i : ℝ) * v i| ≤
            (b k : ℝ) - ∑ i : Fin N, (A k i : ℝ) * x i := by
          have := mul_le_mul_of_nonneg_right hε_le (abs_nonneg (∑ i : Fin N, (A k i : ℝ) * v i))
          have hsub : ((b k : ℝ) - ∑ i : Fin N, (A k i : ℝ) * x i) /
              (|∑ i : Fin N, (A k i : ℝ) * v i| + 1) *
              |∑ i : Fin N, (A k i : ℝ) * v i| ≤
              (b k : ℝ) - ∑ i : Fin N, (A k i : ℝ) * x i := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]
            have hnn : 0 ≤ (b k : ℝ) - ∑ i : Fin N, (A k i : ℝ) * x i := sub_nonneg.mpr (hx_mem k)
            nlinarith
          exact le_trans this hsub
        linarith
    have hmem_seg : x ∈ segment ℝ (x + ε • v) (x + (-ε) • v) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hext := (mem_extremePoints_iff_forall_segment.mp hx).2 (x + ε • v)
      (h_in ε (Or.inl rfl)) (x + (-ε) • v) (h_in (-ε) (Or.inr rfl)) hmem_seg
    rcases hext with h1 | h2
    · have : ε • v = 0 := by
        have := congr_arg (fun z => z - x) h1
        simpa using this
      exact hv0 ((smul_eq_zero.mp this).resolve_left hε_pos.ne')
    · have : (-ε) • v = 0 := by
        have := congr_arg (fun z => z - x) h2
        simpa using this
      exact hv0 ((smul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hε_pos.ne'))
  have hinj_act : Set.InjOn act
      (({x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)}).extremePoints ℝ) := by
    intro x hx y hy hxy
    have hdiff : y - x = 0 := hker_zero x hx (y - x) fun k hk => by
      have hxk : (∑ i : Fin N, (A k i : ℝ) * x i) = (b k : ℝ) := (Finset.mem_filter.mp hk).2
      have hyk : (∑ i : Fin N, (A k i : ℝ) * y i) = (b k : ℝ) := by
        rw [hxy] at hk
        exact (Finset.mem_filter.mp hk).2
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hxk, hyk, sub_self]
    exact (sub_eq_zero.mp hdiff).symm
  have hep_fin : (({x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)}).extremePoints ℝ).Finite :=
    Set.Finite.of_finite_image (Set.finite_univ.subset (Set.subset_univ _)) hinj_act
  have hep_rat : ∀ x ∈ ({x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)}).extremePoints ℝ,
      ∃ v : Fin N → ℚ, x = castVec v := by
    intro x hx
    let J := act x
    let T : (Fin N → ℚ) →ₗ[ℚ] (↥J → ℚ) :=
      { toFun := fun u k => ∑ i : Fin N, A k.1 i * u i
        map_add' := fun u v => by ext k; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
    let bJ : ↥J → ℚ := fun k => b k.1
    have hbJ_mem : bJ ∈ LinearMap.range T := by
      by_contra hnot
      have hq_ne : (LinearMap.range T).mkQ bJ ≠ 0 := by
        intro h0
        exact hnot ((Submodule.Quotient.mk_eq_zero (LinearMap.range T)).mp ((Submodule.mkQ_apply _ _).symm.trans h0))
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hq_ne
      let φ : (↥J → ℚ) →ₗ[ℚ] ℚ := f.comp (LinearMap.range T).mkQ
      have hφ_bJ : φ bJ ≠ 0 := hf
      have hφ_ker : ∀ u : Fin N → ℚ, φ (T u) = 0 := fun u => by
        have hz : (LinearMap.range T).mkQ (T u) = 0 :=
          (Submodule.mkQ_apply _ _).trans ((Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩)
        change f ((LinearMap.range T).mkQ (T u)) = 0
        rw [hz, map_zero]
      let c : ↥J → ℚ := fun k => φ (Pi.single k 1)
      have hφ_eq : ∀ y : ↥J → ℚ, φ y = ∑ k : ↥J, c k * y k := fun y => by
        have hy : y = ∑ k : ↥J, y k • Pi.single k (1 : ℚ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hy, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hcol (i : Fin N) : ∑ k : ↥J, (c k : ℝ) * (A k.1 i : ℝ) = 0 := by
        have hq0 := hφ_ker (Pi.single i 1)
        rw [hφ_eq] at hq0
        have hq1 : ∑ k : ↥J, c k * A k.1 i = 0 := by
          rw [← hq0]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          change _ = ∑ j : Fin N, A k.1 j * Pi.single (M := fun _ => ℚ) i 1 j
          simp [Pi.single_apply]
        exact_mod_cast hq1
      have hcontra : (∑ k : ↥J, (c k : ℝ) * (b k.1 : ℝ)) = 0 := by
        calc ∑ k : ↥J, (c k : ℝ) * (b k.1 : ℝ)
            = ∑ k : ↥J, (c k : ℝ) * (∑ i : Fin N, (A k.1 i : ℝ) * x i) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [(Finset.mem_filter.mp k.2).2]
          _ = ∑ i : Fin N, (∑ k : ↥J, (c k : ℝ) * (A k.1 i : ℝ)) * x i := by
                simp only [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by simp only [hcol, zero_mul, Finset.sum_const_zero]
      have hne0 : ((φ bJ : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hφ_bJ
      apply hne0
      rw [hφ_eq bJ]
      push_cast
      exact hcontra
    rcases hbJ_mem with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have hdiff : x - castVec v = 0 := hker_zero x hx (x - castVec v) fun k hk => by
      have hxk := (Finset.mem_filter.mp hk).2
      have hvk : (∑ i : Fin N, (A k i : ℝ) * (v i : ℝ)) = (b k : ℝ) := by
        have hkv := congr_fun hv ⟨k, hk⟩
        change ∑ i : Fin N, A k i * v i = b k at hkv
        exact_mod_cast hkv
      simp only [castVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hxk, hvk, sub_self]
    exact sub_eq_zero.mp hdiff
  let V : Finset (Fin N → ℚ) := hep_fin.toFinset.preimage castVec
    (fun a _ b _ hab => by ext i; exact Rat.cast_inj.mp (congr_fun hab i))
  refine ⟨V, ?_⟩
  have himg : castVec '' (V : Set (Fin N → ℚ)) =
      ({x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)}).extremePoints ℝ := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, V]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Set.Finite.mem_toFinset hep_fin).mp (Finset.mem_preimage.mp hv)
    · intro hx
      obtain ⟨v, rfl⟩ := hep_rat x hx
      exact ⟨v, Finset.mem_preimage.mpr ((Set.Finite.mem_toFinset hep_fin).mpr hx), rfl⟩
  rw [himg]
  have hKM := closure_convexHull_extremePoints hcomp hconv
  have hcl : IsClosed (convexHull ℝ
      (({x : Fin N → ℝ | ∀ k : ι, (∑ i : Fin N, (A k i : ℝ) * x i) ≤ (b k : ℝ)}).extremePoints ℝ)) :=
    (hep_fin.isCompact_convexHull ℝ).isClosed
  rw [hcl.closure_eq] at hKM
  exact hKM.symm

private lemma arc_symm (x y : ℝ) : arc x y = arc y x := by
  simp [arc, abs_sub_comm]

private lemma arc_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    arc x y ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have h0 : 0 ≤ |x - y| := abs_nonneg _
  have h1 : |x - y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
  constructor
  · exact le_min h0 (sub_nonneg.mpr h1)
  · by_cases h : |x - y| ≤ 1 / 2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)

private lemma distances_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    distances (x ∘ σ) = distances x := by
  unfold distances
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun ij => ij.1 < ij.2
  let swapPair (p : Fin n × Fin n) : Fin n × Fin n :=
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hmem : ∀ p ∈ pairs, swapPair p ∈ pairs := by
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have hsne : σ p.1 ≠ σ p.2 := σ.injective.ne hne
    simp only [swapPair]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hsne.symm⟩
  have hinj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, swapPair p₁ = swapPair p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp1' := (Finset.mem_filter.mp hp₁).2
    have hp2' := (Finset.mem_filter.mp hp₂).2
    simp only [swapPair] at heq
    split_ifs at heq with h1 h2
    · exact Prod.ext (σ.injective (congr_arg Prod.fst heq)) (σ.injective (congr_arg Prod.snd heq))
    · exfalso
      have e1 := σ.injective (congr_arg Prod.fst heq)
      have e2 := σ.injective (congr_arg Prod.snd heq)
      rw [e1, e2] at hp1'; exact lt_asymm hp1' hp2'
    · exfalso
      have e1 := σ.injective (congr_arg Prod.fst heq)
      have e2 := σ.injective (congr_arg Prod.snd heq)
      rw [← e1, ← e2] at hp2'; exact lt_asymm hp1' hp2'
    · exact Prod.ext (σ.injective (congr_arg Prod.snd heq)) (σ.injective (congr_arg Prod.fst heq))
  let fEmb : ↥pairs ↪ (Fin n × Fin n) :=
    ⟨fun p => swapPair p.1, fun p q h => Subtype.ext (hinj p.1 p.2 q.1 q.2 h)⟩
  have hmap_finset : pairs.attach.map fEmb = pairs := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro q hq
      rcases Finset.mem_map.mp hq with ⟨p, _, rfl⟩
      exact hmem p.1 p.2
    · rw [Finset.card_map, Finset.card_attach]
  have hmap_val : pairs.attach.val.map fEmb = pairs.val := by
    rw [← Finset.map_val, hmap_finset]
  have h1 : pairs.val.map (fun ij => arc ((x ∘ σ) ij.1) ((x ∘ σ) ij.2)) =
      pairs.attach.val.map (fun p => arc (x (fEmb p).1) (x (fEmb p).2)) := by
    have ha : pairs.val = pairs.attach.val.map Subtype.val := by
      rw [Finset.attach_val, Multiset.attach_map_val]
    conv_lhs => rw [ha, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    change arc (x (σ p.1.1)) (x (σ p.1.2)) = arc (x (swapPair p.1).1) (x (swapPair p.1).2)
    simp only [swapPair]
    split_ifs
    · rfl
    · exact arc_symm _ _
  rw [h1]
  have h2 : pairs.attach.val.map (fun p => arc (x (fEmb p).1) (x (fEmb p).2)) =
      (pairs.attach.val.map fEmb).map (fun q => arc (x q.1) (x q.2)) := by
    rw [Multiset.map_map]
    rfl
  rw [h2, hmap_val]

private lemma card_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => ij.1 < ij.2).card = n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let P_n : Finset (Fin n × Fin n) := Finset.univ.filter fun ij => ij.1 < ij.2
    let P_s : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter fun ij => ij.1 < ij.2
    let castEmb : (Fin n × Fin n) ↪ (Fin (n + 1) × Fin (n + 1)) :=
      ⟨fun p => (p.1.castSucc, p.2.castSucc),
        fun p q h => Prod.ext (Fin.castSucc_injective _ (congr_arg Prod.fst h))
          (Fin.castSucc_injective _ (congr_arg Prod.snd h))⟩
    let lastEmb : Fin n ↪ (Fin (n + 1) × Fin (n + 1)) :=
      ⟨fun i => (i.castSucc, Fin.last n),
        fun i j h => Fin.castSucc_injective _ (congr_arg Prod.fst h)⟩
    have hsplit : P_s = P_n.map castEmb ∪ Finset.univ.map lastEmb := by
      ext ⟨a, b⟩
      simp only [P_s, P_n, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, castEmb, lastEmb]
      constructor
      · intro hab
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
        · left
          have ha_lt : a < Fin.last n := lt_trans hab (Fin.castSucc_lt_last b')
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · exact ⟨(a', b'), Fin.castSucc_lt_castSucc_iff.mp hab, rfl⟩
          · exact absurd ha_lt (lt_irrefl _)
        · right
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · exact ⟨a', rfl⟩
          · exact absurd hab (lt_irrefl _)
      · rintro (⟨⟨a', b'⟩, hab', h⟩ | ⟨a', h⟩)
        · cases h; exact Fin.castSucc_lt_castSucc_iff.mpr hab'
        · cases h; exact Fin.castSucc_lt_last a'
    have hdisj : Disjoint (P_n.map castEmb) (Finset.univ.map lastEmb) := by
      rw [Finset.disjoint_left]
      rintro q h1 h2
      rcases Finset.mem_map.mp h1 with ⟨p, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨i, _, h⟩
      exact Fin.castSucc_ne_last p.2 (congr_arg Prod.snd h).symm
    change P_s.card = (n + 1).choose 2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_fin, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma part1_polyhedral_union (n : ℕ) :
    ∃ cells : Finset (Finset (Fin (n.choose 2) → ℚ)),
      spectra n = ⋃ s ∈ cells, convexHull ℝ
        ((fun (v : Fin (n.choose 2) → ℚ) (i : Fin (n.choose 2)) => (v i : ℝ)) '' (s : Set _)) := by
  let N := n.choose 2
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hcard : pairs.card = N := card_pairs n
  let e : Fin N ≃ ↥pairs := (pairs.equivFinOfCardEq hcard).symm
  let castN : (Fin N → ℚ) → (Fin N → ℝ) := fun v i => (v i : ℝ)
  let castn : (Fin n → ℚ) → (Fin n → ℝ) := fun v i => (v i : ℝ)
  -- Linear functional coefficient and constant for (L_{c, σ} y) i
  let coeffL (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (i : Fin N) (j : Fin n) : ℚ :=
    let p := (e (σ i)).1
    let sgn : ℚ := if c (e (σ i)) then 1 else -1
    (if j = p.2 then sgn else 0) - (if j = p.1 then sgn else 0)
  let constL (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℚ :=
    if c (e (σ i)) then 0 else 1
  let L_R (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) : (Fin n → ℝ) →ᵃ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y i => (constL c σ i : ℝ) + ∑ j : Fin n, (coeffL c σ i j : ℝ) * y j
      linear :=
        { toFun := fun y i => ∑ j : Fin n, (coeffL c σ i j : ℝ) * y j
          map_add' := fun u v => by
            ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u => by
            ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      map_vadd' := fun v p => by
        ext i
        simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add,
          Finset.sum_add_distrib]
        ring }
  let L_Q (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (v : Fin n → ℚ) (i : Fin N) : ℚ :=
    constL c σ i + ∑ j : Fin n, coeffL c σ i j * v j
  have hL_comm (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (v : Fin n → ℚ) :
      L_R c σ (castn v) = castN (L_Q c σ v) := by
    ext i
    simp only [L_R, AffineMap.coe_mk, castN, castn, L_Q]
    push_cast
    rfl
  have hL_eval (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (y : Fin n → ℝ) (i : Fin N) :
      L_R c σ y i =
        if c (e (σ i)) then y (e (σ i)).1.2 - y (e (σ i)).1.1
        else 1 - (y (e (σ i)).1.2 - y (e (σ i)).1.1) := by
    let p := (e (σ i)).1
    have hp_ne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp (e (σ i)).2).2
    simp only [L_R, AffineMap.coe_mk, coeffL, constL]
    by_cases hc : c (e (σ i))
    · simp only [hc, ↓reduceIte, Rat.cast_zero, zero_add]
      simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_sub, Rat.cast_one,
        Rat.cast_zero, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Rat.cast_one]
      simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_sub, Rat.cast_one, Rat.cast_neg,
        Rat.cast_zero, sub_mul, ite_mul, zero_mul, one_mul, neg_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  -- Constraint index type for polytope Q(c, σ)
  let ι := Fin n ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ ↥pairs ⊕ (Fin N × Fin N)
  let A_mat (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (k : ι) (j : Fin n) : ℚ :=
    match k with
    | Sum.inl i => if j = i then -1 else 0
    | Sum.inr (Sum.inl i) => if j = i then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl (i₁, i₂))) =>
        if i₁ ≤ i₂ then (if j = i₁ then 1 else 0) - (if j = i₂ then 1 else 0) else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
        let q := p.1
        if c p then (if j = q.2 then 1 else 0) - (if j = q.1 then 1 else 0)
        else (if j = q.1 then 1 else 0) - (if j = q.2 then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i₁, i₂)))) =>
        if i₁ ≤ i₂ then coeffL c σ i₁ j - coeffL c σ i₂ j else 0
  let b_vec (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (k : ι) : ℚ :=
    match k with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => if c p then (1 / 2 : ℚ) else -(1 / 2 : ℚ)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i₁, i₂)))) =>
        if i₁ ≤ i₂ then constL c σ i₂ - constL c σ i₁ else 0
  let Q (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) : Set (Fin n → ℝ) :=
    {y | ∀ k : ι, (∑ j : Fin n, (A_mat c σ k j : ℝ) * y j) ≤ (b_vec c σ k : ℝ)}
  have hQ_iff (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) (y : Fin n → ℝ) :
      y ∈ Q c σ ↔
        (∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) 1) ∧
        Monotone y ∧
        (∀ p : ↥pairs, if c p then y p.1.2 - y p.1.1 ≤ 1 / 2 else 1 / 2 ≤ y p.1.2 - y p.1.1) ∧
        Monotone (L_R c σ y) := by
    constructor
    · intro hy
      refine ⟨fun i => ⟨?_, ?_⟩, fun i₁ i₂ hi => ?_, fun p => ?_, fun i₁ i₂ hi => ?_⟩
      · have h := hy (Sum.inl i)
        simp only [A_mat, b_vec, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_neg, Rat.cast_one,
          Rat.cast_zero, ite_mul, zero_mul, neg_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at h
        linarith
      · have h := hy (Sum.inr (Sum.inl i))
        simp only [A_mat, b_vec, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero,
          ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        linarith
      · have h := hy (Sum.inr (Sum.inr (Sum.inl (i₁, i₂))))
        simp only [A_mat, b_vec, hi, ↓reduceIte, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ),
          Rat.cast_one, Rat.cast_zero, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ] at h
        linarith
      · have h := hy (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
        by_cases hc : c p
        · simp only [hc, ↓reduceIte, A_mat, b_vec, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ),
            Rat.cast_one, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat, sub_mul, ite_mul,
            zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte] at h ⊢
          linarith
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, A_mat, b_vec, Rat.cast_sub,
            apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_neg, Rat.cast_div,
            Rat.cast_ofNat, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h ⊢
          linarith
      · have h := hy (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i₁, i₂)))))
        simp only [A_mat, b_vec, hi, ↓reduceIte, Rat.cast_sub, sub_mul,
          Finset.sum_sub_distrib] at h
        simp only [L_R, AffineMap.coe_mk]
        linarith
    · rintro ⟨hy01, hymono, hyp, hLmono⟩ k
      rcases k with i | i | ⟨i₁, i₂⟩ | p | ⟨i₁, i₂⟩
      · simp only [A_mat, b_vec, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_neg, Rat.cast_one,
          Rat.cast_zero, ite_mul, zero_mul, neg_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        linarith [(hy01 i).1]
      · simp only [A_mat, b_vec, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero,
          ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith [(hy01 i).2]
      · by_cases hi : i₁ ≤ i₂
        · simp only [A_mat, b_vec, hi, ↓reduceIte, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ),
            Rat.cast_one, Rat.cast_zero, sub_mul, ite_mul, zero_mul, one_mul,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          linarith [hymono hi]
        · simp [A_mat, b_vec, hi]
      · have h := hyp p
        by_cases hc : c p
        · simp only [hc, ↓reduceIte, A_mat, b_vec, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ),
            Rat.cast_one, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat, sub_mul, ite_mul,
            zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte] at h ⊢
          linarith
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, A_mat, b_vec, Rat.cast_sub,
            apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_neg, Rat.cast_div,
            Rat.cast_ofNat, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h ⊢
          linarith
      · by_cases hi : i₁ ≤ i₂
        · have hle := hLmono hi
          simp only [L_R, AffineMap.coe_mk] at hle
          simp only [A_mat, b_vec, hi, ↓reduceIte, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
          linarith
        · simp [A_mat, b_vec, hi]
  have hQ_bdd (c : ↥pairs → Bool) (σ : Equiv.Perm (Fin N)) :
      ∀ y ∈ Q c σ, ∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) 1 :=
    fun y hy i => ((hQ_iff c σ y).mp hy).1 i
  have hmap_pairs (σ : Equiv.Perm (Fin N)) :
      (Finset.univ : Finset (Fin N)).val.map (fun i => (e (σ i)).1) = pairs.val := by
    let emb : Fin N ↪ (Fin n × Fin n) :=
      ⟨fun i => (e (σ i)).1, fun i j h => σ.injective (e.injective (Subtype.ext h))⟩
    have hs : (Finset.univ : Finset (Fin N)).map emb = pairs := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq
        rcases Finset.mem_map.mp hq with ⟨i, _, rfl⟩
        exact (e (σ i)).2
      · rw [Finset.card_map, Finset.card_fin, hcard]
    change (Finset.univ : Finset (Fin N)).val.map emb = pairs.val
    rw [← Finset.map_val, hs]
  have harc_of_mono (y : Fin n → ℝ) (hy : Monotone y) (c : ↥pairs → Bool)
      (hc : ∀ p : ↥pairs, if c p then y p.1.2 - y p.1.1 ≤ 1 / 2 else 1 / 2 ≤ y p.1.2 - y p.1.1)
      (p : ↥pairs) :
      arc (y p.1.1) (y p.1.2) =
        if c p then y p.1.2 - y p.1.1 else 1 - (y p.1.2 - y p.1.1) := by
    have hle : y p.1.1 ≤ y p.1.2 := hy (le_of_lt (Finset.mem_filter.mp p.2).2)
    have habs : |y p.1.1 - y p.1.2| = y p.1.2 - y p.1.1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    have hcp := hc p
    simp only [arc, habs]
    by_cases hcond : c p = true
    · simp only [hcond, ↓reduceIte] at hcp ⊢
      exact min_eq_left (by linarith)
    · have hfalse : c p = false := Bool.eq_false_iff.mpr hcond
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hcp ⊢
      exact min_eq_right (by linarith)
  have hspec_eq : spectra n = ⋃ p : (↥pairs → Bool) × Equiv.Perm (Fin N), L_R p.1 p.2 '' Q p.1 p.2 := by
    ext d
    simp only [Set.mem_iUnion, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨hd_mono, x, hx, hdist⟩
      let τx := Tuple.sort x
      let y := x ∘ τx
      have hy_mono : Monotone y := Tuple.monotone_sort x
      have hy01 : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i => hx _
      have hdist_y : distances y = distances x := distances_perm x τx
      let c : ↥pairs → Bool := fun p => decide (y p.1.2 - y p.1.1 ≤ 1 / 2)
      let f : Fin N → ℝ := fun i => arc (y (e i).1.1) (y (e i).1.2)
      let σ := Tuple.sort f
      have hf_mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
      have hf_map : (Finset.univ : Finset (Fin N)).val.map (f ∘ σ) =
          (Finset.univ : Finset (Fin N)).val.map d := by
        rw [← hdist, ← hdist_y]
        unfold distances
        change (Finset.univ : Finset (Fin N)).val.map
            ((fun q : Fin n × Fin n => arc (y q.1) (y q.2)) ∘ (fun i => (e (σ i)).1)) = _
        rw [← Multiset.map_map, hmap_pairs σ]
      have hd_eq_f : f ∘ σ = d := eq_of_monotone_multiset_eq hf_mono hd_mono hf_map
      have hc_cond : ∀ p : ↥pairs, if c p then y p.1.2 - y p.1.1 ≤ 1 / 2 else 1 / 2 ≤ y p.1.2 - y p.1.1 := by
        intro p
        by_cases h : y p.1.2 - y p.1.1 ≤ 1 / 2
        · simp only [c, decide_eq_true_eq, h, ↓reduceIte]
        · simp only [c, decide_eq_true_eq, h, ↓reduceIte]; linarith
      have hL_eq : L_R c σ y = d := by
        ext i
        rw [hL_eval, ← harc_of_mono y hy_mono c hc_cond (e (σ i))]
        exact congr_fun hd_eq_f i
      refine ⟨c, σ, y, ?_, hL_eq⟩
      exact (hQ_iff c σ y).mpr ⟨hy01, hy_mono, hc_cond, by rw [hL_eq]; exact hd_mono⟩
    · rintro ⟨c, σ, y, hyQ, rfl⟩
      rcases (hQ_iff c σ y).mp hyQ with ⟨hy01, hy_mono, hc_cond, hL_mono⟩
      refine ⟨hL_mono, y, hy01, ?_⟩
      unfold distances
      have heval : ∀ i : Fin N, arc (y (e (σ i)).1.1) (y (e (σ i)).1.2) = L_R c σ y i := fun i => by
        rw [hL_eval, harc_of_mono y hy_mono c hc_cond (e (σ i))]
      change pairs.val.map (fun q : Fin n × Fin n => arc (y q.1) (y q.2)) = _
      rw [← hmap_pairs σ, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      exact heval i
  choose V hV using fun p : (↥pairs → Bool) × Equiv.Perm (Fin N) =>
    rational_polytope_eq_convexHull (A_mat p.1 p.2) (b_vec p.1 p.2) (Q p.1 p.2) rfl (hQ_bdd p.1 p.2)
  refine ⟨Finset.univ.image fun p : (↥pairs → Bool) × Equiv.Perm (Fin N) => (V p).image (L_Q p.1 p.2), ?_⟩
  rw [hspec_eq]
  ext d
  simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
  constructor
  · rintro ⟨p, y, hyQ, rfl⟩
    refine ⟨(V p).image (L_Q p.1 p.2), ⟨p, Finset.mem_univ _, rfl⟩, ?_⟩
    have hy_mem : L_R p.1 p.2 y ∈ L_R p.1 p.2 '' convexHull ℝ (castn '' (V p : Set (Fin n → ℚ))) :=
      ⟨y, (hV p) ▸ hyQ, rfl⟩
    rw [AffineMap.image_convexHull, Set.image_image] at hy_mem
    have himg_eq : (fun v => L_R p.1 p.2 (castn v)) '' (V p : Set (Fin n → ℚ)) =
        castN '' ((↑((V p).image (L_Q p.1 p.2)) : Set (Fin N → ℚ))) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨L_Q p.1 p.2 v, ⟨v, hv, rfl⟩, (hL_comm p.1 p.2 v).symm⟩
      · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, hL_comm p.1 p.2 v⟩
    rwa [← himg_eq]
  · rintro ⟨s, ⟨p, _, rfl⟩, hd_mem⟩
    refine ⟨p, ?_⟩
    have himg_eq : (fun v => L_R p.1 p.2 (castn v)) '' (V p : Set (Fin n → ℚ)) =
        castN '' ((↑((V p).image (L_Q p.1 p.2)) : Set (Fin N → ℚ))) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨L_Q p.1 p.2 v, ⟨v, hv, rfl⟩, (hL_comm p.1 p.2 v).symm⟩
      · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, hL_comm p.1 p.2 v⟩
    rw [← himg_eq, ← Set.image_image, ← AffineMap.image_convexHull, ← hV p] at hd_mem
    exact hd_mem

end Part1

section Part2

private def idx3 (k : Fin 3) : Fin (Nat.choose 3 2) :=
  Fin.cast (by decide : 3 = Nat.choose 3 2) k

private lemma arc3_gaps_char {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    {d0 d1 d2 : ℝ} (hd01 : d0 ≤ d1) (hd12 : d1 ≤ d2)
    (hmult : ({d0, d1, d2} : Multiset ℝ) =
      {min a (1 - a), min b (1 - b), min c (1 - c)}) :
    0 ≤ d0 ∧ d0 + 2 * d1 ≤ 1 ∧ d2 = min (d0 + d1) (1 - (d0 + d1)) := by
  have hnn_min (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ min t (1 - t) := le_min ht (sub_nonneg.mpr ht1)
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hle_half (t : ℝ) : min t (1 - t) ≤ 1 / 2 := by
    by_cases h : t ≤ 1 / 2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  have hd0_mem : d0 ∈ ({d0, d1, d2} : Multiset ℝ) := by simp
  rw [hmult] at hd0_mem
  have hd0_nn : 0 ≤ d0 := by
    rcases Multiset.mem_cons.mp hd0_mem with rfl | hd0_mem
    · exact hnn_min a ha ha1
    · rcases Multiset.mem_cons.mp hd0_mem with rfl | hd0_mem
      · exact hnn_min b hb hb1
      · rw [Multiset.mem_singleton] at hd0_mem; subst hd0_mem; exact hnn_min c hc hc1
  have hd2_mem : d2 ∈ ({d0, d1, d2} : Multiset ℝ) := by simp
  rw [hmult] at hd2_mem
  have hd2_half : d2 ≤ 1 / 2 := by
    rcases Multiset.mem_cons.mp hd2_mem with rfl | hd2_mem
    · exact hle_half a
    · rcases Multiset.mem_cons.mp hd2_mem with rfl | hd2_mem
      · exact hle_half b
      · rw [Multiset.mem_singleton] at hd2_mem; subst hd2_mem; exact hle_half c
  have hsum_eq : d0 + d1 + d2 =
      min a (1 - a) + min b (1 - b) + min c (1 - c) := by
    have h := congr_arg Multiset.sum hmult
    simpa [add_assoc] using h
  by_cases ha_h : a ≤ 1 / 2 <;> by_cases hb_h : b ≤ 1 / 2 <;> by_cases hc_h : c ≤ 1 / 2
  · have hm : min a (1 - a) + min b (1 - b) + min c (1 - c) = 1 := by
      rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
      exact habc
    have hd2_eq : d2 = 1 - (d0 + d1) := by linarith
    refine ⟨hd0_nn, by linarith, ?_⟩
    rw [hd2_eq, eq_comm, min_eq_right]
    linarith
  · have hma : min a (1 - a) = a := min_eq_left (by linarith)
    have hmb : min b (1 - b) = b := min_eq_left (by linarith)
    have hmc : min c (1 - c) = 1 - c := min_eq_right (by linarith)
    rw [hma, hmb, hmc] at hmult
    have h1c : 1 - c = a + b := by linarith
    rw [h1c] at hmult
    have hmax_ge : ∀ x ∈ ({d0, d1, d2} : Multiset ℝ), x ≤ d2 := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact le_trans hd01 hd12
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hd12
        · rw [Multiset.mem_singleton] at hx; subst hx; rfl
    have hab_mem : a + b ∈ ({d0, d1, d2} : Multiset ℝ) := by rw [hmult]; simp
    have hd2_ge_ab : a + b ≤ d2 := hmax_ge _ hab_mem
    have hd2_m1 : d2 ∈ ({a, b, a + b} : Multiset ℝ) := by
      have htmp : d2 ∈ ({d0, d1, d2} : Multiset ℝ) := by simp
      rwa [hmult] at htmp
    have hd2_le_ab : d2 ≤ a + b := by
      rcases Multiset.mem_cons.mp hd2_m1 with rfl | h'
      · linarith
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · linarith
        · rw [Multiset.mem_singleton] at h''; linarith
    have hd2_eq : d2 = a + b := le_antisymm hd2_le_ab hd2_ge_ab
    have hsum_ab : d0 + d1 + d2 = 2 * (a + b) := by linarith
    have hd2_sum : d2 = d0 + d1 := by linarith
    refine ⟨hd0_nn, by linarith, ?_⟩
    rw [hd2_sum, eq_comm, min_eq_left]
    linarith
  · have hma : min a (1 - a) = a := min_eq_left (by linarith)
    have hmb : min b (1 - b) = 1 - b := min_eq_right (by linarith)
    have hmc : min c (1 - c) = c := min_eq_left (by linarith)
    rw [hma, hmb, hmc] at hmult
    have h1b : 1 - b = a + c := by linarith
    rw [h1b] at hmult
    have hmax_ge : ∀ x ∈ ({d0, d1, d2} : Multiset ℝ), x ≤ d2 := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact le_trans hd01 hd12
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hd12
        · rw [Multiset.mem_singleton] at hx; subst hx; rfl
    have hac_mem : a + c ∈ ({d0, d1, d2} : Multiset ℝ) := by rw [hmult]; simp
    have hd2_ge : a + c ≤ d2 := hmax_ge _ hac_mem
    have hd2_m2 : d2 ∈ ({a, a + c, c} : Multiset ℝ) := by
      have htmp : d2 ∈ ({d0, d1, d2} : Multiset ℝ) := by simp
      rwa [hmult] at htmp
    have hd2_le : d2 ≤ a + c := by
      rcases Multiset.mem_cons.mp hd2_m2 with rfl | h'
      · linarith
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · linarith
        · rw [Multiset.mem_singleton] at h''; linarith
    have hd2_eq : d2 = a + c := le_antisymm hd2_le hd2_ge
    have hsum_ac : d0 + d1 + d2 = 2 * (a + c) := by linarith
    have hd2_sum : d2 = d0 + d1 := by linarith
    refine ⟨hd0_nn, by linarith, ?_⟩
    rw [hd2_sum, eq_comm, min_eq_left]
    linarith
  · exfalso; linarith
  · have hma : min a (1 - a) = 1 - a := min_eq_right (by linarith)
    have hmb : min b (1 - b) = b := min_eq_left (by linarith)
    have hmc : min c (1 - c) = c := min_eq_left (by linarith)
    rw [hma, hmb, hmc] at hmult
    have h1a : 1 - a = b + c := by linarith
    rw [h1a] at hmult
    have hmax_ge : ∀ x ∈ ({d0, d1, d2} : Multiset ℝ), x ≤ d2 := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact le_trans hd01 hd12
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hd12
        · rw [Multiset.mem_singleton] at hx; subst hx; rfl
    have hbc_mem : b + c ∈ ({d0, d1, d2} : Multiset ℝ) := by rw [hmult]; simp
    have hd2_ge : b + c ≤ d2 := hmax_ge _ hbc_mem
    have hd2_m3 : d2 ∈ ({b + c, b, c} : Multiset ℝ) := by
      have htmp : d2 ∈ ({d0, d1, d2} : Multiset ℝ) := by simp
      rwa [hmult] at htmp
    have hd2_le : d2 ≤ b + c := by
      rcases Multiset.mem_cons.mp hd2_m3 with rfl | h'
      · linarith
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · linarith
        · rw [Multiset.mem_singleton] at h''; linarith
    have hd2_eq : d2 = b + c := le_antisymm hd2_le hd2_ge
    have hsum_bc : d0 + d1 + d2 = 2 * (b + c) := by linarith
    have hd2_sum : d2 = d0 + d1 := by linarith
    refine ⟨hd0_nn, by linarith, ?_⟩
    rw [hd2_sum, eq_comm, min_eq_left]
    linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

private lemma spectra3_char (d : Fin (Nat.choose 3 2) → ℝ) (hd : d ∈ spectra 3) :
    (d (idx3 0), d (idx3 1)) ∈ gapTriangle ∧
      d (idx3 2) = min (d (idx3 0) + d (idx3 1)) (1 - (d (idx3 0) + d (idx3 1))) := by
  rcases hd with ⟨hmono, x, hx, hdist⟩
  have h01 : d (idx3 0) ≤ d (idx3 1) := hmono (by decide : idx3 0 ≤ idx3 1)
  have h12 : d (idx3 1) ≤ d (idx3 2) := hmono (by decide : idx3 1 ≤ idx3 2)
  let σ := Tuple.sort x
  let y := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hy0 : 0 ≤ y 0 := (hx _).1
  have hy2 : y 2 ≤ 1 := (hx _).2
  have hy01 : y 0 ≤ y 1 := hy_mono (by decide : (0 : Fin 3) ≤ 1)
  have hy12 : y 1 ≤ y 2 := hy_mono (by decide : (1 : Fin 3) ≤ 2)
  have hdist_xy : distances y = distances x := distances_perm x σ
  have hpairs3 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun ij => ij.1 < ij.2).val =
      {(0, 1), (0, 2), (1, 2)} := by decide
  have hy_mult : distances y =
      {min (y 1 - y 0) (1 - (y 1 - y 0)),
       min (y 2 - y 1) (1 - (y 2 - y 1)),
       min (1 - (y 2 - y 0)) (1 - (1 - (y 2 - y 0)))} := by
    unfold distances
    rw [hpairs3]
    have habs01 : |y 0 - y 1| = y 1 - y 0 := by rw [abs_of_nonpos (sub_nonpos.mpr hy01)]; ring
    have habs02 : |y 0 - y 2| = y 2 - y 0 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hy01 hy12))]; ring
    have habs12 : |y 1 - y 2| = y 2 - y 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hy12)]; ring
    have h1 : arc (y 0) (y 1) = min (y 1 - y 0) (1 - (y 1 - y 0)) := by simp [arc, habs01]
    have h2 : arc (y 0) (y 2) = min (1 - (y 2 - y 0)) (1 - (1 - (y 2 - y 0))) := by
      simp only [arc, habs02]
      rw [min_comm]
      exact congr_arg₂ min (by ring) (by ring)
    have h3 : arc (y 1) (y 2) = min (y 2 - y 1) (1 - (y 2 - y 1)) := by simp [arc, habs12]
    change Multiset.map (fun ij : Fin 3 × Fin 3 => arc (y ij.1) (y ij.2))
      ((0, 1) ::ₘ (0, 2) ::ₘ {(1, 2)}) = _
    simp only [Multiset.map_cons, Multiset.map_singleton, h1, h2, h3]
    exact Multiset.cons_swap _ _ _ |> fun h =>
      (congr_arg (Multiset.cons (min (y 1 - y 0) (1 - (y 1 - y 0)))) h).symm
  have hd_mult : (Finset.univ : Finset (Fin (Nat.choose 3 2))).val.map d =
      {d (idx3 0), d (idx3 1), d (idx3 2)} := by
    have hu : (Finset.univ : Finset (Fin (Nat.choose 3 2))).val = {idx3 0, idx3 1, idx3 2} := by
      decide
    rw [hu]
    change Multiset.map d (idx3 0 ::ₘ idx3 1 ::ₘ {idx3 2}) = _
    simp [Multiset.map_cons, Multiset.map_singleton]
  have hmult : ({d (idx3 0), d (idx3 1), d (idx3 2)} : Multiset ℝ) =
      {min (y 1 - y 0) (1 - (y 1 - y 0)),
       min (y 2 - y 1) (1 - (y 2 - y 1)),
       min (1 - (y 2 - y 0)) (1 - (1 - (y 2 - y 0)))} := by
    rw [← hd_mult, ← hdist, ← hdist_xy, hy_mult]
  rcases arc3_gaps_char (sub_nonneg.mpr hy01) (sub_nonneg.mpr hy12) (by linarith) (by ring)
      h01 h12 hmult with ⟨hd0_nn, hsum_le, hd2_eq⟩
  exact ⟨⟨hd0_nn, h01, hsum_le⟩, hd2_eq⟩

private def mkSpec3 (v : ℝ × ℝ) : Fin (Nat.choose 3 2) → ℝ := fun i =>
  match i.1 with
  | 0 => v.1
  | 1 => v.2
  | _ => min (v.1 + v.2) (1 - (v.1 + v.2))

private lemma mkSpec3_mem {v : ℝ × ℝ} (hv : v ∈ gapTriangle) :
    mkSpec3 v ∈ spectra 3 := by
  rcases hv with ⟨ha, hab, hsum⟩
  let d := mkSpec3 v
  have hd0 : d (idx3 0) = v.1 := rfl
  have hd1 : d (idx3 1) = v.2 := rfl
  have hd2 : d (idx3 2) = min (v.1 + v.2) (1 - (v.1 + v.2)) := rfl
  have hd_mono : Monotone d := by
    intro i j hij
    have h12 : d (idx3 1) ≤ d (idx3 2) := le_min (by linarith) (by linarith)
    have h01 : d (idx3 0) ≤ d (idx3 1) := hab
    have h02 : d (idx3 0) ≤ d (idx3 2) := le_trans h01 h12
    have hi : i = idx3 0 ∨ i = idx3 1 ∨ i = idx3 2 := by fin_cases i <;> decide
    have hj : j = idx3 0 ∨ j = idx3 1 ∨ j = idx3 2 := by fin_cases j <;> decide
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact le_rfl | exact h01 | exact h12 | exact h02 | exact absurd hij (by decide)
  let x3 : Fin 3 → ℝ := ![0, v.1, v.1 + v.2]
  have hx0 : x3 0 = 0 := rfl
  have hx1 : x3 1 = v.1 := rfl
  have hx2 : x3 2 = v.1 + v.2 := rfl
  refine ⟨hd_mono, x3, fun i => ?_, ?_⟩
  · fin_cases i <;> simp [x3] <;> constructor <;> linarith
  · have hpairs3 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun ij => ij.1 < ij.2).val =
        {(0, 1), (0, 2), (1, 2)} := by decide
    have hu : (Finset.univ : Finset (Fin (Nat.choose 3 2))).val = {idx3 0, idx3 1, idx3 2} := by
      decide
    unfold distances
    rw [hpairs3, hu]
    have habs01 : |(0 : ℝ) - v.1| = v.1 := by rw [abs_of_nonpos (by linarith)]; ring
    have habs02 : |(0 : ℝ) - (v.1 + v.2)| = v.1 + v.2 := by rw [abs_of_nonpos (by linarith)]; ring
    have habs12 : |v.1 - (v.1 + v.2)| = v.2 := by rw [abs_of_nonpos (by linarith)]; ring
    have h1 : arc (x3 0) (x3 1) = v.1 := by
      rw [hx0, hx1]; simp only [arc, habs01]; exact min_eq_left (by linarith)
    have h2 : arc (x3 1) (x3 2) = v.2 := by
      rw [hx1, hx2]; simp only [arc, habs12]; exact min_eq_left (by linarith)
    have h3 : arc (x3 0) (x3 2) = min (v.1 + v.2) (1 - (v.1 + v.2)) := by
      rw [hx0, hx2]; simp only [arc, habs02]
    change Multiset.map (fun ij : Fin 3 × Fin 3 => arc (x3 ij.1) (x3 ij.2))
      ((0, 1) ::ₘ (0, 2) ::ₘ {(1, 2)}) =
      Multiset.map d (idx3 0 ::ₘ idx3 1 ::ₘ {idx3 2})
    simp only [Multiset.map_cons, Multiset.map_singleton, h1, h2, h3, hd0, hd1, hd2]
    exact congr_arg (Multiset.cons v.1) (Multiset.cons_swap _ _ _)

private lemma spectra3_equiv_gapTriangle : Nonempty (spectra 3 ≃ₜ gapTriangle) := by
  refine ⟨{
    toFun := fun d => ⟨(d.1 (idx3 0), d.1 (idx3 1)), (spectra3_char d.1 d.2).1⟩
    invFun := fun v => ⟨mkSpec3 v.1, mkSpec3_mem v.2⟩
    left_inv := fun d => by
      ext i
      have h2 := (spectra3_char d.1 d.2).2
      fin_cases i
      · rfl
      · rfl
      · exact h2.symm
    right_inv := fun v => by
      ext <;> rfl
    continuous_toFun := Continuous.subtype_mk
      ((continuous_apply (idx3 0)).comp continuous_subtype_val |>.prodMk
        ((continuous_apply (idx3 1)).comp continuous_subtype_val)) _
    continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_subtype_val
      · exact continuous_snd.comp continuous_subtype_val
      · exact (continuous_fst.add continuous_snd).min
          (continuous_const.sub (continuous_fst.add continuous_snd)) |>.comp continuous_subtype_val) _
  }⟩

end Part2

section Part3

private def idx4 (k : Fin 6) : Fin (Nat.choose 4 2) :=
  Fin.cast (by decide : 6 = Nat.choose 4 2) k

private def d4 (d : Fin (Nat.choose 4 2) → ℝ) (k : Fin 6) : ℝ := d (idx4 k)

private def arc1 (t : ℝ) : ℝ := min t (1 - t)

private lemma exceptional_mem_spectra4 : exceptional ∈ spectra 4 := by
  have hmono : Monotone exceptional := by
    intro i j hij
    unfold exceptional
    have : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)
    linarith
  let x0 : Fin 4 → ℝ := ![0, 1 / 12, 4 / 12, 6 / 12]
  have hx0 : x0 0 = 0 := rfl
  have hx1 : x0 1 = 1 / 12 := rfl
  have hx2 : x0 2 = 4 / 12 := rfl
  have hx3 : x0 3 = 6 / 12 := rfl
  refine ⟨hmono, x0, fun i => ?_, ?_⟩
  · fin_cases i <;> simp [x0] <;> norm_num
  · have hpairs4 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun ij => ij.1 < ij.2).val =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hu4 : (Finset.univ : Finset (Fin (Nat.choose 4 2))).val =
        {idx4 0, idx4 1, idx4 2, idx4 3, idx4 4, idx4 5} := by decide
    unfold distances
    rw [hpairs4, hu4]
    have h01 : arc (x0 0) (x0 1) = 1 / 12 := by rw [hx0, hx1]; simp [arc]; norm_num
    have h02 : arc (x0 0) (x0 2) = 4 / 12 := by rw [hx0, hx2]; simp [arc]; norm_num
    have h03 : arc (x0 0) (x0 3) = 6 / 12 := by rw [hx0, hx3]; simp [arc]; norm_num
    have h12 : arc (x0 1) (x0 2) = 3 / 12 := by rw [hx1, hx2]; simp [arc]; norm_num
    have h13 : arc (x0 1) (x0 3) = 5 / 12 := by rw [hx1, hx3]; simp [arc]; norm_num
    have h23 : arc (x0 2) (x0 3) = 2 / 12 := by rw [hx2, hx3]; simp [arc]; norm_num
    have e0 : exceptional (idx4 0) = 1 / 12 := by simp [exceptional, idx4]
    have e1 : exceptional (idx4 1) = 2 / 12 := by simp [exceptional, idx4]; norm_num
    have e2 : exceptional (idx4 2) = 3 / 12 := by simp [exceptional, idx4]; norm_num
    have e3 : exceptional (idx4 3) = 4 / 12 := by simp [exceptional, idx4]; norm_num
    have e4 : exceptional (idx4 4) = 5 / 12 := by simp [exceptional, idx4]; norm_num
    have e5 : exceptional (idx4 5) = 6 / 12 := by simp [exceptional, idx4]; norm_num
    change Multiset.map (fun ij : Fin 4 × Fin 4 => arc (x0 ij.1) (x0 ij.2))
        ((0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ {(2, 3)}) =
      Multiset.map exceptional (idx4 0 ::ₘ idx4 1 ::ₘ idx4 2 ::ₘ idx4 3 ::ₘ idx4 4 ::ₘ {idx4 5})
    simp only [Multiset.map_cons, Multiset.map_singleton, h01, h02, h03, h12, h13, h23,
      e0, e1, e2, e3, e4, e5]
    have hr : ((1 / 12 : ℝ) ::ₘ (4 / 12 : ℝ) ::ₘ (6 / 12 : ℝ) ::ₘ (3 / 12 : ℝ) ::ₘ
        (5 / 12 : ℝ) ::ₘ {(2 / 12 : ℝ)}) =
        Multiset.map (fun m : ℕ => (m : ℝ) / 12) (1 ::ₘ 4 ::ₘ 6 ::ₘ 3 ::ₘ 5 ::ₘ {2}) := by
      simp [Multiset.map_cons, Multiset.map_singleton]
    have hl : ((1 / 12 : ℝ) ::ₘ (2 / 12 : ℝ) ::ₘ (3 / 12 : ℝ) ::ₘ (4 / 12 : ℝ) ::ₘ
        (5 / 12 : ℝ) ::ₘ {(6 / 12 : ℝ)}) =
        Multiset.map (fun m : ℕ => (m : ℝ) / 12) (1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ {6}) := by
      simp [Multiset.map_cons, Multiset.map_singleton]
    rw [hr, hl]
    congr 1
    decide

private def fold12 (m : ℕ) : ℕ := min m (12 - m)

private lemma validTuple_dichotomy :
    ∀ k0 k1 k2 : Fin 12,
      1 ≤ k0.1 → 1 ≤ k1.1 → 1 ≤ k2.1 → k0.1 + k1.1 + k2.1 < 12 →
      let k3 := 12 - k0.1 - k1.1 - k2.1
      ({fold12 k0.1, fold12 k1.1, fold12 k2.1, fold12 k3,
        fold12 (k0.1 + k1.1), fold12 (k1.1 + k2.1)} : Finset ℕ) = {1, 2, 3, 4, 5, 6} →
      (({k0.1, k1.1, k2.1, k3} : Finset ℕ) = {1, 2, 3, 6} ∧
        (fold12 (k0.1 + k1.1) = 4 ↔
          (({k0.1, k1.1} : Finset ℕ) = {1, 3} ∨ ({k2.1, k3} : Finset ℕ) = {1, 3})) ∧
        (fold12 (k1.1 + k2.1) = 4 ↔
          (({k1.1, k2.1} : Finset ℕ) = {1, 3} ∨ ({k3, k0.1} : Finset ℕ) = {1, 3})) ∧
        (fold12 (k0.1 + k1.1) = 5 ↔
          (({k0.1, k1.1} : Finset ℕ) = {2, 3} ∨ ({k2.1, k3} : Finset ℕ) = {2, 3})) ∧
        (fold12 (k1.1 + k2.1) = 5 ↔
          (({k1.1, k2.1} : Finset ℕ) = {2, 3} ∨ ({k3, k0.1} : Finset ℕ) = {2, 3}))) ∨
      (({k0.1, k1.1, k2.1, k3} : Finset ℕ) = {1, 2, 4, 5} ∧
        (fold12 (k0.1 + k1.1) = 3 ↔
          (({k0.1, k1.1} : Finset ℕ) = {1, 2} ∨ ({k2.1, k3} : Finset ℕ) = {1, 2})) ∧
        (fold12 (k1.1 + k2.1) = 3 ↔
          (({k1.1, k2.1} : Finset ℕ) = {1, 2} ∨ ({k3, k0.1} : Finset ℕ) = {1, 2})) ∧
        (fold12 (k0.1 + k1.1) = 6 ↔
          (({k0.1, k1.1} : Finset ℕ) = {2, 4} ∨ ({k2.1, k3} : Finset ℕ) = {2, 4})) ∧
        (fold12 (k1.1 + k2.1) = 6 ↔
          (({k1.1, k2.1} : Finset ℕ) = {2, 4} ∨ ({k3, k0.1} : Finset ℕ) = {2, 4}))) := by
  decide

private def B1 : Set (Fin (Nat.choose 4 2) → ℝ) :=
  {d | d ∈ spectra 4 ∧ (∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| < 1 / 60) ∧
    d4 d 3 = d4 d 0 + d4 d 2 ∧ d4 d 4 = d4 d 1 + d4 d 2 ∧
    d4 d 5 = min (d4 d 0 + d4 d 1 + d4 d 2) (1 - (d4 d 0 + d4 d 1 + d4 d 2))}

private def B2 : Set (Fin (Nat.choose 4 2) → ℝ) :=
  {d | d ∈ spectra 4 ∧ (∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| < 1 / 60) ∧
    d4 d 2 = d4 d 0 + d4 d 1 ∧ d4 d 4 = 1 - d4 d 0 - d4 d 1 - d4 d 3 ∧
    d4 d 5 = min (d4 d 1 + d4 d 3) (1 - (d4 d 1 + d4 d 3))}

private lemma arc1_one_sub (u : ℝ) : arc1 (1 - u) = arc1 u := by
  simp only [arc1, sub_sub_cancel]; exact min_comm _ _

private lemma arc1_sub_le (u v : ℝ) : |arc1 u - arc1 v| ≤ |u - v| := by
  unfold arc1
  rw [abs_sub_le_iff]
  constructor
  · by_cases h : v ≤ 1 - v
    · rw [min_eq_left h]; linarith [min_le_left u (1 - u), le_abs_self (u - v)]
    · rw [min_eq_right (le_of_not_ge h)]
      linarith [min_le_right u (1 - u), neg_le_abs (u - v)]
  · by_cases h : u ≤ 1 - u
    · rw [min_eq_left h]; linarith [min_le_left v (1 - v), neg_le_abs (u - v)]
    · rw [min_eq_right (le_of_not_ge h)]
      linarith [min_le_right v (1 - v), le_abs_self (u - v)]

private lemma B_eps_orbit1
    (d : Fin (Nat.choose 4 2) → ℝ)
    (hball : ∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| < 1 / 60)
    (g : Fin 4 → ℝ) (hg_sum : g 0 + g 1 + g 2 + g 3 = 1)
    (t : Fin 6 → ℝ)
    (ht0 : t 0 = arc1 (g 0)) (ht1 : t 1 = arc1 (g 1))
    (ht2 : t 2 = arc1 (g 2)) (ht3 : t 3 = arc1 (g 3))
    (ht4 : t 4 = arc1 (g 0 + g 1)) (ht5 : t 5 = arc1 (g 1 + g 2))
    (a : Fin 6 → Fin 6) (ha_eq : ∀ j : Fin 6, t j = d4 d (a j))
    (k_nat : Fin 4 → ℕ)
    (hfold_r : ∀ r : Fin 4, fold12 (k_nat r) = (a ⟨r.1, by omega⟩).1 + 1)
    (hfold_pair : ∀ u v : Fin 4, u ≠ v → ∀ j : Fin 6, t j = arc1 (g u + g v) →
      fold12 (k_nat u + k_nat v) = (a j).1 + 1)
    (hset6 : ({fold12 (k_nat 0), fold12 (k_nat 1), fold12 (k_nat 2), fold12 (k_nat 3),
      fold12 (k_nat 0 + k_nat 1), fold12 (k_nat 1 + k_nat 2)} : Finset ℕ) = {1, 2, 3, 4, 5, 6})
    (hg_of_le5 : ∀ (r : Fin 4) (_ : k_nat r ≤ 5), g r = d4 d ⟨k_nat r - 1, by omega⟩)
    (hsum_pair_val : ∀ (u v : Fin 4) (m1 m2 : ℕ) (_ : 1 ≤ m1 ∧ m1 ≤ 5) (_ : 1 ≤ m2 ∧ m2 ≤ 5),
      m1 ≠ m2 → ({k_nat u, k_nat v} : Finset ℕ) = {m1, m2} →
      g u + g v = d4 d ⟨m1 - 1, by omega⟩ + d4 d ⟨m2 - 1, by omega⟩)
    (hk1236 : ({k_nat 0, k_nat 1, k_nat 2, k_nat 3} : Finset ℕ) = {1, 2, 3, 6})
    (h4a : fold12 (k_nat 0 + k_nat 1) = 4 ↔
      ({k_nat 0, k_nat 1} : Finset ℕ) = {1, 3} ∨ ({k_nat 2, k_nat 3} : Finset ℕ) = {1, 3})
    (h4b : fold12 (k_nat 1 + k_nat 2) = 4 ↔
      ({k_nat 1, k_nat 2} : Finset ℕ) = {1, 3} ∨ ({k_nat 3, k_nat 0} : Finset ℕ) = {1, 3})
    (h5a : fold12 (k_nat 0 + k_nat 1) = 5 ↔
      ({k_nat 0, k_nat 1} : Finset ℕ) = {2, 3} ∨ ({k_nat 2, k_nat 3} : Finset ℕ) = {2, 3})
    (h5b : fold12 (k_nat 1 + k_nat 2) = 5 ↔
      ({k_nat 1, k_nat 2} : Finset ℕ) = {2, 3} ∨ ({k_nat 3, k_nat 0} : Finset ℕ) = {2, 3}) :
    d4 d 3 = d4 d 0 + d4 d 2 ∧
    d4 d 4 = d4 d 1 + d4 d 2 ∧
    d4 d 5 = min (d4 d 0 + d4 d 1 + d4 d 2) (1 - (d4 d 0 + d4 d 1 + d4 d 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- d4 d 3 = d4 d 0 + d4 d 2
    have h4_in : 4 ∈ ({fold12 (k_nat 0 + k_nat 1), fold12 (k_nat 1 + k_nat 2)} : Finset ℕ) := by
      have hm : 4 ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [← hset6] at hm
      have hk4 : ∀ r : Fin 4, fold12 (k_nat r) ≠ 4 := by
        intro r
        have hr_mem : k_nat r ∈ ({1, 2, 3, 6} : Finset ℕ) := by
          rw [← hk1236]; fin_cases r <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
        rcases hr_mem with h | h | h | h <;> simp [fold12, h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm
      · exact absurd hm.symm (hk4 0)
      · exact absurd hm.symm (hk4 1)
      · exact absurd hm.symm (hk4 2)
      · exact absurd hm.symm (hk4 3)
      · exact Finset.mem_insert.mpr (Or.inl hm)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4_in
    rcases h4_in with h4 | h4
    · have h4' : fold12 (k_nat 0 + k_nat 1) = 4 := h4.symm
      have hpair := h4a.mp h4'
      have hsum13 : g 0 + g 1 = d4 d 0 + d4 d 2 ∨ g 2 + g 3 = d4 d 0 + d4 d 2 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 0 1 1 3 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 2 3 1 3 (by omega) (by omega) (by omega) hp
      have ha4 : a 4 = 3 := by
        have := hfold_pair 0 1 (by decide) 4 ht4
        rw [h4'] at this; ext; omega
      have hd3 : d4 d 3 = arc1 (g 0 + g 1) := by
        rw [← ht4, ha_eq 4, ha4]
      have hlt_half : d4 d 0 + d4 d 2 < 1 / 2 := by
        have hb0 := (abs_lt.mp (hball 0)).2; have hb2 := (abs_lt.mp (hball 2)).2
        norm_num at hb0 hb2; linarith only [hb0, hb2]
      rcases hsum13 with hs | hs
      · rw [hd3, hs, arc1, min_eq_left (by linarith only [hlt_half])]
      · rw [hd3, show g 0 + g 1 = 1 - (g 2 + g 3) by linarith only [hg_sum], arc1_one_sub, hs, arc1,
          min_eq_left (by linarith only [hlt_half])]
    · have h4' : fold12 (k_nat 1 + k_nat 2) = 4 := h4.symm
      have hpair := h4b.mp h4'
      have hsum13 : g 1 + g 2 = d4 d 0 + d4 d 2 ∨ g 3 + g 0 = d4 d 0 + d4 d 2 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 1 2 1 3 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 3 0 1 3 (by omega) (by omega) (by omega) hp
      have ha5 : a 5 = 3 := by
        have := hfold_pair 1 2 (by decide) 5 ht5
        rw [h4'] at this; ext; omega
      have hd3 : d4 d 3 = arc1 (g 1 + g 2) := by
        rw [← ht5, ha_eq 5, ha5]
      have hlt_half : d4 d 0 + d4 d 2 < 1 / 2 := by
        have hb0 := (abs_lt.mp (hball 0)).2; have hb2 := (abs_lt.mp (hball 2)).2
        norm_num at hb0 hb2; linarith only [hb0, hb2]
      rcases hsum13 with hs | hs
      · rw [hd3, hs, arc1, min_eq_left (by linarith only [hlt_half])]
      · rw [hd3, show g 1 + g 2 = 1 - (g 3 + g 0) by linarith only [hg_sum], arc1_one_sub, hs, arc1,
          min_eq_left (by linarith only [hlt_half])]
  · -- d4 d 4 = d4 d 1 + d4 d 2
    have h5_in : 5 ∈ ({fold12 (k_nat 0 + k_nat 1), fold12 (k_nat 1 + k_nat 2)} : Finset ℕ) := by
      have hm : 5 ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [← hset6] at hm
      have hk5 : ∀ r : Fin 4, fold12 (k_nat r) ≠ 5 := by
        intro r
        have hr_mem : k_nat r ∈ ({1, 2, 3, 6} : Finset ℕ) := by
          rw [← hk1236]; fin_cases r <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
        rcases hr_mem with h | h | h | h <;> simp [fold12, h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm
      · exact absurd hm.symm (hk5 0)
      · exact absurd hm.symm (hk5 1)
      · exact absurd hm.symm (hk5 2)
      · exact absurd hm.symm (hk5 3)
      · exact Finset.mem_insert.mpr (Or.inl hm)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_in
    rcases h5_in with h5 | h5
    · have h5' : fold12 (k_nat 0 + k_nat 1) = 5 := h5.symm
      have hpair := h5a.mp h5'
      have hsum23 : g 0 + g 1 = d4 d 1 + d4 d 2 ∨ g 2 + g 3 = d4 d 1 + d4 d 2 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 0 1 2 3 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 2 3 2 3 (by omega) (by omega) (by omega) hp
      have ha4 : a 4 = 4 := by
        have := hfold_pair 0 1 (by decide) 4 ht4
        rw [h5'] at this; ext; omega
      have hd4_eq : d4 d 4 = arc1 (g 0 + g 1) := by
        rw [← ht4, ha_eq 4, ha4]
      have hlt_half : d4 d 1 + d4 d 2 < 1 / 2 := by
        have hb1 := (abs_lt.mp (hball 1)).2; have hb2 := (abs_lt.mp (hball 2)).2
        norm_num at hb1 hb2; linarith only [hb1, hb2]
      rcases hsum23 with hs | hs
      · rw [hd4_eq, hs, arc1, min_eq_left (by linarith only [hlt_half])]
      · rw [hd4_eq, show g 0 + g 1 = 1 - (g 2 + g 3) by linarith only [hg_sum], arc1_one_sub, hs, arc1,
          min_eq_left (by linarith only [hlt_half])]
    · have h5' : fold12 (k_nat 1 + k_nat 2) = 5 := h5.symm
      have hpair := h5b.mp h5'
      have hsum23 : g 1 + g 2 = d4 d 1 + d4 d 2 ∨ g 3 + g 0 = d4 d 1 + d4 d 2 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 1 2 2 3 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 3 0 2 3 (by omega) (by omega) (by omega) hp
      have ha5 : a 5 = 4 := by
        have := hfold_pair 1 2 (by decide) 5 ht5
        rw [h5'] at this; ext; omega
      have hd4_eq : d4 d 4 = arc1 (g 1 + g 2) := by
        rw [← ht5, ha_eq 5, ha5]
      have hlt_half : d4 d 1 + d4 d 2 < 1 / 2 := by
        have hb1 := (abs_lt.mp (hball 1)).2; have hb2 := (abs_lt.mp (hball 2)).2
        norm_num at hb1 hb2; linarith only [hb1, hb2]
      rcases hsum23 with hs | hs
      · rw [hd4_eq, hs, arc1, min_eq_left (by linarith only [hlt_half])]
      · rw [hd4_eq, show g 1 + g 2 = 1 - (g 3 + g 0) by linarith only [hg_sum], arc1_one_sub, hs, arc1,
          min_eq_left (by linarith only [hlt_half])]
  · -- d4 d 5 = min (d4 d 0 + d4 d 1 + d4 d 2) (1 - (d4 d 0 + d4 d 1 + d4 d 2))
    have hex_m (m : ℕ) (hm : m ∈ ({1, 2, 3, 6} : Finset ℕ)) : ∃ r : Fin 4, k_nat r = m := by
      rw [← hk1236] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
    obtain ⟨r1, hr1⟩ := hex_m 1 (by decide)
    obtain ⟨r2, hr2⟩ := hex_m 2 (by decide)
    obtain ⟨r3, hr3⟩ := hex_m 3 (by decide)
    obtain ⟨r6, hr6⟩ := hex_m 6 (by decide)
    have hne12 : r1 ≠ r2 := fun h => by rw [h, hr2] at hr1; omega
    have hne13 : r1 ≠ r3 := fun h => by rw [h, hr3] at hr1; omega
    have hne16 : r1 ≠ r6 := fun h => by rw [h, hr6] at hr1; omega
    have hne23 : r2 ≠ r3 := fun h => by rw [h, hr3] at hr2; omega
    have hne26 : r2 ≠ r6 := fun h => by rw [h, hr6] at hr2; omega
    have hne36 : r3 ≠ r6 := fun h => by rw [h, hr6] at hr3; omega
    have hg_all : g r1 + g r2 + g r3 + g r6 = g 0 + g 1 + g 2 + g 3 := by
      let s4 : Finset (Fin 4) := {r1, r2, r3, r6}
      have hcard : s4.card = 4 := by
        simp only [s4]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne16]),
          Finset.card_insert_of_notMem (by simp [hne23, hne26]),
          Finset.card_insert_of_notMem (by simp [hne36]),
          Finset.card_singleton]
      have huniv4 : s4 = Finset.univ := Finset.eq_univ_of_card s4 (by rw [hcard, Fintype.card_fin])
      have hsum_s4 : ∑ r ∈ s4, g r = g r1 + g r2 + g r3 + g r6 := by
        simp only [s4]
        rw [Finset.sum_insert (by simp [hne12, hne13, hne16]),
          Finset.sum_insert (by simp [hne23, hne26]),
          Finset.sum_insert (by simp [hne36]),
          Finset.sum_singleton]
        ring
      have hsum_u : ∑ r : Fin 4, g r = g 0 + g 1 + g 2 + g 3 := Fin.sum_univ_four g
      rw [← hsum_s4, huniv4, hsum_u]
    have hg1 : g r1 = d4 d 0 := by
      rw [hg_of_le5 r1 (by omega)]
      exact congr_arg (d4 d) (by ext; simp [hr1])
    have hg2 : g r2 = d4 d 1 := by
      rw [hg_of_le5 r2 (by omega)]
      exact congr_arg (d4 d) (by ext; simp [hr2])
    have hg3' : g r3 = d4 d 2 := by
      rw [hg_of_le5 r3 (by omega)]
      exact congr_arg (d4 d) (by ext; simp [hr3])
    have hg6 : g r6 = 1 - (d4 d 0 + d4 d 1 + d4 d 2) := by linarith only [hg_sum, hg_all, hg1, hg2, hg3']
    have ha6 : a ⟨r6.1, by omega⟩ = 5 := by
      have := hfold_r r6
      rw [hr6] at this
      change 6 = (a ⟨r6.1, by omega⟩).1 + 1 at this
      ext; omega
    have hd5_eq : d4 d 5 = arc1 (g r6) := by
      have h0123 : r6 = 0 ∨ r6 = 1 ∨ r6 = 2 ∨ r6 = 3 := by
        simp only [Fin.ext_iff]
        change r6.1 = 0 ∨ r6.1 = 1 ∨ r6.1 = 2 ∨ r6.1 = 3
        omega
      have htr : t ⟨r6.1, by omega⟩ = arc1 (g r6) := by
        rcases h0123 with hr | hr | hr | hr <;> rw [hr]
        · exact ht0
        · exact ht1
        · exact ht2
        · exact ht3
      calc d4 d 5 = d4 d (a ⟨r6.1, by omega⟩) := by rw [ha6]
        _ = t ⟨r6.1, by omega⟩ := (ha_eq ⟨r6.1, by omega⟩).symm
        _ = arc1 (g r6) := htr
    rw [hd5_eq, hg6, arc1_one_sub]
    rfl

private lemma B_eps_orbit2
    (d : Fin (Nat.choose 4 2) → ℝ)
    (hball : ∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| < 1 / 60)
    (g : Fin 4 → ℝ) (hg_sum : g 0 + g 1 + g 2 + g 3 = 1)
    (t : Fin 6 → ℝ)
    (ht4 : t 4 = arc1 (g 0 + g 1)) (ht5 : t 5 = arc1 (g 1 + g 2))
    (a : Fin 6 → Fin 6) (ha_eq : ∀ j : Fin 6, t j = d4 d (a j))
    (k_nat : Fin 4 → ℕ)
    (hfold_pair : ∀ u v : Fin 4, u ≠ v → ∀ j : Fin 6, t j = arc1 (g u + g v) →
      fold12 (k_nat u + k_nat v) = (a j).1 + 1)
    (hset6 : ({fold12 (k_nat 0), fold12 (k_nat 1), fold12 (k_nat 2), fold12 (k_nat 3),
      fold12 (k_nat 0 + k_nat 1), fold12 (k_nat 1 + k_nat 2)} : Finset ℕ) = {1, 2, 3, 4, 5, 6})
    (hg_of_le5 : ∀ (r : Fin 4) (_ : k_nat r ≤ 5), g r = d4 d ⟨k_nat r - 1, by omega⟩)
    (hsum_pair_val : ∀ (u v : Fin 4) (m1 m2 : ℕ) (_ : 1 ≤ m1 ∧ m1 ≤ 5) (_ : 1 ≤ m2 ∧ m2 ≤ 5),
      m1 ≠ m2 → ({k_nat u, k_nat v} : Finset ℕ) = {m1, m2} →
      g u + g v = d4 d ⟨m1 - 1, by omega⟩ + d4 d ⟨m2 - 1, by omega⟩)
    (hk1245 : ({k_nat 0, k_nat 1, k_nat 2, k_nat 3} : Finset ℕ) = {1, 2, 4, 5})
    (h3a : fold12 (k_nat 0 + k_nat 1) = 3 ↔
      ({k_nat 0, k_nat 1} : Finset ℕ) = {1, 2} ∨ ({k_nat 2, k_nat 3} : Finset ℕ) = {1, 2})
    (h3b : fold12 (k_nat 1 + k_nat 2) = 3 ↔
      ({k_nat 1, k_nat 2} : Finset ℕ) = {1, 2} ∨ ({k_nat 3, k_nat 0} : Finset ℕ) = {1, 2})
    (h6a : fold12 (k_nat 0 + k_nat 1) = 6 ↔
      ({k_nat 0, k_nat 1} : Finset ℕ) = {2, 4} ∨ ({k_nat 2, k_nat 3} : Finset ℕ) = {2, 4})
    (h6b : fold12 (k_nat 1 + k_nat 2) = 6 ↔
      ({k_nat 1, k_nat 2} : Finset ℕ) = {2, 4} ∨ ({k_nat 3, k_nat 0} : Finset ℕ) = {2, 4}) :
    d4 d 2 = d4 d 0 + d4 d 1 ∧
    d4 d 4 = 1 - d4 d 0 - d4 d 1 - d4 d 3 ∧
    d4 d 5 = min (d4 d 1 + d4 d 3) (1 - (d4 d 1 + d4 d 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- d4 d 2 = d4 d 0 + d4 d 1
    have h3_in : 3 ∈ ({fold12 (k_nat 0 + k_nat 1), fold12 (k_nat 1 + k_nat 2)} : Finset ℕ) := by
      have hm : 3 ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [← hset6] at hm
      have hk3 : ∀ r : Fin 4, fold12 (k_nat r) ≠ 3 := by
        intro r
        have hr_mem : k_nat r ∈ ({1, 2, 4, 5} : Finset ℕ) := by
          rw [← hk1245]; fin_cases r <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
        rcases hr_mem with h | h | h | h <;> simp [fold12, h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm
      · exact absurd hm.symm (hk3 0)
      · exact absurd hm.symm (hk3 1)
      · exact absurd hm.symm (hk3 2)
      · exact absurd hm.symm (hk3 3)
      · exact Finset.mem_insert.mpr (Or.inl hm)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3_in
    rcases h3_in with h3 | h3
    · have h3' : fold12 (k_nat 0 + k_nat 1) = 3 := h3.symm
      have hpair := h3a.mp h3'
      have hsum12 : g 0 + g 1 = d4 d 0 + d4 d 1 ∨ g 2 + g 3 = d4 d 0 + d4 d 1 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 0 1 1 2 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 2 3 1 2 (by omega) (by omega) (by omega) hp
      have ha4 : a 4 = 2 := by
        have := hfold_pair 0 1 (by decide) 4 ht4
        rw [h3'] at this; ext; omega
      have hd2_eq : d4 d 2 = arc1 (g 0 + g 1) := by
        rw [← ht4, ha_eq 4, ha4]
      have hlt_half : d4 d 0 + d4 d 1 < 1 / 2 := by
        have hb0 := (abs_lt.mp (hball 0)).2; have hb1 := (abs_lt.mp (hball 1)).2
        norm_num at hb0 hb1; linarith only [hb0, hb1]
      rcases hsum12 with hs | hs
      · rw [hd2_eq, hs, arc1, min_eq_left (by linarith only [hlt_half])]
      · rw [hd2_eq, show g 0 + g 1 = 1 - (g 2 + g 3) by linarith only [hg_sum], arc1_one_sub, hs, arc1,
          min_eq_left (by linarith only [hlt_half])]
    · have h3' : fold12 (k_nat 1 + k_nat 2) = 3 := h3.symm
      have hpair := h3b.mp h3'
      have hsum12 : g 1 + g 2 = d4 d 0 + d4 d 1 ∨ g 3 + g 0 = d4 d 0 + d4 d 1 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 1 2 1 2 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 3 0 1 2 (by omega) (by omega) (by omega) hp
      have ha5 : a 5 = 2 := by
        have := hfold_pair 1 2 (by decide) 5 ht5
        rw [h3'] at this; ext; omega
      have hd2_eq : d4 d 2 = arc1 (g 1 + g 2) := by
        rw [← ht5, ha_eq 5, ha5]
      have hlt_half : d4 d 0 + d4 d 1 < 1 / 2 := by
        have hb0 := (abs_lt.mp (hball 0)).2; have hb1 := (abs_lt.mp (hball 1)).2
        norm_num at hb0 hb1; linarith only [hb0, hb1]
      rcases hsum12 with hs | hs
      · rw [hd2_eq, hs, arc1, min_eq_left (by linarith only [hlt_half])]
      · rw [hd2_eq, show g 1 + g 2 = 1 - (g 3 + g 0) by linarith only [hg_sum], arc1_one_sub, hs, arc1,
          min_eq_left (by linarith only [hlt_half])]
  · -- d4 d 4 = 1 - d4 d 0 - d4 d 1 - d4 d 3
    have hex_m (m : ℕ) (hm : m ∈ ({1, 2, 4, 5} : Finset ℕ)) : ∃ r : Fin 4, k_nat r = m := by
      rw [← hk1245] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
    obtain ⟨r1, hr1⟩ := hex_m 1 (by decide)
    obtain ⟨r2, hr2⟩ := hex_m 2 (by decide)
    obtain ⟨r4, hr4⟩ := hex_m 4 (by decide)
    obtain ⟨r5, hr5⟩ := hex_m 5 (by decide)
    have hne12 : r1 ≠ r2 := fun h => by rw [h, hr2] at hr1; omega
    have hne14 : r1 ≠ r4 := fun h => by rw [h, hr4] at hr1; omega
    have hne15 : r1 ≠ r5 := fun h => by rw [h, hr5] at hr1; omega
    have hne24 : r2 ≠ r4 := fun h => by rw [h, hr4] at hr2; omega
    have hne25 : r2 ≠ r5 := fun h => by rw [h, hr5] at hr2; omega
    have hne45 : r4 ≠ r5 := fun h => by rw [h, hr5] at hr4; omega
    have hg_all : g r1 + g r2 + g r4 + g r5 = g 0 + g 1 + g 2 + g 3 := by
      let s4 : Finset (Fin 4) := {r1, r2, r4, r5}
      have hcard : s4.card = 4 := by
        simp only [s4]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne14, hne15]),
          Finset.card_insert_of_notMem (by simp [hne24, hne25]),
          Finset.card_insert_of_notMem (by simp [hne45]),
          Finset.card_singleton]
      have huniv4 : s4 = Finset.univ := Finset.eq_univ_of_card s4 (by rw [hcard, Fintype.card_fin])
      have hsum_s4 : ∑ r ∈ s4, g r = g r1 + g r2 + g r4 + g r5 := by
        simp only [s4]
        rw [Finset.sum_insert (by simp [hne12, hne14, hne15]),
          Finset.sum_insert (by simp [hne24, hne25]),
          Finset.sum_insert (by simp [hne45]),
          Finset.sum_singleton]
        ring
      have hsum_u : ∑ r : Fin 4, g r = g 0 + g 1 + g 2 + g 3 := Fin.sum_univ_four g
      rw [← hsum_s4, huniv4, hsum_u]
    have hg1 : g r1 = d4 d 0 := by
      rw [hg_of_le5 r1 (by omega)]
      exact congr_arg (d4 d) (by ext; simp [hr1])
    have hg2 : g r2 = d4 d 1 := by
      rw [hg_of_le5 r2 (by omega)]
      exact congr_arg (d4 d) (by ext; simp [hr2])
    have hg4 : g r4 = d4 d 3 := by
      rw [hg_of_le5 r4 (by omega)]
      exact congr_arg (d4 d) (by ext; simp [hr4])
    have hg5 : g r5 = d4 d 4 := by
      rw [hg_of_le5 r5 (by omega)]
      exact congr_arg (d4 d) (by ext; simp [hr5])
    linarith only [hg_sum, hg_all, hg1, hg2, hg4, hg5]
  · -- d4 d 5 = min (d4 d 1 + d4 d 3) (1 - (d4 d 1 + d4 d 3))
    have h6_in : 6 ∈ ({fold12 (k_nat 0 + k_nat 1), fold12 (k_nat 1 + k_nat 2)} : Finset ℕ) := by
      have hm : 6 ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [← hset6] at hm
      have hk6 : ∀ r : Fin 4, fold12 (k_nat r) ≠ 6 := by
        intro r
        have hr_mem : k_nat r ∈ ({1, 2, 4, 5} : Finset ℕ) := by
          rw [← hk1245]; fin_cases r <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
        rcases hr_mem with h | h | h | h <;> simp [fold12, h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm | hm
      · exact absurd hm.symm (hk6 0)
      · exact absurd hm.symm (hk6 1)
      · exact absurd hm.symm (hk6 2)
      · exact absurd hm.symm (hk6 3)
      · exact Finset.mem_insert.mpr (Or.inl hm)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h6_in
    rcases h6_in with h6 | h6
    · have h6' : fold12 (k_nat 0 + k_nat 1) = 6 := h6.symm
      have hpair := h6a.mp h6'
      have hsum24 : g 0 + g 1 = d4 d 1 + d4 d 3 ∨ g 2 + g 3 = d4 d 1 + d4 d 3 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 0 1 2 4 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 2 3 2 4 (by omega) (by omega) (by omega) hp
      have ha4 : a 4 = 5 := by
        have := hfold_pair 0 1 (by decide) 4 ht4
        rw [h6'] at this; ext; omega
      have hd5_eq : d4 d 5 = arc1 (g 0 + g 1) := by
        rw [← ht4, ha_eq 4, ha4]
      rcases hsum24 with hs | hs
      · rw [hd5_eq, hs]; rfl
      · rw [hd5_eq, show g 0 + g 1 = 1 - (g 2 + g 3) by linarith only [hg_sum], arc1_one_sub, hs]; rfl
    · have h6' : fold12 (k_nat 1 + k_nat 2) = 6 := h6.symm
      have hpair := h6b.mp h6'
      have hsum24 : g 1 + g 2 = d4 d 1 + d4 d 3 ∨ g 3 + g 0 = d4 d 1 + d4 d 3 := by
        rcases hpair with hp | hp
        · left; exact hsum_pair_val 1 2 2 4 (by omega) (by omega) (by omega) hp
        · right; exact hsum_pair_val 3 0 2 4 (by omega) (by omega) (by omega) hp
      have ha5 : a 5 = 5 := by
        have := hfold_pair 1 2 (by decide) 5 ht5
        rw [h6'] at this; ext; omega
      have hd5_eq : d4 d 5 = arc1 (g 1 + g 2) := by
        rw [← ht5, ha_eq 5, ha5]
      rcases hsum24 with hs | hs
      · rw [hd5_eq, hs]; rfl
      · rw [hd5_eq, show g 1 + g 2 = 1 - (g 3 + g 0) by linarith only [hg_sum], arc1_one_sub, hs]; rfl

private lemma B_eps_char (d : Fin (Nat.choose 4 2) → ℝ) (hd : d ∈ spectra 4)
    (hball : ∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| < 1 / 60) :
    d ∈ B1 ∨ d ∈ B2 := by
  rcases hd with ⟨hd_mono, x, hx, hdist⟩
  let σ := Tuple.sort x
  let y := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hy0 : 0 ≤ y 0 := (hx _).1
  have hy3 : y 3 ≤ 1 := (hx _).2
  have hy01 : y 0 ≤ y 1 := hy_mono (by decide : (0 : Fin 4) ≤ 1)
  have hy12 : y 1 ≤ y 2 := hy_mono (by decide : (1 : Fin 4) ≤ 2)
  have hy23 : y 2 ≤ y 3 := hy_mono (by decide : (2 : Fin 4) ≤ 3)
  have hdist_xy : distances y = distances x := distances_perm x σ
  let g : Fin 4 → ℝ := ![y 1 - y 0, y 2 - y 1, y 3 - y 2, 1 - (y 3 - y 0)]
  have hg0 : g 0 = y 1 - y 0 := rfl
  have hg1 : g 1 = y 2 - y 1 := rfl
  have hg2 : g 2 = y 3 - y 2 := rfl
  have hg3 : g 3 = 1 - (y 3 - y 0) := rfl
  have hg_sum : g 0 + g 1 + g 2 + g 3 = 1 := by rw [hg0, hg1, hg2, hg3]; ring
  have hg_nn (r : Fin 4) : 0 ≤ g r := by
    fin_cases r <;> dsimp [g] <;> linarith
  have hg_le1 (r : Fin 4) : g r ≤ 1 := by
    have h0 := hg_nn 0; have h1 := hg_nn 1; have h2 := hg_nn 2; have h3 := hg_nn 3
    fin_cases r <;> dsimp [g] <;> linarith
  let t : Fin 6 → ℝ :=
    ![arc1 (g 0), arc1 (g 1), arc1 (g 2), arc1 (g 3), arc1 (g 0 + g 1), arc1 (g 1 + g 2)]
  have ht0 : t 0 = arc1 (g 0) := rfl
  have ht1 : t 1 = arc1 (g 1) := rfl
  have ht2 : t 2 = arc1 (g 2) := rfl
  have ht3 : t 3 = arc1 (g 3) := rfl
  have ht4 : t 4 = arc1 (g 0 + g 1) := rfl
  have ht5 : t 5 = arc1 (g 1 + g 2) := rfl
  have ht_map : (Finset.univ : Finset (Fin 6)).val.map t =
      (Finset.univ : Finset (Fin 6)).val.map (d4 d) := by
    have hpairs4 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun ij => ij.1 < ij.2).val =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hu4 : (Finset.univ : Finset (Fin (Nat.choose 4 2))).val =
        {idx4 0, idx4 1, idx4 2, idx4 3, idx4 4, idx4 5} := by decide
    have hu6 : (Finset.univ : Finset (Fin 6)).val = {0, 1, 2, 3, 4, 5} := by decide
    have harc01 : arc (y 0) (y 1) = t 0 := by
      have habs : |y 0 - y 1| = g 0 := by rw [abs_of_nonpos (by linarith), hg0]; ring
      simp [arc, habs, ht0, arc1]
    have harc12 : arc (y 1) (y 2) = t 1 := by
      have habs : |y 1 - y 2| = g 1 := by rw [abs_of_nonpos (by linarith), hg1]; ring
      simp [arc, habs, ht1, arc1]
    have harc23 : arc (y 2) (y 3) = t 2 := by
      have habs : |y 2 - y 3| = g 2 := by rw [abs_of_nonpos (by linarith), hg2]; ring
      simp [arc, habs, ht2, arc1]
    have harc03 : arc (y 0) (y 3) = t 3 := by
      have habs : |y 0 - y 3| = 1 - g 3 := by rw [abs_of_nonpos (by linarith), hg3]; ring
      simp [arc, habs, ht3, arc1, min_comm]
    have harc02 : arc (y 0) (y 2) = t 4 := by
      have habs : |y 0 - y 2| = g 0 + g 1 := by rw [abs_of_nonpos (by linarith), hg0, hg1]; ring
      simp [arc, habs, ht4, arc1]
    have harc13 : arc (y 1) (y 3) = t 5 := by
      have habs : |y 1 - y 3| = g 1 + g 2 := by rw [abs_of_nonpos (by linarith), hg1, hg2]; ring
      simp [arc, habs, ht5, arc1]
    have hy_eq : distances y = (Finset.univ : Finset (Fin 6)).val.map t := by
      unfold distances
      rw [hpairs4, hu6]
      change Multiset.map (fun ij : Fin 4 × Fin 4 => arc (y ij.1) (y ij.2))
          ((0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ {(2, 3)}) =
        Multiset.map t (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ {5})
      simp only [Multiset.map_cons, Multiset.map_singleton, harc01, harc02, harc03, harc12, harc13, harc23]
      -- Permute {t 0, t 4, t 3, t 1, t 5, t 2} = {t 0, t 1, t 2, t 3, t 4, t 5}
      have hidx : (0 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 5 ::ₘ {(2 : Fin 6)}) =
          (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ {(5 : Fin 6)}) := by decide
      rw [← Multiset.map_singleton t 2, ← Multiset.map_cons t 5, ← Multiset.map_cons t 1,
        ← Multiset.map_cons t 3, ← Multiset.map_cons t 4, ← Multiset.map_cons t 0]
      change Multiset.map t (0 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 5 ::ₘ {(2 : Fin 6)}) =
        Multiset.map t (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ {(5 : Fin 6)})
      rw [hidx]
    have hd_eq : (Finset.univ : Finset (Fin (Nat.choose 4 2))).val.map d =
        (Finset.univ : Finset (Fin 6)).val.map (d4 d) := by
      rw [hu4, hu6]
      change Multiset.map d (idx4 0 ::ₘ idx4 1 ::ₘ idx4 2 ::ₘ idx4 3 ::ₘ idx4 4 ::ₘ {idx4 5}) =
        Multiset.map (d4 d) (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ {5})
      simp [Multiset.map_cons, Multiset.map_singleton, d4]
    rw [← hy_eq, hdist_xy, hdist, hd_eq]
  have hex_t (j : Fin 6) : ∃ k : Fin 6, t j = d4 d k := by
    have hm : t j ∈ (Finset.univ : Finset (Fin 6)).val.map (d4 d) := by
      rw [← ht_map]
      exact Multiset.mem_map_of_mem t (Finset.mem_univ j)
    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩
    exact ⟨k, hk.symm⟩
  choose a ha_eq using hex_t
  have ha_surj : Function.Surjective a := by
    intro k
    have hm : d4 d k ∈ (Finset.univ : Finset (Fin 6)).val.map t := by
      rw [ht_map]
      exact Multiset.mem_map_of_mem (d4 d) (Finset.mem_univ k)
    rcases Multiset.mem_map.mp hm with ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    have heq : d4 d (a j) = d4 d k := (ha_eq j).symm.trans hj
    have h1 := hball (a j)
    have h2 := hball k
    have hdiff : |(((a j).1 : ℝ) + 1) / 12 - ((k.1 : ℝ) + 1) / 12| < 2 / 60 := by
      have : (((a j).1 : ℝ) + 1) / 12 - ((k.1 : ℝ) + 1) / 12 =
          (d4 d k - ((k.1 : ℝ) + 1) / 12) - (d4 d (a j) - (((a j).1 : ℝ) + 1) / 12) := by
        rw [heq]; ring
      rw [this]
      calc |(_ : ℝ) - _| ≤ |d4 d k - ((k.1 : ℝ) + 1) / 12| +
          |d4 d (a j) - (((a j).1 : ℝ) + 1) / 12| := abs_sub _ _
        _ < 1 / 60 + 1 / 60 := add_lt_add h2 h1
        _ = 2 / 60 := by norm_num
    have hnat : ((a j).1 : ℤ) - (k.1 : ℤ) = 0 := by
      have hlt : |(((a j).1 : ℤ) - (k.1 : ℤ) : ℝ)| < 1 := by
        have : (((a j).1 : ℝ) - (k.1 : ℝ)) = 12 * ((((a j).1 : ℝ) + 1) / 12 - ((k.1 : ℝ) + 1) / 12) := by
          ring
        rw [show (((a j).1 : ℤ) - (k.1 : ℤ) : ℝ) = ((a j).1 : ℝ) - (k.1 : ℝ) by push_cast; ring,
          this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        linarith
      rw [abs_lt] at hlt
      have h1' : (-1 : ℝ) < (((a j).1 : ℤ) - (k.1 : ℤ) : ℝ) := hlt.1
      have h2' : (((a j).1 : ℤ) - (k.1 : ℤ) : ℝ) < 1 := hlt.2
      exact_mod_cast (by
        have ha1 : (-1 : ℤ) < (a j).1 - k.1 := by exact_mod_cast h1'
        have ha2 : (a j).1 - (k.1 : ℤ) < 1 := by exact_mod_cast h2'
        omega : ((a j).1 : ℤ) - (k.1 : ℤ) = 0)
    ext; omega
  have ha_bij : Function.Bijective a := ⟨(Finite.injective_iff_surjective).mpr ha_surj, ha_surj⟩
  let k_nat (r : Fin 4) : ℕ :=
    if g r ≤ 1 / 2 then (a ⟨r.1, by omega⟩).1 + 1 else 12 - ((a ⟨r.1, by omega⟩).1 + 1)
  have hk_bounds (r : Fin 4) : 1 ≤ k_nat r ∧ k_nat r ≤ 11 := by
    have h1 : (a ⟨r.1, by omega⟩).1 < 6 := (a ⟨r.1, by omega⟩).2
    dsimp only [k_nat]
    split_ifs <;> omega
  have hk_approx (r : Fin 4) : |12 * g r - (k_nat r : ℝ)| < 1 / 5 := by
    have hball_r := hball (a ⟨r.1, by omega⟩)
    have hteq : t ⟨r.1, by omega⟩ = d4 d (a ⟨r.1, by omega⟩) := ha_eq _
    have harc_r : t ⟨r.1, by omega⟩ = arc1 (g r) := by
      fin_cases r <;> rfl
    rw [← hteq, harc_r] at hball_r
    dsimp only [k_nat]
    by_cases hg_half : g r ≤ 1 / 2
    · rw [if_pos hg_half]
      have harc_eq : arc1 (g r) = g r := min_eq_left (by linarith)
      rw [harc_eq] at hball_r
      have : 12 * g r - ((((a ⟨r.1, by omega⟩).1 + 1 : ℕ) : ℝ)) =
          12 * (g r - (((a ⟨r.1, by omega⟩).1 : ℝ) + 1) / 12) := by push_cast; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      linarith
    · rw [if_neg hg_half]
      have harc_eq : arc1 (g r) = 1 - g r := min_eq_right (by linarith)
      rw [harc_eq] at hball_r
      have hle11 : (a ⟨r.1, by omega⟩).1 + 1 ≤ 12 := by omega
      have hcast : ((12 - ((a ⟨r.1, by omega⟩).1 + 1) : ℕ) : ℝ) =
          12 - (((a ⟨r.1, by omega⟩).1 : ℝ) + 1) := by
        rw [Nat.cast_sub hle11]; push_cast; ring
      rw [hcast]
      have : 12 * g r - (12 - (((a ⟨r.1, by omega⟩).1 : ℝ) + 1)) =
          -12 * ((1 - g r) - (((a ⟨r.1, by omega⟩).1 : ℝ) + 1) / 12) := by ring
      rw [this, abs_mul, abs_of_neg (by norm_num : (-12 : ℝ) < 0)]
      linarith
  have hk_sum12 : k_nat 0 + k_nat 1 + k_nat 2 + k_nat 3 = 12 := by
    have hreal : |((k_nat 0 + k_nat 1 + k_nat 2 + k_nat 3 : ℕ) : ℝ) - 12| < 1 := by
      have h1 : (((k_nat 0 + k_nat 1 + k_nat 2 + k_nat 3 : ℕ) : ℝ) - 12) =
          (k_nat 0 - 12 * g 0) + (k_nat 1 - 12 * g 1) +
          (k_nat 2 - 12 * g 2) + (k_nat 3 - 12 * g 3) := by
        push_cast; linarith [hg_sum]
      rw [h1]
      calc |(_ : ℝ) + _ + _ + _|
          ≤ |k_nat 0 - 12 * g 0| + |k_nat 1 - 12 * g 1| +
            |k_nat 2 - 12 * g 2| + |k_nat 3 - 12 * g 3| := by
              have := abs_add_le (k_nat 0 - 12 * g 0 + (k_nat 1 - 12 * g 1) + (k_nat 2 - 12 * g 2))
                (k_nat 3 - 12 * g 3)
              have := abs_add_le (k_nat 0 - 12 * g 0 + (k_nat 1 - 12 * g 1)) (k_nat 2 - 12 * g 2)
              have := abs_add_le (k_nat 0 - 12 * g 0) (k_nat 1 - 12 * g 1)
              linarith
        _ = |12 * g 0 - k_nat 0| + |12 * g 1 - k_nat 1| +
            |12 * g 2 - k_nat 2| + |12 * g 3 - k_nat 3| := by
              rw [abs_sub_comm (k_nat 0 : ℝ), abs_sub_comm (k_nat 1 : ℝ),
                abs_sub_comm (k_nat 2 : ℝ), abs_sub_comm (k_nat 3 : ℝ)]
        _ < 1 / 5 + 1 / 5 + 1 / 5 + 1 / 5 := by
              linarith [hk_approx 0, hk_approx 1, hk_approx 2, hk_approx 3]
        _ < 1 := by norm_num
    rw [abs_lt] at hreal
    have hlt1 : (11 : ℤ) < (k_nat 0 + k_nat 1 + k_nat 2 + k_nat 3 : ℕ) := by
      exact_mod_cast (by linarith : (11 : ℝ) < ((k_nat 0 + k_nat 1 + k_nat 2 + k_nat 3 : ℕ) : ℝ))
    have hlt2 : ((k_nat 0 + k_nat 1 + k_nat 2 + k_nat 3 : ℕ) : ℤ) < 13 := by
      exact_mod_cast (by linarith : ((k_nat 0 + k_nat 1 + k_nat 2 + k_nat 3 : ℕ) : ℝ) < 13)
    omega
  have hk_lt12 : k_nat 0 + k_nat 1 + k_nat 2 < 12 := by
    have := (hk_bounds 3).1; omega
  let k0f : Fin 12 := ⟨k_nat 0, by have := (hk_bounds 0).2; omega⟩
  let k1f : Fin 12 := ⟨k_nat 1, by have := (hk_bounds 1).2; omega⟩
  let k2f : Fin 12 := ⟨k_nat 2, by have := (hk_bounds 2).2; omega⟩
  have hk3_eq : 12 - k0f.1 - k1f.1 - k2f.1 = k_nat 3 := by
    change 12 - k_nat 0 - k_nat 1 - k_nat 2 = k_nat 3; omega
  have hfold_r (r : Fin 4) : fold12 (k_nat r) = (a ⟨r.1, by omega⟩).1 + 1 := by
    have ha6 : (a ⟨r.1, by omega⟩).1 + 1 ≤ 6 := (a ⟨r.1, by omega⟩).2
    dsimp only [fold12, k_nat]
    split_ifs <;> omega
  have hmin12_sub (x y : ℝ) : |min x (12 - x) - min y (12 - y)| ≤ |x - y| := by
    rw [abs_sub_le_iff]
    constructor
    · by_cases hy : y ≤ 12 - y
      · rw [min_eq_left hy]; linarith [min_le_left x (12 - x), le_abs_self (x - y)]
      · rw [min_eq_right (le_of_not_ge hy)]
        linarith [min_le_right x (12 - x), neg_le_abs (x - y)]
    · by_cases hx : x ≤ 12 - x
      · rw [min_eq_left hx]; linarith [min_le_left y (12 - y), neg_le_abs (x - y)]
      · rw [min_eq_right (le_of_not_ge hx)]
        linarith [min_le_right y (12 - y), le_abs_self (x - y)]
  have hfold_pair (u v : Fin 4) (huv : u ≠ v) (j : Fin 6) (hjt : t j = arc1 (g u + g v)) :
      fold12 (k_nat u + k_nat v) = (a j).1 + 1 := by
    have hle12 : k_nat u + k_nat v ≤ 12 := by
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | (dsimp; omega)
    have huv_approx : |12 * (g u + g v) - ((k_nat u + k_nat v : ℕ) : ℝ)| < 2 / 5 := by
      have : 12 * (g u + g v) - ((k_nat u + k_nat v : ℕ) : ℝ) =
          (12 * g u - k_nat u) + (12 * g v - k_nat v) := by push_cast; ring
      rw [this]
      have hsum_lt := add_lt_add (hk_approx u) (hk_approx v)
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    have harc12 : 12 * arc1 (g u + g v) = min (12 * (g u + g v)) (12 - 12 * (g u + g v)) := by
      simp only [arc1, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12)]; congr 1; ring
    have hcast_min : (fold12 (k_nat u + k_nat v) : ℝ) =
        min ((k_nat u + k_nat v : ℕ) : ℝ) (12 - ((k_nat u + k_nat v : ℕ) : ℝ)) := by
      dsimp only [fold12]
      rw [Nat.cast_min, Nat.cast_sub hle12]; norm_num
    have hfold_approx : |12 * arc1 (g u + g v) - (fold12 (k_nat u + k_nat v) : ℝ)| < 2 / 5 := by
      rw [harc12, hcast_min]
      exact lt_of_le_of_lt (hmin12_sub _ _) huv_approx
    have hball_j : |12 * arc1 (g u + g v) - (((a j).1 + 1 : ℕ) : ℝ)| < 1 / 5 := by
      have hb := hball (a j)
      rw [← ha_eq j, hjt] at hb
      have : 12 * arc1 (g u + g v) - (((a j).1 + 1 : ℕ) : ℝ) =
          12 * (arc1 (g u + g v) - (((a j).1 : ℝ) + 1) / 12) := by push_cast; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      linarith
    have hdiff : |(fold12 (k_nat u + k_nat v) : ℝ) - (((a j).1 + 1 : ℕ) : ℝ)| < 1 := by
      have : (fold12 (k_nat u + k_nat v) : ℝ) - (((a j).1 + 1 : ℕ) : ℝ) =
          (12 * arc1 (g u + g v) - (((a j).1 + 1 : ℕ) : ℝ)) -
          (12 * arc1 (g u + g v) - (fold12 (k_nat u + k_nat v) : ℝ)) := by ring
      rw [this]
      calc |(_ : ℝ) - _| ≤ |12 * arc1 (g u + g v) - (((a j).1 + 1 : ℕ) : ℝ)| +
          |12 * arc1 (g u + g v) - (fold12 (k_nat u + k_nat v) : ℝ)| := abs_sub _ _
        _ < 1 / 5 + 2 / 5 := add_lt_add hball_j hfold_approx
        _ < 1 := by norm_num
    rw [abs_lt] at hdiff
    have hdiff' : (-1 : ℝ) < (fold12 (k_nat u + k_nat v) : ℕ) - (((a j).1 : ℝ) + 1) ∧
        ((fold12 (k_nat u + k_nat v) : ℕ) : ℝ) - (((a j).1 : ℝ) + 1) < 1 := by
      push_cast at hdiff; exact hdiff
    have h1 : (((a j).1 : ℤ) + 1 - 1 : ℝ) < (fold12 (k_nat u + k_nat v) : ℤ) := by
      push_cast; linarith [hdiff'.1]
    have h2 : ((fold12 (k_nat u + k_nat v) : ℤ) : ℝ) < (((a j).1 : ℤ) + 1 + 1 : ℝ) := by
      push_cast; linarith [hdiff'.2]
    have hlt1 : ((a j).1 : ℤ) + 1 - 1 < (fold12 (k_nat u + k_nat v) : ℤ) := by exact_mod_cast h1
    have hlt2 : (fold12 (k_nat u + k_nat v) : ℤ) < ((a j).1 : ℤ) + 1 + 1 := by exact_mod_cast h2
    omega
  have hset6 : ({fold12 k0f.1, fold12 k1f.1, fold12 k2f.1, fold12 (12 - k0f.1 - k1f.1 - k2f.1),
      fold12 (k0f.1 + k1f.1), fold12 (k1f.1 + k2f.1)} : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by
    have h0 : fold12 k0f.1 = (a 0).1 + 1 := hfold_r 0
    have h1 : fold12 k1f.1 = (a 1).1 + 1 := hfold_r 1
    have h2 : fold12 k2f.1 = (a 2).1 + 1 := hfold_r 2
    have h3 : fold12 (12 - k0f.1 - k1f.1 - k2f.1) = (a 3).1 + 1 := by rw [hk3_eq]; exact hfold_r 3
    have h4 : fold12 (k0f.1 + k1f.1) = (a 4).1 + 1 := hfold_pair 0 1 (by decide) 4 rfl
    have h5 : fold12 (k1f.1 + k2f.1) = (a 5).1 + 1 := hfold_pair 1 2 (by decide) 5 rfl
    rw [h0, h1, h2, h3, h4, h5]
    have himg : Finset.univ.image (fun j : Fin 6 => (a j).1 + 1) = {1, 2, 3, 4, 5, 6} := by
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩; have := (a j).2; omega
      · intro hm
        have hm1 : m - 1 < 6 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        obtain ⟨j, hj⟩ := ha_surj ⟨m - 1, hm1⟩
        refine ⟨j, ?_⟩
        have := congr_arg Fin.val hj
        dsimp at this
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [← himg]
    ext m
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩;
        exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
  have hdich := validTuple_dichotomy k0f k1f k2f (hk_bounds 0).1 (hk_bounds 1).1 (hk_bounds 2).1
    hk_lt12 hset6
  rw [hk3_eq] at hdich
  have hg_of_le5 (r : Fin 4) (hr : k_nat r ≤ 5) :
      g r = d4 d ⟨k_nat r - 1, by omega⟩ := by
    have hk_pos : 1 ≤ k_nat r := (hk_bounds r).1
    have h12g : 12 * g r < 6 := by
      have := (abs_lt.mp (hk_approx r)).2
      have : (k_nat r : ℝ) ≤ 5 := by exact_mod_cast hr
      linarith
    have hhalf : g r ≤ 1 / 2 := by linarith
    have harc_g : arc1 (g r) = g r := min_eq_left (by linarith)
    have hfold_eq : (a ⟨r.1, by omega⟩).1 + 1 = k_nat r := by
      rw [← hfold_r r]
      dsimp only [fold12]
      rw [min_eq_left (by omega)]
    have hidx_eq : a ⟨r.1, by omega⟩ = ⟨k_nat r - 1, by omega⟩ := by ext; dsimp; omega
    have htr : t ⟨r.1, by omega⟩ = arc1 (g r) := by fin_cases r <;> rfl
    rw [← harc_g, ← htr, ha_eq, hidx_eq]
  have hsum_pair_val (u v : Fin 4) (m1 m2 : ℕ) (hm1 : 1 ≤ m1 ∧ m1 ≤ 5) (hm2 : 1 ≤ m2 ∧ m2 ≤ 5)
      (hne : m1 ≠ m2) (hset : ({k_nat u, k_nat v} : Finset ℕ) = {m1, m2}) :
      g u + g v = d4 d ⟨m1 - 1, by omega⟩ + d4 d ⟨m2 - 1, by omega⟩ := by
    have hm1_mem : m1 ∈ ({k_nat u, k_nat v} : Finset ℕ) := by rw [hset]; simp
    have hm2_mem : m2 ∈ ({k_nat u, k_nat v} : Finset ℕ) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1_mem hm2_mem
    rcases hm1_mem with h1 | h2
    · have hk_u : k_nat u = m1 := h1.symm
      have hk_v : k_nat v = m2 := by
        rcases hm2_mem with h2a | h2b
        · exact absurd (h1.trans h2a.symm) hne
        · exact h2b.symm
      rw [hg_of_le5 u (by omega), hg_of_le5 v (by omega)]
      simp only [hk_u, hk_v]
    · have hk_v : k_nat v = m1 := h2.symm
      have hk_u : k_nat u = m2 := by
        rcases hm2_mem with h2a | h2b
        · exact h2a.symm
        · exact absurd (h2.trans h2b.symm) hne
      rw [hg_of_le5 u (by omega), hg_of_le5 v (by omega), add_comm]
      simp only [hk_u, hk_v]
  have hset6' : ({fold12 (k_nat 0), fold12 (k_nat 1), fold12 (k_nat 2), fold12 (k_nat 3),
      fold12 (k_nat 0 + k_nat 1), fold12 (k_nat 1 + k_nat 2)} : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by
    simpa [k0f, k1f, k2f, hk3_eq] using hset6
  rcases hdich with ⟨hk1236, h4a, h4b, h5a, h5b⟩ | ⟨hk1245, h3a, h3b, h6a, h6b⟩
  · -- Orbit 1: {1, 2, 3, 6}
    left
    have ho1 := B_eps_orbit1 d hball g hg_sum t ht0 ht1 ht2 ht3 ht4 ht5 a ha_eq k_nat
      hfold_r hfold_pair hset6' hg_of_le5 hsum_pair_val hk1236 h4a h4b h5a h5b
    exact ⟨⟨hd_mono, x, hx, hdist⟩, hball, ho1⟩
  · -- Orbit 2: {1, 2, 4, 5}
    right
    have ho2 := B_eps_orbit2 d hball g hg_sum t ht4 ht5 a ha_eq k_nat
      hfold_pair hset6' hg_of_le5 hsum_pair_val hk1245 h3a h3b h6a h6b
    exact ⟨⟨hd_mono, x, hx, hdist⟩, hball, ho2⟩

private lemma continuous_of_isClosed_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F1 F2 : Set X} (hF1 : IsClosed F1) (hF2 : IsClosed F2) (huniv : F1 ∪ F2 = Set.univ)
    (f1 f2 : C(X, Y)) (hagree : ∀ x ∈ F1 ∩ F2, f1 x = f2 x) :
    Continuous (fun x => by classical exact if x ∈ F1 then f1 x else f2 x) := by
  classical
  let φ : X → Y := fun x => if x ∈ F1 then f1 x else f2 x
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : φ ⁻¹' C = (F1 ∩ f1 ⁻¹' C) ∪ (F2 ∩ f2 ⁻¹' C) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, φ]
    have hx : x ∈ F1 ∨ x ∈ F2 := by
      have : x ∈ F1 ∪ F2 := huniv ▸ Set.mem_univ x
      exact this
    by_cases hx1 : x ∈ F1
    · simp only [hx1, ↓reduceIte, true_and]
      constructor
      · intro hxC; left; exact hxC
      · rintro (hxC | ⟨hx2, hxC⟩)
        · exact hxC
        · rwa [hagree x ⟨hx1, hx2⟩]
    · have hx2 : x ∈ F2 := hx.resolve_left hx1
      simp only [hx1, ↓reduceIte, false_and, false_or, hx2, true_and]
  rw [hpre]
  exact (hF1.inter (hC.preimage f1.continuous)).union (hF2.inter (hC.preimage f2.continuous))

private noncomputable def p_exc : spectra 4 := ⟨exceptional, exceptional_mem_spectra4⟩

private def B_eps : Set (spectra 4) :=
  {d | ∀ k : Fin 6, |d4 d.1 k - ((k.1 : ℝ) + 1) / 12| < 1 / 60}

private lemma isOpen_B_eps : IsOpen B_eps := by
  have hset : B_eps = ⋂ k : Fin 6, {d : spectra 4 | |d4 d.1 k - ((k.1 : ℝ) + 1) / 12| < 1 / 60} := by
    ext d; simp [B_eps]
  rw [hset]
  refine isOpen_iInter_of_finite fun k => isOpen_lt ?_ continuous_const
  exact (((continuous_apply (idx4 k)).comp continuous_subtype_val).sub continuous_const).abs

private noncomputable def r_rad (d : Fin (Nat.choose 4 2) → ℝ) : ℝ :=
  max |d4 d 0 - 1 / 12|
    (max |d4 d 1 - 2 / 12|
      (max |d4 d 2 - 3 / 12|
        (max |d4 d 3 - 4 / 12|
          (max |d4 d 4 - 5 / 12| |d4 d 5 - 6 / 12|))))

private lemma continuous_r_rad : Continuous r_rad := by
  unfold r_rad d4
  refine (((continuous_apply (idx4 0)).sub continuous_const).abs).max
    ((((continuous_apply (idx4 1)).sub continuous_const).abs).max
      ((((continuous_apply (idx4 2)).sub continuous_const).abs).max
        ((((continuous_apply (idx4 3)).sub continuous_const).abs).max
          ((((continuous_apply (idx4 4)).sub continuous_const).abs).max
            (((continuous_apply (idx4 5)).sub continuous_const).abs)))))

private lemma r_rad_ge (d : Fin (Nat.choose 4 2) → ℝ) (k : Fin 6) :
    |d4 d k - ((k.1 : ℝ) + 1) / 12| ≤ r_rad d := by
  unfold r_rad
  fin_cases k
  · have h0 : ((((0 : Fin 6).1 : ℝ) + 1) / 12) = 1 / 12 := by norm_num
    change |d4 d 0 - ((((0 : Fin 6).1 : ℝ) + 1) / 12)| ≤ _
    rw [h0]; exact le_max_left _ _
  · have h1 : ((((1 : Fin 6).1 : ℝ) + 1) / 12) = 2 / 12 := by norm_num
    change |d4 d 1 - ((((1 : Fin 6).1 : ℝ) + 1) / 12)| ≤ _
    rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  · have h2 : ((((2 : Fin 6).1 : ℝ) + 1) / 12) = 3 / 12 := by norm_num
    change |d4 d 2 - ((((2 : Fin 6).1 : ℝ) + 1) / 12)| ≤ _
    rw [h2]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · have h3 : ((((3 : Fin 6).1 : ℝ) + 1) / 12) = 4 / 12 := by norm_num
    change |d4 d 3 - ((((3 : Fin 6).1 : ℝ) + 1) / 12)| ≤ _
    rw [h3]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · have h4 : ((((4 : Fin 6).1 : ℝ) + 1) / 12) = 5 / 12 := by norm_num
    change |d4 d 4 - ((((4 : Fin 6).1 : ℝ) + 1) / 12)| ≤ _
    rw [h4]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  · have h5 : ((((5 : Fin 6).1 : ℝ) + 1) / 12) = 6 / 12 := by norm_num
    change |d4 d 5 - ((((5 : Fin 6).1 : ℝ) + 1) / 12)| ≤ _
    rw [h5]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma r_rad_pos_of_ne {d : Fin (Nat.choose 4 2) → ℝ} (hd : d ≠ exceptional) :
    0 < r_rad d := by
  by_contra hle
  push Not at hle
  apply hd
  ext i
  have hex : ∃ k : Fin 6, idx4 k = i :=
    ⟨Fin.cast (by decide : Nat.choose 4 2 = 6) i, by ext; simp [idx4]⟩
  rcases hex with ⟨k, rfl⟩
  have h0 : |d4 d k - ((k.1 : ℝ) + 1) / 12| ≤ 0 := le_trans (r_rad_ge d k) hle
  have heq : d4 d k = ((k.1 : ℝ) + 1) / 12 := sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have hval : ((idx4 k).val : ℝ) = (k.1 : ℝ) := by simp [idx4]
  change d4 d k = ((idx4 k).val : ℝ) + 1 |> fun _ => _
  simp only [exceptional, hval]
  exact heq

private lemma r_rad_le_of_all {d : Fin (Nat.choose 4 2) → ℝ} {M : ℝ}
    (h : ∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| ≤ M) : r_rad d ≤ M := by
  unfold r_rad
  have h0 : |d4 d 0 - 1 / 12| ≤ M := by simpa using h 0
  have h1 : |d4 d 1 - 2 / 12| ≤ M := by
    rw [show (2 : ℝ) / 12 = ((1 : Fin 6).1 + 1 : ℝ) / 12 by norm_num]; exact h 1
  have h2 : |d4 d 2 - 3 / 12| ≤ M := by
    rw [show (3 : ℝ) / 12 = ((2 : Fin 6).1 + 1 : ℝ) / 12 by norm_num]; exact h 2
  have h3 : |d4 d 3 - 4 / 12| ≤ M := by
    rw [show (4 : ℝ) / 12 = ((3 : Fin 6).1 + 1 : ℝ) / 12 by norm_num]; exact h 3
  have h4 : |d4 d 4 - 5 / 12| ≤ M := by
    rw [show (5 : ℝ) / 12 = ((4 : Fin 6).1 + 1 : ℝ) / 12 by norm_num]; exact h 4
  have h5 : |d4 d 5 - 6 / 12| ≤ M := by
    rw [show (6 : ℝ) / 12 = ((5 : Fin 6).1 + 1 : ℝ) / 12 by norm_num]; exact h 5
  exact max_le h0 (max_le h1 (max_le h2 (max_le h3 (max_le h4 h5))))

private noncomputable def mkCircle (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : Circle :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, mem_sphere_zero_iff_norm.mpr (by
    have hmk : (x : ℂ) + (y : ℂ) * Complex.I = ⟨x, y⟩ := by apply Complex.ext <;> simp
    rw [hmk, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one])⟩

private noncomputable def normComplexCircle (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hw)])⟩

private noncomputable def alpha (d : Fin (Nat.choose 4 2) → ℝ) : ℝ :=
  (d4 d 0 - 1 / 12) / r_rad d

private lemma alpha_sq_le_one {d : Fin (Nat.choose 4 2) → ℝ} (hd : d ≠ exceptional) :
    (alpha d) ^ 2 ≤ 1 := by
  have hr : 0 < r_rad d := r_rad_pos_of_ne hd
  have h0 : |d4 d 0 - 1 / 12| ≤ r_rad d := by simpa using r_rad_ge d 0
  have habs : |alpha d| ≤ 1 := by
    rw [alpha, abs_div, abs_of_pos hr, div_le_one hr]
    exact h0
  rw [← sq_abs (alpha d)]
  nlinarith [abs_nonneg (alpha d)]

private abbrev X_punct := {d : spectra 4 // d ∈ B_eps ∧ d ≠ p_exc}

private lemma B1_inter_B2_alpha {d : Fin (Nat.choose 4 2) → ℝ}
    (h1 : d ∈ B1) (h2 : d ∈ B2) (hne : d ≠ exceptional) :
    (alpha d) ^ 2 = 1 := by
  rcases h1 with ⟨_, hball, h3, h4, h5⟩
  rcases h2 with ⟨_, _, h2_eq, h4_eq, _⟩
  set t := d4 d 0 - 1 / 12
  have hsum : d4 d 0 + d4 d 1 = 3 / 12 := by linarith
  have hd0 : d4 d 0 - 1 / 12 = t := rfl
  have hd1 : d4 d 1 - 2 / 12 = -t := by linarith
  have hd2 : d4 d 2 - 3 / 12 = 0 := by linarith
  have hd3 : d4 d 3 - 4 / 12 = t := by linarith
  have hd4 : d4 d 4 - 5 / 12 = -t := by linarith
  have hd5 : d4 d 5 - 6 / 12 = 0 := by
    have hs : d4 d 0 + d4 d 1 + d4 d 2 = 6 / 12 := by linarith
    rw [h5, hs]; norm_num
  have hr_le : r_rad d ≤ |t| := by
    refine r_rad_le_of_all fun k => ?_
    fin_cases k
    · change |d4 d 0 - ((((0 : Fin 6).1 : ℝ) + 1) / 12)| ≤ |t|
      rw [show ((((0 : Fin 6).1 : ℝ) + 1) / 12) = 1 / 12 by norm_num, hd0]
    · change |d4 d 1 - ((((1 : Fin 6).1 : ℝ) + 1) / 12)| ≤ |t|
      rw [show ((((1 : Fin 6).1 : ℝ) + 1) / 12) = 2 / 12 by norm_num, hd1, abs_neg]
    · change |d4 d 2 - ((((2 : Fin 6).1 : ℝ) + 1) / 12)| ≤ |t|
      rw [show ((((2 : Fin 6).1 : ℝ) + 1) / 12) = 3 / 12 by norm_num, hd2, abs_zero]; exact abs_nonneg t
    · change |d4 d 3 - ((((3 : Fin 6).1 : ℝ) + 1) / 12)| ≤ |t|
      rw [show ((((3 : Fin 6).1 : ℝ) + 1) / 12) = 4 / 12 by norm_num, hd3]
    · change |d4 d 4 - ((((4 : Fin 6).1 : ℝ) + 1) / 12)| ≤ |t|
      rw [show ((((4 : Fin 6).1 : ℝ) + 1) / 12) = 5 / 12 by norm_num, hd4, abs_neg]
    · change |d4 d 5 - ((((5 : Fin 6).1 : ℝ) + 1) / 12)| ≤ |t|
      rw [show ((((5 : Fin 6).1 : ℝ) + 1) / 12) = 6 / 12 by norm_num, hd5, abs_zero]; exact abs_nonneg t
  have hr_ge : |t| ≤ r_rad d := by simpa [t] using r_rad_ge d 0
  have hr_eq : r_rad d = |t| := le_antisymm hr_le hr_ge
  have ht_ne : t ≠ 0 := by
    intro h0
    have hr0 : r_rad d = 0 := by rw [hr_eq, h0, abs_zero]
    linarith [r_rad_pos_of_ne hne]
  rw [alpha, hr_eq, div_pow, sq_abs]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
  exact div_self ht2

private noncomputable def psiMap : C(X_punct, Circle) where
  toFun d := by
    classical
    exact if d.1.1 ∈ B1 then
      mkCircle (alpha d.1.1) (Real.sqrt (1 - (alpha d.1.1) ^ 2)) (by
        have hsq := alpha_sq_le_one (fun h => d.2.2 (Subtype.ext h))
        rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring)
    else
      mkCircle (alpha d.1.1) (-Real.sqrt (1 - (alpha d.1.1) ^ 2)) (by
        have hsq := alpha_sq_le_one (fun h => d.2.2 (Subtype.ext h))
        rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring)
  continuous_toFun := by
    have hX_ne : ∀ d : X_punct, d.1.1 ≠ exceptional := fun d h => d.2.2 (Subtype.ext h)
    have hcont_alpha : Continuous fun d : X_punct => alpha d.1.1 := by
      refine (((continuous_apply (idx4 0)).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
        continuous_const).div (continuous_r_rad.comp (continuous_subtype_val.comp continuous_subtype_val))
        fun d => (r_rad_pos_of_ne (hX_ne d)).ne'
    have hcont_sqrt : Continuous fun d : X_punct => Real.sqrt (1 - (alpha d.1.1) ^ 2) :=
      (continuous_const.sub (hcont_alpha.pow 2)).sqrt
    let f1 : C(X_punct, Circle) :=
      { toFun := fun d => mkCircle (alpha d.1.1) (Real.sqrt (1 - (alpha d.1.1) ^ 2)) (by
          rw [Real.sq_sqrt (sub_nonneg.mpr (alpha_sq_le_one (hX_ne d)))]; ring)
        continuous_toFun := Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp hcont_alpha).add
            ((Complex.continuous_ofReal.comp hcont_sqrt).mul continuous_const)) _ }
    let f2 : C(X_punct, Circle) :=
      { toFun := fun d => mkCircle (alpha d.1.1) (-Real.sqrt (1 - (alpha d.1.1) ^ 2)) (by
          rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr (alpha_sq_le_one (hX_ne d)))]; ring)
        continuous_toFun := Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp hcont_alpha).add
            ((Complex.continuous_ofReal.comp hcont_sqrt.neg).mul continuous_const)) _ }
    let F1 : Set X_punct := {d | d.1.1 ∈ B1}
    let F2 : Set X_punct := {d | d.1.1 ∈ B2}
    have hB_closed (P : (Fin (Nat.choose 4 2) → ℝ) → Prop) (hP : IsClosed {v | P v}) :
        IsClosed {d : X_punct | d.1.1 ∈ spectra 4 ∧
          (∀ k : Fin 6, |d4 d.1.1 k - ((k.1 : ℝ) + 1) / 12| < 1 / 60) ∧ P d.1.1} := by
      have heq : {d : X_punct | d.1.1 ∈ spectra 4 ∧
          (∀ k : Fin 6, |d4 d.1.1 k - ((k.1 : ℝ) + 1) / 12| < 1 / 60) ∧ P d.1.1} =
          (fun d : X_punct => d.1.1) ⁻¹' {v | P v} := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun h => h.2.2, fun h => ⟨d.1.2, d.2.1, h⟩⟩
      rw [heq]
      exact hP.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have hF1 : IsClosed F1 := by
      refine hB_closed (fun v => d4 v 3 = d4 v 0 + d4 v 2 ∧ d4 v 4 = d4 v 1 + d4 v 2 ∧
        d4 v 5 = min (d4 v 0 + d4 v 1 + d4 v 2) (1 - (d4 v 0 + d4 v 1 + d4 v 2))) ?_
      have hc (k : Fin 6) : Continuous fun v : Fin (Nat.choose 4 2) → ℝ => d4 v k :=
        continuous_apply (idx4 k)
      exact (isClosed_eq (hc 3) ((hc 0).add (hc 2))).inter
        ((isClosed_eq (hc 4) ((hc 1).add (hc 2))).inter
          (isClosed_eq (hc 5) (((hc 0).add (hc 1) |>.add (hc 2)).min
            (continuous_const.sub ((hc 0).add (hc 1) |>.add (hc 2))))))
    have hF2 : IsClosed F2 := by
      refine hB_closed (fun v => d4 v 2 = d4 v 0 + d4 v 1 ∧
        d4 v 4 = 1 - d4 v 0 - d4 v 1 - d4 v 3 ∧
        d4 v 5 = min (d4 v 1 + d4 v 3) (1 - (d4 v 1 + d4 v 3))) ?_
      have hc (k : Fin 6) : Continuous fun v : Fin (Nat.choose 4 2) → ℝ => d4 v k :=
        continuous_apply (idx4 k)
      exact (isClosed_eq (hc 2) ((hc 0).add (hc 1))).inter
        ((isClosed_eq (hc 4) (((continuous_const.sub (hc 0)).sub (hc 1)).sub (hc 3))).inter
          (isClosed_eq (hc 5) (((hc 1).add (hc 3)).min (continuous_const.sub ((hc 1).add (hc 3))))))
    have huniv : F1 ∪ F2 = Set.univ := by
      ext d
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, F1, F2]
      exact B_eps_char d.1.1 d.1.2 d.2.1
    have hagree : ∀ d ∈ F1 ∩ F2, f1 d = f2 d := by
      rintro d ⟨hd1, hd2⟩
      have hsq : (alpha d.1.1) ^ 2 = 1 := B1_inter_B2_alpha hd1 hd2 (hX_ne d)
      apply Circle.coe_injective
      have he1 : (f1 d : ℂ) =
          (alpha d.1.1 : ℂ) + (Real.sqrt (1 - (alpha d.1.1) ^ 2) : ℂ) * Complex.I := rfl
      have he2 : (f2 d : ℂ) =
          (alpha d.1.1 : ℂ) + (-Real.sqrt (1 - (alpha d.1.1) ^ 2) : ℂ) * Complex.I := by
        simp only [f2, mkCircle, Complex.ofReal_neg]; rfl
      rw [he1, he2, hsq, sub_self, Real.sqrt_zero]; simp
    have hcont := continuous_of_isClosed_union hF1 hF2 huniv f1 f2 hagree
    exact hcont

private noncomputable def gammaVec1 (ε x y : ℝ) : Fin (Nat.choose 4 2) → ℝ := fun i =>
  match i.1 with
  | 0 => 1 / 12 + ε * x
  | 1 => 2 / 12 - ε * x - ε * y / 4
  | 2 => 3 / 12 + ε * y / 4
  | 3 => 4 / 12 + ε * x + ε * y / 4
  | 4 => 5 / 12 - ε * x
  | _ => 6 / 12

private noncomputable def gammaVec2 (ε x y : ℝ) : Fin (Nat.choose 4 2) → ℝ := fun i =>
  match i.1 with
  | 0 => 1 / 12 + ε * x
  | 1 => 2 / 12 - ε * x
  | 2 => 3 / 12
  | 3 => 4 / 12 + ε * x + ε * y / 4
  | 4 => 5 / 12 - ε * x - ε * y / 4
  | _ => 6 / 12 + ε * y / 4

private lemma gammaVec1_mem {ε x y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 120)
    (hxy : x ^ 2 + y ^ 2 = 1) (hy : 0 ≤ y) :
    gammaVec1 ε x y ∈ B1 ∧ gammaVec1 ε x y ≠ exceptional := by
  have hx_abs : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y]
  have hy_abs : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x]
  have hx_bd := abs_le.mp hx_abs
  have hy_bd := abs_le.mp hy_abs
  have hex_lo : -ε ≤ ε * x := by nlinarith [hx_bd.1, hε0]
  have hex_hi : ε * x ≤ ε := by nlinarith [hx_bd.2, hε0]
  have hey_lo : -ε ≤ ε * y := by nlinarith [hy_bd.1, hε0]
  have hey_hi : ε * y ≤ ε := by nlinarith [hy_bd.2, hε0]
  have hey0 : 0 ≤ ε * y := mul_nonneg hε0.le hy
  let d := gammaVec1 ε x y
  have hd0 : d4 d 0 = 1 / 12 + ε * x := rfl
  have hd1 : d4 d 1 = 2 / 12 - ε * x - ε * y / 4 := rfl
  have hd2 : d4 d 2 = 3 / 12 + ε * y / 4 := rfl
  have hd3 : d4 d 3 = 4 / 12 + ε * x + ε * y / 4 := rfl
  have hd4 : d4 d 4 = 5 / 12 - ε * x := rfl
  have hd5 : d4 d 5 = 6 / 12 := rfl
  have hmono : Monotone d := by
    intro i j hij
    have h01 : d4 d 0 ≤ d4 d 1 := by rw [hd0, hd1]; linarith
    have h12 : d4 d 1 ≤ d4 d 2 := by rw [hd1, hd2]; linarith
    have h23 : d4 d 2 ≤ d4 d 3 := by rw [hd2, hd3]; linarith
    have h34 : d4 d 3 ≤ d4 d 4 := by rw [hd3, hd4]; linarith
    have h45 : d4 d 4 ≤ d4 d 5 := by rw [hd4, hd5]; linarith
    have h02 := le_trans h01 h12; have h03 := le_trans h02 h23
    have h04 := le_trans h03 h34; have h05 := le_trans h04 h45
    have h13 := le_trans h12 h23; have h14 := le_trans h13 h34; have h15 := le_trans h14 h45
    have h24 := le_trans h23 h34; have h25 := le_trans h24 h45; have h35 := le_trans h34 h45
    have hi : i = idx4 0 ∨ i = idx4 1 ∨ i = idx4 2 ∨ i = idx4 3 ∨ i = idx4 4 ∨ i = idx4 5 := by
      fin_cases i <;> decide
    have hj : j = idx4 0 ∨ j = idx4 1 ∨ j = idx4 2 ∨ j = idx4 3 ∨ j = idx4 4 ∨ j = idx4 5 := by
      fin_cases j <;> decide
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact le_rfl | exact h01 | exact h02 | exact h03 | exact h04 | exact h05 |
        exact h12 | exact h13 | exact h14 | exact h15 | exact h23 | exact h24 | exact h25 |
        exact h34 | exact h35 | exact h45 | exact absurd hij (by decide)
  have hspec : d ∈ spectra 4 := by
    let p4 : Fin 4 → ℝ := ![0, 1 / 12 + ε * x, 4 / 12 + ε * x + ε * y / 4, 6 / 12]
    have hp0 : p4 0 = 0 := rfl
    have hp1 : p4 1 = 1 / 12 + ε * x := rfl
    have hp2 : p4 2 = 4 / 12 + ε * x + ε * y / 4 := rfl
    have hp3 : p4 3 = 6 / 12 := rfl
    refine ⟨hmono, p4, fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp [p4] <;> constructor <;> linarith
    · have hpairs4 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun ij => ij.1 < ij.2).val =
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      have hu4 : (Finset.univ : Finset (Fin (Nat.choose 4 2))).val =
          {idx4 0, idx4 1, idx4 2, idx4 3, idx4 4, idx4 5} := by decide
      unfold distances
      rw [hpairs4, hu4]
      have a01 : arc (p4 0) (p4 1) = d4 d 0 := by
        rw [hp0, hp1, hd0, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      have a02 : arc (p4 0) (p4 2) = d4 d 3 := by
        rw [hp0, hp2, hd3, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      have a03 : arc (p4 0) (p4 3) = d4 d 5 := by
        rw [hp0, hp3, hd5, arc, abs_of_nonpos (by norm_num), min_eq_left (by norm_num)]; ring
      have a12 : arc (p4 1) (p4 2) = d4 d 2 := by
        rw [hp1, hp2, hd2, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      have a13 : arc (p4 1) (p4 3) = d4 d 4 := by
        rw [hp1, hp3, hd4, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      have a23 : arc (p4 2) (p4 3) = d4 d 1 := by
        rw [hp2, hp3, hd1, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      change Multiset.map (fun ij : Fin 4 × Fin 4 => arc (p4 ij.1) (p4 ij.2))
          ((0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ {(2, 3)}) =
        Multiset.map d (idx4 0 ::ₘ idx4 1 ::ₘ idx4 2 ::ₘ idx4 3 ::ₘ idx4 4 ::ₘ {idx4 5})
      simp only [Multiset.map_cons, Multiset.map_singleton, a01, a02, a03, a12, a13, a23]
      have hidx : (0 ::ₘ 3 ::ₘ 5 ::ₘ 2 ::ₘ 4 ::ₘ {(1 : Fin 6)}) =
          (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ {(5 : Fin 6)}) := by decide
      simpa [Multiset.map_cons, Multiset.map_singleton, d4] using congr_arg (Multiset.map (d4 d)) hidx
  have hball : ∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| < 1 / 60 := by
    intro k
    fin_cases k <;> dsimp <;> rw [abs_lt] <;> constructor <;>
      first | (rw [hd0]; linarith) | (rw [hd1]; norm_num; linarith) |
        (rw [hd2]; norm_num; linarith) | (rw [hd3]; norm_num; linarith) |
        (rw [hd4]; norm_num; linarith) | (rw [hd5]; norm_num)
  have hne : d ≠ exceptional := by
    intro heq
    have e0 : d4 d 0 = 1 / 12 := by rw [heq]; simp [d4, exceptional, idx4]
    have e2 : d4 d 2 = 3 / 12 := by rw [heq]; simp [d4, exceptional, idx4]; norm_num
    rw [hd0] at e0; rw [hd2] at e2
    have hx0 : x = 0 := by
      have : ε * x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε0.ne'
    have hy0 : y = 0 := by
      have : ε * y = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε0.ne'
    rw [hx0, hy0] at hxy; norm_num at hxy
  refine ⟨⟨hspec, hball, ?_, ?_, ?_⟩, hne⟩
  · rw [hd3, hd0, hd2]; ring
  · rw [hd4, hd1, hd2]; ring
  · rw [hd5, hd0, hd1, hd2]; ring_nf; norm_num

private lemma gammaVec2_mem {ε x y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 120)
    (hxy : x ^ 2 + y ^ 2 = 1) (hy : y ≤ 0) :
    gammaVec2 ε x y ∈ B2 ∧ gammaVec2 ε x y ≠ exceptional := by
  have hx_abs : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y]
  have hy_abs : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x]
  have hx_bd := abs_le.mp hx_abs
  have hy_bd := abs_le.mp hy_abs
  have hex_lo : -ε ≤ ε * x := by nlinarith [hx_bd.1, hε0]
  have hex_hi : ε * x ≤ ε := by nlinarith [hx_bd.2, hε0]
  have hey_lo : -ε ≤ ε * y := by nlinarith [hy_bd.1, hε0]
  have hey_hi : ε * y ≤ ε := by nlinarith [hy_bd.2, hε0]
  have hey0 : ε * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0.le hy
  let d := gammaVec2 ε x y
  have hd0 : d4 d 0 = 1 / 12 + ε * x := rfl
  have hd1 : d4 d 1 = 2 / 12 - ε * x := rfl
  have hd2 : d4 d 2 = 3 / 12 := rfl
  have hd3 : d4 d 3 = 4 / 12 + ε * x + ε * y / 4 := rfl
  have hd4 : d4 d 4 = 5 / 12 - ε * x - ε * y / 4 := rfl
  have hd5 : d4 d 5 = 6 / 12 + ε * y / 4 := rfl
  have hmono : Monotone d := by
    intro i j hij
    have h01 : d4 d 0 ≤ d4 d 1 := by rw [hd0, hd1]; linarith
    have h12 : d4 d 1 ≤ d4 d 2 := by rw [hd1, hd2]; linarith
    have h23 : d4 d 2 ≤ d4 d 3 := by rw [hd2, hd3]; linarith
    have h34 : d4 d 3 ≤ d4 d 4 := by rw [hd3, hd4]; linarith
    have h45 : d4 d 4 ≤ d4 d 5 := by rw [hd4, hd5]; linarith
    have h02 := le_trans h01 h12; have h03 := le_trans h02 h23
    have h04 := le_trans h03 h34; have h05 := le_trans h04 h45
    have h13 := le_trans h12 h23; have h14 := le_trans h13 h34; have h15 := le_trans h14 h45
    have h24 := le_trans h23 h34; have h25 := le_trans h24 h45; have h35 := le_trans h34 h45
    have hi : i = idx4 0 ∨ i = idx4 1 ∨ i = idx4 2 ∨ i = idx4 3 ∨ i = idx4 4 ∨ i = idx4 5 := by
      fin_cases i <;> decide
    have hj : j = idx4 0 ∨ j = idx4 1 ∨ j = idx4 2 ∨ j = idx4 3 ∨ j = idx4 4 ∨ j = idx4 5 := by
      fin_cases j <;> decide
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact le_rfl | exact h01 | exact h02 | exact h03 | exact h04 | exact h05 |
        exact h12 | exact h13 | exact h14 | exact h15 | exact h23 | exact h24 | exact h25 |
        exact h34 | exact h35 | exact h45 | exact absurd hij (by decide)
  have hspec : d ∈ spectra 4 := by
    let p4 : Fin 4 → ℝ := ![0, 1 / 12 + ε * x, 3 / 12, 7 / 12 + ε * x + ε * y / 4]
    have hp0 : p4 0 = 0 := rfl
    have hp1 : p4 1 = 1 / 12 + ε * x := rfl
    have hp2 : p4 2 = 3 / 12 := rfl
    have hp3 : p4 3 = 7 / 12 + ε * x + ε * y / 4 := rfl
    refine ⟨hmono, p4, fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp [p4] <;> constructor <;> linarith
    · have hpairs4 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun ij => ij.1 < ij.2).val =
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      have hu4 : (Finset.univ : Finset (Fin (Nat.choose 4 2))).val =
          {idx4 0, idx4 1, idx4 2, idx4 3, idx4 4, idx4 5} := by decide
      unfold distances
      rw [hpairs4, hu4]
      have a01 : arc (p4 0) (p4 1) = d4 d 0 := by
        rw [hp0, hp1, hd0, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      have a02 : arc (p4 0) (p4 2) = d4 d 2 := by
        rw [hp0, hp2, hd2, arc, abs_of_nonpos (by norm_num), min_eq_left (by norm_num)]; ring
      have a03 : arc (p4 0) (p4 3) = d4 d 4 := by
        rw [hp0, hp3, hd4, arc, abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
      have a12 : arc (p4 1) (p4 2) = d4 d 1 := by
        rw [hp1, hp2, hd1, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      have a13 : arc (p4 1) (p4 3) = d4 d 5 := by
        rw [hp1, hp3, hd5, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      have a23 : arc (p4 2) (p4 3) = d4 d 3 := by
        rw [hp2, hp3, hd3, arc, abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      change Multiset.map (fun ij : Fin 4 × Fin 4 => arc (p4 ij.1) (p4 ij.2))
          ((0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ {(2, 3)}) =
        Multiset.map d (idx4 0 ::ₘ idx4 1 ::ₘ idx4 2 ::ₘ idx4 3 ::ₘ idx4 4 ::ₘ {idx4 5})
      simp only [Multiset.map_cons, Multiset.map_singleton, a01, a02, a03, a12, a13, a23]
      have hidx : (0 ::ₘ 2 ::ₘ 4 ::ₘ 1 ::ₘ 5 ::ₘ {(3 : Fin 6)}) =
          (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ {(5 : Fin 6)}) := by decide
      simpa [Multiset.map_cons, Multiset.map_singleton, d4] using congr_arg (Multiset.map (d4 d)) hidx
  have hball : ∀ k : Fin 6, |d4 d k - ((k.1 : ℝ) + 1) / 12| < 1 / 60 := by
    intro k
    fin_cases k <;> dsimp <;> rw [abs_lt] <;> constructor <;>
      first | (rw [hd0]; linarith) | (rw [hd1]; norm_num; linarith) |
        (rw [hd2]; norm_num) | (rw [hd3]; norm_num; linarith) |
        (rw [hd4]; norm_num; linarith) | (rw [hd5]; norm_num; linarith)
  have hne : d ≠ exceptional := by
    intro heq
    have e0 : d4 d 0 = 1 / 12 := by rw [heq]; simp [d4, exceptional, idx4]
    have e5 : d4 d 5 = 6 / 12 := by rw [heq]; simp [d4, exceptional, idx4]; norm_num
    rw [hd0] at e0; rw [hd5] at e5
    have hx0 : x = 0 := by
      have : ε * x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε0.ne'
    have hy0 : y = 0 := by
      have : ε * y = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε0.ne'
    rw [hx0, hy0] at hxy; norm_num at hxy
  refine ⟨⟨hspec, hball, ?_, ?_, ?_⟩, hne⟩
  · rw [hd2, hd0, hd1]; ring
  · rw [hd4, hd0, hd1, hd3]; ring
  · rw [hd5, hd1, hd3]
    have hsum_le : (2 / 12 - ε * x) + (4 / 12 + ε * x + ε * y / 4) ≤
        1 - ((2 / 12 - ε * x) + (4 / 12 + ε * x + ε * y / 4)) := by linarith
    rw [min_eq_left hsum_le]; ring

private noncomputable def gammaLoopFun (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 120) (z : Circle) :
    X_punct :=
  let x := (z : ℂ).re
  let y := (z : ℂ).im
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply, ← sq, ← sq] at this
    exact this
  if hy : 0 ≤ y then
    let hm := gammaVec1_mem hε0 hε1 hxy hy
    ⟨⟨gammaVec1 ε x y, hm.1.1⟩, hm.1.2.1, fun h => hm.2 (congr_arg Subtype.val h)⟩
  else
    let hm := gammaVec2_mem hε0 hε1 hxy (le_of_not_ge hy)
    ⟨⟨gammaVec2 ε x y, hm.1.1⟩, hm.1.2.1, fun h => hm.2 (congr_arg Subtype.val h)⟩

private noncomputable def gammaLoop (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 120) :
    C(Circle, X_punct) where
  toFun := gammaLoopFun ε hε0 hε1
  continuous_toFun := by
    let raw : Circle → Fin (Nat.choose 4 2) → ℝ := fun z =>
      if 0 ≤ (z : ℂ).im then gammaVec1 ε (z : ℂ).re (z : ℂ).im
      else gammaVec2 ε (z : ℂ).re (z : ℂ).im
    have hcont_re : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have hcont_im : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    let g1 : C(Circle, Fin (Nat.choose 4 2) → ℝ) :=
      { toFun := fun z => gammaVec1 ε (z : ℂ).re (z : ℂ).im
        continuous_toFun := continuous_pi fun i => by
          fin_cases i <;> dsimp [gammaVec1]
          · exact continuous_const.add (continuous_const.mul hcont_re)
          · exact (continuous_const.sub (continuous_const.mul hcont_re)).sub
              ((continuous_const.mul hcont_im).div_const 4)
          · exact continuous_const.add ((continuous_const.mul hcont_im).div_const 4)
          · exact (continuous_const.add (continuous_const.mul hcont_re)).add
              ((continuous_const.mul hcont_im).div_const 4)
          · exact continuous_const.sub (continuous_const.mul hcont_re)
          · exact continuous_const }
    let g2 : C(Circle, Fin (Nat.choose 4 2) → ℝ) :=
      { toFun := fun z => gammaVec2 ε (z : ℂ).re (z : ℂ).im
        continuous_toFun := continuous_pi fun i => by
          fin_cases i <;> dsimp [gammaVec2]
          · exact continuous_const.add (continuous_const.mul hcont_re)
          · exact continuous_const.sub (continuous_const.mul hcont_re)
          · exact continuous_const
          · exact (continuous_const.add (continuous_const.mul hcont_re)).add
              ((continuous_const.mul hcont_im).div_const 4)
          · exact (continuous_const.sub (continuous_const.mul hcont_re)).sub
              ((continuous_const.mul hcont_im).div_const 4)
          · exact continuous_const.add ((continuous_const.mul hcont_im).div_const 4) }
    have hraw : Continuous raw := by
      refine continuous_of_isClosed_union
        (F1 := {z : Circle | 0 ≤ (z : ℂ).im}) (F2 := {z : Circle | (z : ℂ).im ≤ 0})
        (isClosed_le continuous_const hcont_im)
        (isClosed_le hcont_im continuous_const) ?_ g1 g2 ?_
      · ext z; simp [le_total]
      · rintro z ⟨h1, h2⟩
        have hy0 : (z : ℂ).im = 0 := le_antisymm h2 h1
        ext i
        fin_cases i <;> simp [g1, g2, gammaVec1, gammaVec2, hy0]
    have hraw2 : Continuous fun z : Circle => (gammaLoopFun ε hε0 hε1 z).1.1 :=
      hraw.congr fun z => by
        dsimp [gammaLoopFun, raw]
        split_ifs <;> rfl
    exact Continuous.subtype_mk (Continuous.subtype_mk hraw2 _) _

private lemma psiMap_of_mem_B1 {d : X_punct} (h1 : d.1.1 ∈ B1) :
    psiMap d = mkCircle (alpha d.1.1) (Real.sqrt (1 - (alpha d.1.1) ^ 2)) (by
      have hsq := alpha_sq_le_one (fun h => d.2.2 (Subtype.ext h))
      rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring) := by
  dsimp [psiMap]
  split_ifs with h1'
  · rfl
  · exact absurd h1 h1'

private lemma psiMap_of_not_mem_B1 {d : X_punct} (h1 : d.1.1 ∉ B1) :
    psiMap d = mkCircle (alpha d.1.1) (-Real.sqrt (1 - (alpha d.1.1) ^ 2)) (by
      have hsq := alpha_sq_le_one (fun h => d.2.2 (Subtype.ext h))
      rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring) := by
  dsimp [psiMap]
  split_ifs with h1'
  · exact absurd h1' h1
  · rfl

private lemma psi_comp_gamma_homotopic_id (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 120) :
    Nonempty ((psiMap.comp (gammaLoop ε hε0 hε1)).Homotopy (ContinuousMap.id Circle)) := by
  let f := psiMap.comp (gammaLoop ε hε0 hε1)
  have hinner : ∀ z : Circle, 0 < ((f z : Circle) : ℂ).re * (z : ℂ).re +
      ((f z : Circle) : ℂ).im * (z : ℂ).im := by
    intro z
    set x := (z : ℂ).re
    set y := (z : ℂ).im
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply, ← sq, ← sq] at this
      exact this
    have halpha_eq (d : Fin (Nat.choose 4 2) → ℝ) (hd0 : d4 d 0 = 1 / 12 + ε * x) :
        alpha d = ε * x / r_rad d := by simp [alpha, hd0]
    by_cases hy : 0 ≤ y
    · have hm := gammaVec1_mem hε0 hε1 hxy hy
      have hr : 0 < r_rad (gammaVec1 ε x y) := r_rad_pos_of_ne hm.2
      have hgv : (gammaLoop ε hε0 hε1 z).1.1 = gammaVec1 ε x y := by
        dsimp [gammaLoop, gammaLoopFun]
        rw [dif_pos hy]
      have hfz : f z = mkCircle (alpha (gammaVec1 ε x y))
          (Real.sqrt (1 - (alpha (gammaVec1 ε x y)) ^ 2)) (by
            rw [Real.sq_sqrt (sub_nonneg.mpr (alpha_sq_le_one hm.2))]; ring) := by
        change psiMap (gammaLoop ε hε0 hε1 z) = _
        have hb1 : (gammaLoop ε hε0 hε1 z).1.1 ∈ B1 := by rw [hgv]; exact hm.1
        rw [psiMap_of_mem_B1 hb1]
        apply Circle.coe_injective
        dsimp only [mkCircle]
        rw [hgv]
      have hre : ((f z : Circle) : ℂ).re = ε * x / r_rad (gammaVec1 ε x y) := by
        rw [hfz]
        simp only [mkCircle, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
        exact halpha_eq _ rfl
      have him : ((f z : Circle) : ℂ).im = Real.sqrt (1 - (alpha (gammaVec1 ε x y)) ^ 2) := by
        rw [hfz]
        simp only [mkCircle, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, zero_mul, add_zero, zero_add]
      rw [hre, him]
      have hterm1 : 0 ≤ ε * x / r_rad (gammaVec1 ε x y) * x := by
        rw [show ε * x / r_rad (gammaVec1 ε x y) * x = ε * x ^ 2 / r_rad (gammaVec1 ε x y) by ring]
        positivity
      have hterm2 : 0 ≤ Real.sqrt (1 - (alpha (gammaVec1 ε x y)) ^ 2) * y := by positivity
      by_cases hx0 : x = 0
      · have hy1 : y = 1 := by nlinarith
        have ha0 : alpha (gammaVec1 ε x y) = 0 := by rw [halpha_eq _ rfl, hx0, mul_zero, zero_div]
        rw [ha0, hx0, hy1]; norm_num
      · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        have hpos1 : 0 < ε * x / r_rad (gammaVec1 ε x y) * x := by
          rw [show ε * x / r_rad (gammaVec1 ε x y) * x = ε * x ^ 2 / r_rad (gammaVec1 ε x y) by ring]
          positivity
        linarith
    · have hy_le : y ≤ 0 := le_of_not_ge hy
      have hm := gammaVec2_mem hε0 hε1 hxy hy_le
      have hr : 0 < r_rad (gammaVec2 ε x y) := r_rad_pos_of_ne hm.2
      have hgv : (gammaLoop ε hε0 hε1 z).1.1 = gammaVec2 ε x y := by
        dsimp [gammaLoop, gammaLoopFun]
        rw [dif_neg hy]
      have hfz : f z = mkCircle (alpha (gammaVec2 ε x y))
          (-Real.sqrt (1 - (alpha (gammaVec2 ε x y)) ^ 2)) (by
            rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr (alpha_sq_le_one hm.2))]; ring) := by
        change psiMap (gammaLoop ε hε0 hε1 z) = _
        by_cases hb1 : (gammaLoop ε hε0 hε1 z).1.1 ∈ B1
        · rw [psiMap_of_mem_B1 hb1]
          have hb1' : gammaVec2 ε x y ∈ B1 := by rwa [← hgv]
          have hsq := B1_inter_B2_alpha hb1' hm.1 hm.2
          apply Circle.coe_injective
          dsimp only [mkCircle]
          rw [hgv, hsq, sub_self, Real.sqrt_zero, neg_zero]
        · rw [psiMap_of_not_mem_B1 hb1]
          apply Circle.coe_injective
          dsimp only [mkCircle]
          rw [hgv]
      have hre : ((f z : Circle) : ℂ).re = ε * x / r_rad (gammaVec2 ε x y) := by
        rw [hfz]
        simp only [mkCircle, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
        exact halpha_eq _ rfl
      have him : ((f z : Circle) : ℂ).im = -Real.sqrt (1 - (alpha (gammaVec2 ε x y)) ^ 2) := by
        rw [hfz]
        simp only [mkCircle, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, zero_mul, add_zero, zero_add]
      rw [hre, him]
      have hterm2 : 0 ≤ -Real.sqrt (1 - (alpha (gammaVec2 ε x y)) ^ 2) * y := by
        have hnn : 0 ≤ Real.sqrt (1 - (alpha (gammaVec2 ε x y)) ^ 2) := Real.sqrt_nonneg _
        nlinarith
      by_cases hx0 : x = 0
      · have hy1 : y = -1 := by nlinarith
        have ha0 : alpha (gammaVec2 ε x y) = 0 := by rw [halpha_eq _ rfl, hx0, mul_zero, zero_div]
        rw [ha0, hx0, hy1]; norm_num
      · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        have hpos1 : 0 < ε * x / r_rad (gammaVec2 ε x y) * x := by
          rw [show ε * x / r_rad (gammaVec2 ε x y) * x = ε * x ^ 2 / r_rad (gammaVec2 ε x y) by ring]
          positivity
        linarith
  have hne0 (t : unitInterval) (z : Circle) :
      ((1 - (t : ℝ) : ℝ) : ℂ) * ((f z : Circle) : ℂ) + ((t : ℝ) : ℂ) * (z : ℂ) ≠ 0 := by
    intro h0
    set u : ℂ := ((f z : Circle) : ℂ)
    set v : ℂ := (z : ℂ)
    have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Circle.normSq_coe (f z); rw [Complex.normSq_apply, ← sq, ← sq] at this; exact this
    have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
      have := Circle.normSq_coe z; rw [Complex.normSq_apply, ← sq, ← sq] at this; exact this
    have hre0 : (1 - (t : ℝ)) * u.re + (t : ℝ) * v.re = 0 := by
      have := congr_arg Complex.re h0; simpa using this
    have him0 : (1 - (t : ℝ)) * u.im + (t : ℝ) * v.im = 0 := by
      have := congr_arg Complex.im h0; simpa using this
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hi := hinner z
    have hsq0 : ((1 - (t : ℝ)) * u.re + (t : ℝ) * v.re) ^ 2 +
        ((1 - (t : ℝ)) * u.im + (t : ℝ) * v.im) ^ 2 = 0 := by rw [hre0, him0]; ring
    have hexp : ((1 - (t : ℝ)) * u.re + (t : ℝ) * v.re) ^ 2 +
        ((1 - (t : ℝ)) * u.im + (t : ℝ) * v.im) ^ 2 =
        (1 - (t : ℝ)) ^ 2 * (u.re ^ 2 + u.im ^ 2) + (t : ℝ) ^ 2 * (v.re ^ 2 + v.im ^ 2) +
        2 * (t : ℝ) * (1 - (t : ℝ)) * (u.re * v.re + u.im * v.im) := by ring
    rw [hexp, hu2, hv2, mul_one, mul_one] at hsq0
    have h1t : 0 ≤ 2 * (t : ℝ) * (1 - (t : ℝ)) * (u.re * v.re + u.im * v.im) := by positivity
    have hpos : 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by nlinarith
    linarith
  refine ⟨{
    toFun := fun p => normComplexCircle
      (((1 - (p.1 : ℝ) : ℝ) : ℂ) * ((f p.2 : Circle) : ℂ) + ((p.1 : ℝ) : ℂ) * (p.2 : ℂ))
      (hne0 p.1 p.2)
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hw : Continuous fun p : unitInterval × Circle =>
          ((1 - (p.1 : ℝ) : ℝ) : ℂ) * ((f p.2 : Circle) : ℂ) + ((p.1 : ℝ) : ℂ) * (p.2 : ℂ) :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp continuous_snd))
      exact hw.div (Complex.continuous_ofReal.comp hw.norm) fun p => by
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne0 p.1 p.2))
    map_zero_left := fun z => by
      apply Circle.coe_injective
      change ((normComplexCircle _ _ : Circle) : ℂ) = ((f z : Circle) : ℂ)
      simp [normComplexCircle, Circle.norm_coe]
    map_one_left := fun z => by
      apply Circle.coe_injective
      simp [normComplexCircle, Circle.norm_coe]
  }⟩

private lemma no_nullhomotopy_id_circle :
    ¬ ∃ z0 : Circle, Nonempty ((ContinuousMap.id Circle).Homotopy (ContinuousMap.const Circle z0)) := by
  rintro ⟨z0, ⟨H⟩⟩
  let h : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let q : C(ℝ, AddCircle (1 : ℝ)) := ⟨((↑) : ℝ → AddCircle (1 : ℝ)), (AddCircle.isCoveringMap_coe 1).continuous⟩
  let fI : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : C(unitInterval × unitInterval, AddCircle (1 : ℝ)) :=
    { toFun := fun p => h.symm (H (p.1, h (q (fI p.2))))
      continuous_toFun := h.symm.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (h.continuous.comp (q.continuous.comp (fI.continuous.comp continuous_snd))))) }
  have hF0 : ∀ s : unitInterval, F (0, s) = q (fI s) := fun s => by
    change h.symm (H (0, h (q (fI s)))) = q (fI s)
    rw [H.apply_zero, ContinuousMap.id_apply, h.symm_apply_apply]
  let L := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy F fI hF0
  have hL_lifts : ∀ t s : unitInterval, q (L (t, s)) = F (t, s) := fun t s =>
    congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts F fI hF0) (t, s)
  have hq01 : q (fI 1) = q (fI 0) := by
    change ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by norm_num⟩
  have hF_01 (t : unitInterval) : F (t, 1) = F (t, 0) := by
    dsimp [F]
    rw [hq01]
  have hconst_int (g : C(unitInterval, ℝ)) (hg : ∀ x : unitInterval, ∃ k : ℤ, g x = (k : ℝ)) :
      g 0 = g 1 := by
    by_contra hne
    rcases hg 0 with ⟨k0, hk0⟩
    rcases hg 1 with ⟨k1, hk1⟩
    have hk_ne : k0 ≠ k1 := fun h => hne (by rw [hk0, hk1, h])
    let m : ℝ := if k0 < k1 then (k0 : ℝ) + 1 / 2 else (k1 : ℝ) + 1 / 2
    have hm_mem : m ∈ Set.uIcc (g 0) (g 1) := by
      dsimp only [m]
      split_ifs with hlt
      · have hle : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast (by omega : k0 + 1 ≤ k1)
        rw [hk0, hk1]
        exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      · have hle : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast (by omega : k1 + 1 ≤ k0)
        rw [hk0, hk1]
        exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    let g_real : ℝ → ℝ := fun x => g ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hg_cont : ContinuousOn g_real (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (g.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)).continuousOn
    have hg0 : g_real 0 = g 0 := congr_arg g (Subtype.ext (by norm_num))
    have hg1 : g_real 1 = g 1 := congr_arg g (Subtype.ext (by norm_num))
    rw [← hg0, ← hg1] at hm_mem
    obtain ⟨x, hx, hgx⟩ := intermediate_value_uIcc hg_cont hm_mem
    rcases hg ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ with ⟨k, hk⟩
    change g_real x = (k : ℝ) at hk
    rw [hgx] at hk
    dsimp only [m] at hk
    split_ifs at hk
    · have : (2 * k : ℝ) = (2 * k0 + 1 : ℝ) := by linarith
      have : 2 * k = 2 * k0 + 1 := by exact_mod_cast this
      omega
    · have : (2 * k : ℝ) = (2 * k1 + 1 : ℝ) := by linarith
      have : 2 * k = 2 * k1 + 1 := by exact_mod_cast this
      omega
  let diff : C(unitInterval, ℝ) :=
    { toFun := fun t => L (t, 1) - L (t, 0)
      continuous_toFun := (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (L.continuous.comp (continuous_id.prodMk continuous_const)) }
  have hdiff_int : ∀ t : unitInterval, ∃ k : ℤ, diff t = (k : ℝ) := fun t => by
    have hqeq : q (L (t, 1)) = q (L (t, 0)) := by rw [hL_lifts, hL_lifts, hF_01]
    change ((L (t, 1) : ℝ) : AddCircle (1 : ℝ)) = ((L (t, 0) : ℝ) : AddCircle (1 : ℝ)) at hqeq
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hqeq
    rcases hqeq with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, neg_add_eq_sub] at hk
    change L (t, 1) - L (t, 0) = (-k : ℤ)
    push_cast; linarith
  have hdiff_eq := hconst_int diff hdiff_int
  have hd0 : diff 0 = 1 := by
    dsimp [diff, L]
    rw [IsCoveringMap.liftHomotopy_zero, IsCoveringMap.liftHomotopy_zero]
    change (1 : ℝ) - 0 = 1; ring
  let slice1 : C(unitInterval, ℝ) :=
    { toFun := fun s => L (1, s) - L (1, 0)
      continuous_toFun := (L.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const }
  have hslice1_int : ∀ s : unitInterval, ∃ k : ℤ, slice1 s = (k : ℝ) := fun s => by
    have hF1 : F (1, s) = F (1, 0) := by
      dsimp [F]; rw [H.apply_one, H.apply_one]; simp
    have hqeq : q (L (1, s)) = q (L (1, 0)) := by rw [hL_lifts, hL_lifts, hF1]
    change ((L (1, s) : ℝ) : AddCircle (1 : ℝ)) = ((L (1, 0) : ℝ) : AddCircle (1 : ℝ)) at hqeq
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hqeq
    rcases hqeq with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, neg_add_eq_sub] at hk
    change L (1, s) - L (1, 0) = (-k : ℤ)
    push_cast; linarith
  have hslice_eq := hconst_int slice1 hslice1_int
  have hs0 : slice1 0 = 0 := by simp [slice1]
  have hd1 : diff 1 = 0 := by
    change L (1, 1) - L (1, 0) = 0
    exact (hs0.symm.trans hslice_eq).symm
  linarith

private def normSq3 (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private noncomputable def norm3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (normSq3 v)

private lemma continuous_normSq3 : Continuous normSq3 := by
  unfold normSq3
  exact (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2)

private lemma continuous_norm3 : Continuous norm3 := continuous_normSq3.sqrt

private lemma normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by unfold normSq3; positivity

private lemma norm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ norm3 v := Real.sqrt_nonneg _

private lemma norm3_sq (v : Fin 3 → ℝ) : norm3 v ^ 2 = normSq3 v :=
  Real.sq_sqrt (normSq3_nonneg v)

private lemma normSq3_pos_of_ne {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < normSq3 v := by
  rcases lt_or_eq_of_le (normSq3_nonneg v) with hpos | h0
  · exact hpos
  · exfalso; apply hv; ext i
    have h0' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := h0.symm
    have hs0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have hs1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    have hs2 : v 2 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    fin_cases i
    · exact sq_eq_zero_iff.mp hs0
    · exact sq_eq_zero_iff.mp hs1
    · exact sq_eq_zero_iff.mp hs2

private lemma norm3_pos_of_ne {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < norm3 v :=
  Real.sqrt_pos.mpr (normSq3_pos_of_ne hv)

private lemma normSq3_smul (c : ℝ) (v : Fin 3 → ℝ) : normSq3 (c • v) = c ^ 2 * normSq3 v := by
  simp [normSq3]; ring

private lemma normSq3_add (u v : Fin 3 → ℝ) :
    normSq3 (u + v) = normSq3 u + 2 * dot3 u v + normSq3 v := by
  simp [normSq3, dot3]; ring

private lemma cauchy_schwarz3 (u v : Fin 3 → ℝ) : dot3 u v ^ 2 ≤ normSq3 u * normSq3 v := by
  have hid : normSq3 u * normSq3 v - dot3 u v ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    simp [normSq3, dot3]; ring
  have hnn : 0 ≤ normSq3 u * normSq3 v - dot3 u v ^ 2 := by rw [hid]; positivity
  linarith

private lemma abs_dot3_le (u v : Fin 3 → ℝ) : |dot3 u v| ≤ norm3 u * norm3 v := by
  have hsq : dot3 u v ^ 2 ≤ (norm3 u * norm3 v) ^ 2 := by
    rw [mul_pow, norm3_sq, norm3_sq]
    exact cauchy_schwarz3 u v
  have hnn : 0 ≤ norm3 u * norm3 v := mul_nonneg (norm3_nonneg u) (norm3_nonneg v)
  rw [← abs_of_nonneg hnn]
  exact sq_le_sq.mp hsq

private lemma norm3_add_le (u v : Fin 3 → ℝ) : norm3 (u + v) ≤ norm3 u + norm3 v := by
  have hsq : normSq3 (u + v) ≤ (norm3 u + norm3 v) ^ 2 := by
    rw [normSq3_add]
    have hd : dot3 u v ≤ norm3 u * norm3 v := le_trans (le_abs_self _) (abs_dot3_le u v)
    have hr : (norm3 u + norm3 v) ^ 2 = normSq3 u + 2 * (norm3 u * norm3 v) + normSq3 v := by
      rw [add_sq, norm3_sq, norm3_sq]; ring
    linarith
  have hnn : 0 ≤ norm3 u + norm3 v := add_nonneg (norm3_nonneg u) (norm3_nonneg v)
  exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩

private lemma norm3_smul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (v : Fin 3 → ℝ) :
    norm3 (a • v) = a * norm3 v := by
  unfold norm3
  rw [normSq3_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma normSq3_convex_lt {a b r : ℝ} {u v : Fin 3 → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hr : 0 < r) (hu : normSq3 u < r ^ 2) (hv : normSq3 v < r ^ 2) :
    normSq3 (a • u + b • v) < r ^ 2 := by
  have hnu : norm3 u < r := (abs_lt_of_sq_lt_sq' (by rw [norm3_sq]; exact hu) hr.le).2
  have hnv : norm3 v < r := (abs_lt_of_sq_lt_sq' (by rw [norm3_sq]; exact hv) hr.le).2
  have hbound : norm3 (a • u + b • v) < r := by
    calc norm3 (a • u + b • v) ≤ norm3 (a • u) + norm3 (b • v) := norm3_add_le _ _
      _ = a * norm3 u + b * norm3 v := by rw [norm3_smul_of_nonneg ha, norm3_smul_of_nonneg hb]
      _ < a * r + b * r := by
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          rw [ha0, hb1]; linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith
      _ = r := by rw [← add_mul, hab, one_mul]
  rw [← norm3_sq]
  exact pow_lt_pow_left₀ hbound (norm3_nonneg _) (by norm_num)

private lemma dot3_cross3_left (u v : Fin 3 → ℝ) : dot3 u (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

private lemma dot3_cross3_right (u v : Fin 3 → ℝ) : dot3 v (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

private lemma normSq3_cross3 (u v : Fin 3 → ℝ) :
    normSq3 (cross3 u v) = normSq3 u * normSq3 v - dot3 u v ^ 2 := by
  simp [normSq3, dot3, cross3]; ring

private noncomputable def normalize3 (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    {u : Fin 3 → ℝ // normSq3 u = 1} :=
  ⟨(norm3 v)⁻¹ • v, by
    rw [normSq3_smul, inv_pow, ← norm3_sq v]
    have hpos : 0 < norm3 v := norm3_pos_of_ne hv
    field_simp⟩

private noncomputable def perpPair (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if cross3 a b ≠ 0 then cross3 a b
  else if cross3 a ![1, 0, 0] ≠ 0 then cross3 a ![1, 0, 0]
  else cross3 a ![0, 1, 0]

private lemma perpPair_spec {a b : Fin 3 → ℝ} (ha : normSq3 a = 1) (hb : normSq3 b = 1) :
    perpPair a b ≠ 0 ∧ dot3 (perpPair a b) a = 0 ∧ dot3 (perpPair a b) b = 0 := by
  have hcomm : ∀ x y : Fin 3 → ℝ, dot3 x y = dot3 y x := fun x y => by simp [dot3]; ring
  unfold perpPair
  by_cases h1 : cross3 a b ≠ 0
  · rw [if_pos h1]
    exact ⟨h1, by rw [hcomm, dot3_cross3_left], by rw [hcomm, dot3_cross3_right]⟩
  · have h1' : cross3 a b = 0 := not_not.mp h1
    have hns : normSq3 (cross3 a b) = 0 := by rw [h1']; simp [normSq3]
    rw [normSq3_cross3, ha, hb, one_mul] at hns
    have hcol : b = dot3 a b • a := by
      have hdiff0 : normSq3 (b - dot3 a b • a) = 0 := by
        have hid : normSq3 (b - dot3 a b • a) =
            normSq3 b - 2 * dot3 a b * dot3 b a + dot3 a b ^ 2 * normSq3 a := by
          simp [normSq3, dot3]; ring
        rw [hid, ha, hb, hcomm b a]; linarith
      by_contra hne
      have : 0 < normSq3 (b - dot3 a b • a) := normSq3_pos_of_ne (sub_ne_zero.mpr hne)
      linarith
    have hdot_b (c : Fin 3 → ℝ) (hca : dot3 c a = 0) : dot3 c b = 0 := by
      rw [hcol]
      have hid : dot3 c (dot3 a b • a) = dot3 a b * dot3 c a := by simp [dot3]; ring
      rw [hid, hca, mul_zero]
    rw [if_neg h1]
    by_cases h2 : cross3 a ![1, 0, 0] ≠ 0
    · rw [if_pos h2]
      have hca : dot3 (cross3 a ![1, 0, 0]) a = 0 := by rw [hcomm, dot3_cross3_left]
      exact ⟨h2, hca, hdot_b _ hca⟩
    · rw [if_neg h2]
      have h2' : cross3 a ![1, 0, 0] = 0 := not_not.mp h2
      have h3 : cross3 a ![0, 1, 0] ≠ 0 := by
        intro h3'
        have ha1 : a 1 = 0 := by
          have := congr_fun h2' 2; simp [cross3] at this; linarith
        have ha2 : a 2 = 0 := by
          have := congr_fun h2' 1; simp [cross3] at this; exact this
        have ha0 : a 0 = 0 := by
          have := congr_fun h3' 2; simp [cross3] at this; linarith
        have ha_zero : normSq3 a = 0 := by simp [normSq3, ha0, ha1, ha2]
        linarith
      have hca : dot3 (cross3 a ![0, 1, 0]) a = 0 := by rw [hcomm, dot3_cross3_left]
      exact ⟨h3, hca, hdot_b _ hca⟩

private lemma exists_nat_quadratic_ne {M : ℕ} (c : Fin M → Fin 3 → ℝ) (hc : ∀ k : Fin M, c k ≠ 0) :
    ∃ t₀ : Fin (2 * M + 1), ∀ k : Fin M,
      dot3 (c k) ![1, (t₀.1 : ℝ), (t₀.1 : ℝ) ^ 2] ≠ 0 := by
  let bad : Fin M → Finset (Fin (2 * M + 1)) := fun k =>
    Finset.univ.filter fun t => dot3 (c k) ![1, (t.1 : ℝ), (t.1 : ℝ) ^ 2] = 0
  have hcard_le (k : Fin M) : (bad k).card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ (bad k).card := by omega
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (bad k).card)
    let s1 := (bad k).erase t1
    have hs1_card : s1.card = (bad k).card - 1 := Finset.card_erase_of_mem ht1
    obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
    let s2 := s1.erase t2
    have hs2_card : s2.card = s1.card - 1 := Finset.card_erase_of_mem ht2
    obtain ⟨t3, ht3⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
    have hne12 : t1 ≠ t2 := (Finset.mem_erase.mp ht2).1.symm
    have ht2_bad : t2 ∈ bad k := (Finset.mem_erase.mp ht2).2
    have hne23 : t2 ≠ t3 := (Finset.mem_erase.mp ht3).1.symm
    have ht3_s1 : t3 ∈ s1 := (Finset.mem_erase.mp ht3).2
    have hne13 : t1 ≠ t3 := (Finset.mem_erase.mp ht3_s1).1.symm
    have ht3_bad : t3 ∈ bad k := (Finset.mem_erase.mp ht3_s1).2
    have he1 : c k 0 + c k 1 * (t1.1 : ℝ) + c k 2 * (t1.1 : ℝ) ^ 2 = 0 := by
      have := (Finset.mem_filter.mp ht1).2
      simpa [dot3, add_assoc] using this
    have he2 : c k 0 + c k 1 * (t2.1 : ℝ) + c k 2 * (t2.1 : ℝ) ^ 2 = 0 := by
      have := (Finset.mem_filter.mp ht2_bad).2
      simpa [dot3, add_assoc] using this
    have he3 : c k 0 + c k 1 * (t3.1 : ℝ) + c k 2 * (t3.1 : ℝ) ^ 2 = 0 := by
      have := (Finset.mem_filter.mp ht3_bad).2
      simpa [dot3, add_assoc] using this
    have hx12 : (t2.1 : ℝ) - (t1.1 : ℝ) ≠ 0 := by
      intro h; apply hne12; ext
      have : (t1.1 : ℝ) = (t2.1 : ℝ) := by linarith
      exact_mod_cast this
    have hx13 : (t3.1 : ℝ) - (t1.1 : ℝ) ≠ 0 := by
      intro h; apply hne13; ext
      have : (t1.1 : ℝ) = (t3.1 : ℝ) := by linarith
      exact_mod_cast this
    have hx23 : (t3.1 : ℝ) - (t2.1 : ℝ) ≠ 0 := by
      intro h; apply hne23; ext
      have : (t2.1 : ℝ) = (t3.1 : ℝ) := by linarith
      exact_mod_cast this
    have hd12 : ((t2.1 : ℝ) - (t1.1 : ℝ)) * (c k 1 + c k 2 * ((t2.1 : ℝ) + (t1.1 : ℝ))) = 0 := by
      have hid : ((t2.1 : ℝ) - (t1.1 : ℝ)) * (c k 1 + c k 2 * ((t2.1 : ℝ) + (t1.1 : ℝ))) =
          (c k 0 + c k 1 * (t2.1 : ℝ) + c k 2 * (t2.1 : ℝ) ^ 2) -
          (c k 0 + c k 1 * (t1.1 : ℝ) + c k 2 * (t1.1 : ℝ) ^ 2) := by ring
      rw [hid, he2, he1, sub_self]
    have hd13 : ((t3.1 : ℝ) - (t1.1 : ℝ)) * (c k 1 + c k 2 * ((t3.1 : ℝ) + (t1.1 : ℝ))) = 0 := by
      have hid : ((t3.1 : ℝ) - (t1.1 : ℝ)) * (c k 1 + c k 2 * ((t3.1 : ℝ) + (t1.1 : ℝ))) =
          (c k 0 + c k 1 * (t3.1 : ℝ) + c k 2 * (t3.1 : ℝ) ^ 2) -
          (c k 0 + c k 1 * (t1.1 : ℝ) + c k 2 * (t1.1 : ℝ) ^ 2) := by ring
      rw [hid, he3, he1, sub_self]
    have hl12 : c k 1 + c k 2 * ((t2.1 : ℝ) + (t1.1 : ℝ)) = 0 :=
      (mul_eq_zero.mp hd12).resolve_left hx12
    have hl13 : c k 1 + c k 2 * ((t3.1 : ℝ) + (t1.1 : ℝ)) = 0 :=
      (mul_eq_zero.mp hd13).resolve_left hx13
    have hc2_mul : c k 2 * ((t3.1 : ℝ) - (t2.1 : ℝ)) = 0 := by linarith
    have hc2 : c k 2 = 0 := (mul_eq_zero.mp hc2_mul).resolve_right hx23
    have hc1 : c k 1 = 0 := by rw [hc2, zero_mul, add_zero] at hl12; exact hl12
    have hc0 : c k 0 = 0 := by rw [hc1, hc2] at he1; linarith
    apply hc k; ext i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]
  let U : Finset (Fin (2 * M + 1)) := Finset.univ.biUnion bad
  have hU_lt : U.card < (Finset.univ : Finset (Fin (2 * M + 1))).card := by
    calc U.card ≤ ∑ k : Fin M, (bad k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin M, 2 := Finset.sum_le_sum fun k _ => hcard_le k
      _ = 2 * M := by simp [mul_comm]
      _ < 2 * M + 1 := by omega
      _ = (Finset.univ : Finset (Fin (2 * M + 1))).card := (Finset.card_fin _).symm
  have hsdiff : ((Finset.univ : Finset (Fin (2 * M + 1))) \ U).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub => by
      have hle := Finset.card_le_card hsub
      omega
  obtain ⟨t₀, ht₀⟩ := hsdiff
  refine ⟨t₀, fun k hk => ?_⟩
  apply (Finset.mem_sdiff.mp ht₀).2
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hk⟩⟩

private lemma circle_to_S2_nullhomotopic
    (φ : C(Circle, {u : Fin 3 → ℝ // normSq3 u = 1})) :
    ∃ u0 : {u : Fin 3 → ℝ // normSq3 u = 1},
      Nonempty (φ.Homotopy (ContinuousMap.const Circle u0)) := by
  let h : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let q : C(ℝ, AddCircle (1 : ℝ)) := ⟨((↑) : ℝ → AddCircle (1 : ℝ)), (AddCircle.isCoveringMap_coe 1).continuous⟩
  let uR : ℝ → Fin 3 → ℝ := fun s => (φ (h (q s))).1
  have huR_cont : Continuous uR :=
    continuous_subtype_val.comp (φ.continuous.comp (h.continuous.comp q.continuous))
  have hq01 : q 1 = q 0 := by
    change ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by norm_num⟩
  have huR_01 : uR 0 = uR 1 := by simp only [uR, hq01]
  have huR_unit (s : ℝ) : normSq3 (uR s) = 1 := (φ (h (q s))).2
  have hunif : UniformContinuousOn uR (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous huR_cont.continuousOn
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif (1 / 2) (by norm_num)
  obtain ⟨M', hM'⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := M' + 1
  have hM_pos : 0 < M := Nat.succ_pos M'
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_inv : 1 / (M : ℝ) < δ := by
    have : (M : ℝ) = (M' : ℝ) + 1 := by push_cast [M]; ring
    rw [this]; exact hM'
  let hat : Fin (M + 1) → ℝ → ℝ := fun k s => max 0 (1 - |(M : ℝ) * s - (k.1 : ℝ)|)
  have hhat_cont (k : Fin (M + 1)) : Continuous (hat k) :=
    continuous_const.max (continuous_const.sub (((continuous_const.mul continuous_id).sub continuous_const).abs))
  have hhat_nn (k : Fin (M + 1)) (s : ℝ) : 0 ≤ hat k s := le_max_left _ _
  let gI : ℝ → Fin 3 → ℝ := fun s => ∑ k : Fin (M + 1), hat k s • uR ((k.1 : ℝ) / (M : ℝ))
  have hgI_cont : Continuous gI :=
    continuous_finsetSum Finset.univ fun k _ => (hhat_cont k).smul continuous_const
  have hgI_0 : gI 0 = uR 0 := by
    have h0 (k : Fin (M + 1)) : hat k 0 = if k = 0 then 1 else 0 := by
      dsimp [hat]
      rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg k.1)]
      by_cases hk : k = 0
      · rw [if_pos hk, hk]; norm_num
      · have hk1 : 1 ≤ (k.1 : ℝ) := by
          have : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
          exact_mod_cast this
        rw [if_neg hk]; exact max_eq_left (by linarith)
    simp only [gI, h0, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp
  have hgI_1 : gI 1 = uR 1 := by
    let kM : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
    have h1 (k : Fin (M + 1)) : hat k 1 = if k = kM then 1 else 0 := by
      dsimp [hat]
      rw [mul_one]
      by_cases hk : k = kM
      · rw [if_pos hk, hk]; simp [kM]
      · have hle : k.1 + 1 ≤ M := by
          have hlt := k.2
          have hne : k.1 ≠ M := fun h => hk (Fin.ext h)
          omega
        have hk_le : (k.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hle
        rw [if_neg hk, abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
    simp only [gI, h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [kM]
  have hgI_01 : gI 0 = gI 1 := by rw [hgI_0, hgI_1, huR_01]
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let gAC : AddCircle (1 : ℝ) → Fin 3 → ℝ := AddCircle.liftIco (1 : ℝ) 0 gI
  have hgAC_cont : Continuous gAC := AddCircle.liftIco_zero_continuous hgI_01 hgI_cont.continuousOn
  let gC : C(Circle, Fin 3 → ℝ) := ⟨gAC ∘ h.symm, hgAC_cont.comp h.symm.continuous⟩
  have hgI_seg (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ∃ n : Fin M,
      let α := (M : ℝ) * s - (n.1 : ℝ)
      0 ≤ α ∧ α ≤ 1 ∧
      gI s = (1 - α) • uR ((n.1 : ℝ) / (M : ℝ)) + α • uR (((n.1 : ℝ) + 1) / (M : ℝ)) ∧
      normSq3 (gI s - uR s) < 3 / 4 := by
    let nf : ℕ := min (Nat.floor ((M : ℝ) * s)) (M - 1)
    have hnf_lt : nf < M := by omega
    let n : Fin M := ⟨nf, hnf_lt⟩
    have hMs_nn : 0 ≤ (M : ℝ) * s := mul_nonneg hM_real_pos.le hs0
    have hn_le : (n.1 : ℝ) ≤ (M : ℝ) * s := by
      have h1 : nf ≤ Nat.floor ((M : ℝ) * s) := min_le_left _ _
      have h2 : (nf : ℝ) ≤ (Nat.floor ((M : ℝ) * s) : ℝ) := by exact_mod_cast h1
      exact le_trans h2 (Nat.floor_le hMs_nn)
    have hMs_le : (M : ℝ) * s ≤ (n.1 : ℝ) + 1 := by
      by_cases hfl : Nat.floor ((M : ℝ) * s) ≤ M - 1
      · have hnf_eq : nf = Nat.floor ((M : ℝ) * s) := min_eq_left hfl
        change (nf : ℝ) + 1 ≥ (M : ℝ) * s
        rw [hnf_eq]
        exact (Nat.lt_floor_add_one _).le
      · have hnf_eq : nf = M - 1 := min_eq_right (by omega)
        change (M : ℝ) * s ≤ (nf : ℝ) + 1
        rw [hnf_eq]
        have hM_cast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
        rw [hM_cast]
        nlinarith
    refine ⟨n, by linarith, by linarith, ?_, ?_⟩
    · let kn0 : Fin (M + 1) := ⟨n.1, Nat.lt_trans n.2 (Nat.lt_succ_self M)⟩
      let kn1 : Fin (M + 1) := ⟨n.1 + 1, Nat.succ_lt_succ n.2⟩
      have hk01 : kn0 ≠ kn1 := by intro heq; have := congr_arg Fin.val heq; dsimp [kn0, kn1] at this; omega
      have hhat0 : hat kn0 s = 1 - ((M : ℝ) * s - (n.1 : ℝ)) := by
        dsimp [hat, kn0]
        rw [abs_of_nonneg (by linarith)]
        exact max_eq_right (by linarith)
      have hhat1 : hat kn1 s = (M : ℝ) * s - (n.1 : ℝ) := by
        dsimp [hat, kn1]
        have hkn1_cast : ((n.1 + 1 : ℕ) : ℝ) = (n.1 : ℝ) + 1 := by push_cast; ring
        rw [hkn1_cast, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      have hhat_other (k : Fin (M + 1)) (hk0 : k ≠ kn0) (hk1 : k ≠ kn1) : hat k s = 0 := by
        have hkne0 : k.1 ≠ n.1 := fun heq => hk0 (Fin.ext heq)
        have hkne1 : k.1 ≠ n.1 + 1 := fun heq => hk1 (Fin.ext heq)
        dsimp [hat]
        rcases lt_or_gt_of_ne hkne0 with hlt | hgt
        · have hle : (k.1 : ℝ) + 1 ≤ (n.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]
          exact max_eq_left (by linarith)
        · have hge : (n.1 : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast (show n.1 + 2 ≤ k.1 by omega)
          rw [abs_of_nonpos (by linarith)]
          exact max_eq_left (by linarith)
      have hsum : gI s = hat kn0 s • uR ((kn0.1 : ℝ) / (M : ℝ)) +
          hat kn1 s • uR ((kn1.1 : ℝ) / (M : ℝ)) := by
        dsimp [gI]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kn0)]
        rw [← Finset.add_sum_erase (Finset.univ.erase kn0) _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ kn1⟩)]
        have hzero : ∑ k ∈ (Finset.univ.erase kn0).erase kn1, hat k s • uR ((k.1 : ℝ) / (M : ℝ)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk_ne1 : k ≠ kn1 := (Finset.mem_erase.mp hk).1
          have hk_ne0 : k ≠ kn0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [hhat_other k hk_ne0 hk_ne1, zero_smul]
        rw [hzero, add_zero]
      have hkn1_cast : ((kn1.1 : ℕ) : ℝ) = (n.1 : ℝ) + 1 := by dsimp [kn1]; push_cast; ring
      have hkn0_cast : (kn0.1 : ℝ) = (n.1 : ℝ) := rfl
      rw [hsum, hhat0, hhat1, hkn0_cast, hkn1_cast]
    · have hkn0_mem : (n.1 : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hM_real_pos]; exact_mod_cast n.2.le
      have hkn1_mem : ((n.1 : ℝ) + 1) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hM_real_pos]; exact_mod_cast n.2
      have hdist_le (t : ℝ) (ht_lo : -1 ≤ (M : ℝ) * t - (M : ℝ) * s)
          (ht_hi : (M : ℝ) * t - (M : ℝ) * s ≤ 1) : dist t s < δ := by
        rw [Real.dist_eq]
        refine lt_of_le_of_lt ?_ hM_inv
        have hts1 : t - s ≤ 1 / (M : ℝ) := by
          rw [le_div_iff₀ hM_real_pos]; linarith
        have hts2 : -(1 / (M : ℝ)) ≤ t - s := by
          rw [neg_le, neg_sub, le_div_iff₀ hM_real_pos]; linarith
        exact abs_le.mpr ⟨hts2, hts1⟩
      have hdist0 : dist ((n.1 : ℝ) / (M : ℝ)) s < δ := by
        refine hdist_le _ ?_ ?_
        · have : (M : ℝ) * ((n.1 : ℝ) / (M : ℝ)) = (n.1 : ℝ) := by field_simp
          rw [this]; linarith
        · have : (M : ℝ) * ((n.1 : ℝ) / (M : ℝ)) = (n.1 : ℝ) := by field_simp
          rw [this]; linarith
      have hdist1 : dist (((n.1 : ℝ) + 1) / (M : ℝ)) s < δ := by
        refine hdist_le _ ?_ ?_
        · have : (M : ℝ) * (((n.1 : ℝ) + 1) / (M : ℝ)) = (n.1 : ℝ) + 1 := by field_simp
          rw [this]; linarith
        · have : (M : ℝ) * (((n.1 : ℝ) + 1) / (M : ℝ)) = (n.1 : ℝ) + 1 := by field_simp
          rw [this]; linarith
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
      have hn0_diff : normSq3 (uR ((n.1 : ℝ) / (M : ℝ)) - uR s) < (Real.sqrt (3 / 4)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        have hpi := hδ_spec _ hkn0_mem _ hs_mem hdist0
        have hc := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hpi
        have hc0 : (uR ((n.1 : ℝ) / (M : ℝ)) 0 - uR s 0) ^ 2 < 1 / 4 := by
          have := abs_lt.mp (by simpa [Real.dist_eq] using hc 0); nlinarith
        have hc1 : (uR ((n.1 : ℝ) / (M : ℝ)) 1 - uR s 1) ^ 2 < 1 / 4 := by
          have := abs_lt.mp (by simpa [Real.dist_eq] using hc 1); nlinarith
        have hc2 : (uR ((n.1 : ℝ) / (M : ℝ)) 2 - uR s 2) ^ 2 < 1 / 4 := by
          have := abs_lt.mp (by simpa [Real.dist_eq] using hc 2); nlinarith
        simp only [normSq3, Pi.sub_apply]; linarith
      have hn1_diff : normSq3 (uR (((n.1 : ℝ) + 1) / (M : ℝ)) - uR s) < (Real.sqrt (3 / 4)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        have hpi := hδ_spec _ hkn1_mem _ hs_mem hdist1
        have hc := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hpi
        have hc0 : (uR (((n.1 : ℝ) + 1) / (M : ℝ)) 0 - uR s 0) ^ 2 < 1 / 4 := by
          have := abs_lt.mp (by simpa [Real.dist_eq] using hc 0); nlinarith
        have hc1 : (uR (((n.1 : ℝ) + 1) / (M : ℝ)) 1 - uR s 1) ^ 2 < 1 / 4 := by
          have := abs_lt.mp (by simpa [Real.dist_eq] using hc 1); nlinarith
        have hc2 : (uR (((n.1 : ℝ) + 1) / (M : ℝ)) 2 - uR s 2) ^ 2 < 1 / 4 := by
          have := abs_lt.mp (by simpa [Real.dist_eq] using hc 2); nlinarith
        simp only [normSq3, Pi.sub_apply]; linarith
      have hg_diff_eq : gI s - uR s =
          (1 - ((M : ℝ) * s - (n.1 : ℝ))) • (uR ((n.1 : ℝ) / (M : ℝ)) - uR s) +
          ((M : ℝ) * s - (n.1 : ℝ)) • (uR (((n.1 : ℝ) + 1) / (M : ℝ)) - uR s) := by
        let kn0 : Fin (M + 1) := ⟨n.1, Nat.lt_trans n.2 (Nat.lt_succ_self M)⟩
        let kn1 : Fin (M + 1) := ⟨n.1 + 1, Nat.succ_lt_succ n.2⟩
        have hk01 : kn0 ≠ kn1 := by
          intro heq; have := congr_arg Fin.val heq; dsimp [kn0, kn1] at this; omega
        have hhat0 : hat kn0 s = 1 - ((M : ℝ) * s - (n.1 : ℝ)) := by
          dsimp [hat, kn0]; rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
        have hhat1 : hat kn1 s = (M : ℝ) * s - (n.1 : ℝ) := by
          dsimp [hat, kn1]
          have hkn1_cast : ((n.1 + 1 : ℕ) : ℝ) = (n.1 : ℝ) + 1 := by push_cast; ring
          rw [hkn1_cast, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
          ring
        have hhat_other (k : Fin (M + 1)) (hk0 : k ≠ kn0) (hk1 : k ≠ kn1) : hat k s = 0 := by
          have hkne0 : k.1 ≠ n.1 := fun heq => hk0 (Fin.ext heq)
          have hkne1 : k.1 ≠ n.1 + 1 := fun heq => hk1 (Fin.ext heq)
          dsimp [hat]
          rcases lt_or_gt_of_ne hkne0 with hlt | hgt
          · have hle : (k.1 : ℝ) + 1 ≤ (n.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
          · have hge : (n.1 : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast (show n.1 + 2 ≤ k.1 by omega)
            rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)
        have hg_eq : gI s = (1 - ((M : ℝ) * s - (n.1 : ℝ))) • uR ((n.1 : ℝ) / (M : ℝ)) +
            ((M : ℝ) * s - (n.1 : ℝ)) • uR (((n.1 : ℝ) + 1) / (M : ℝ)) := by
          dsimp [gI]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kn0)]
          rw [← Finset.add_sum_erase (Finset.univ.erase kn0) _
            (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ kn1⟩)]
          have hzero : ∑ k ∈ (Finset.univ.erase kn0).erase kn1,
              hat k s • uR ((k.1 : ℝ) / (M : ℝ)) = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            rw [hhat_other k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              (Finset.mem_erase.mp hk).1, zero_smul]
          have hkn1_cast : ((kn1.1 : ℕ) : ℝ) = (n.1 : ℝ) + 1 := by dsimp [kn1]; push_cast; ring
          have hkn0_cast : (kn0.1 : ℝ) = (n.1 : ℝ) := rfl
          rw [hzero, add_zero, hhat0, hhat1, hkn0_cast, hkn1_cast]
        rw [hg_eq]
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hg_diff_eq]
      have hconv := normSq3_convex_lt (a := 1 - ((M : ℝ) * s - (n.1 : ℝ)))
        (b := (M : ℝ) * s - (n.1 : ℝ)) (r := Real.sqrt (3 / 4))
        (by linarith) (by linarith) (by ring) (Real.sqrt_pos.mpr (by norm_num)) hn0_diff hn1_diff
      rwa [Real.sq_sqrt (by norm_num)] at hconv
  have hgC_prop (z : Circle) : ∃ n : Fin M,
      (∃ α : ℝ, gC z = (1 - α) • uR ((n.1 : ℝ) / (M : ℝ)) + α • uR (((n.1 : ℝ) + 1) / (M : ℝ))) ∧
      normSq3 (gC z - (φ z).1) < 3 / 4 := by
    let a := AddCircle.equivIco (1 : ℝ) 0 (h.symm z)
    have ha_mem : a.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa [zero_add] using a.2
    have ha_0 : 0 ≤ a.1 := ha_mem.1
    have ha_1 : a.1 ≤ 1 := by linarith [ha_mem.2]
    have ha_coe : (a.1 : AddCircle (1 : ℝ)) = h.symm z := AddCircle.coe_equivIco
    have hgC_eq : gC z = gI a.1 := by
      dsimp [gC, gAC]
      rw [← ha_coe, AddCircle.liftIco_coe_apply ha_mem]
    have hz_eq : h (q a.1) = z := by
      change h (a.1 : AddCircle (1 : ℝ)) = z
      rw [ha_coe, h.apply_symm_apply]
    have huR_eq : uR a.1 = (φ z).1 := by simp only [uR, hz_eq]
    obtain ⟨n, _, _, hseg, hdiff⟩ := hgI_seg a.1 ha_0 ha_1
    refine ⟨n, ⟨(M : ℝ) * a.1 - (n.1 : ℝ), ?_⟩, ?_⟩
    · rw [hgC_eq]; exact hseg
    · rw [hgC_eq, ← huR_eq]; exact hdiff
  have hgC_ne (z : Circle) : gC z ≠ 0 := by
    intro h0
    obtain ⟨_, _, hdiff⟩ := hgC_prop z
    rw [h0, zero_sub] at hdiff
    have hneg : normSq3 (-(φ z).1) = normSq3 (φ z).1 := by simp [normSq3]
    rw [hneg, (φ z).2] at hdiff
    norm_num at hdiff
  let c : Fin M → Fin 3 → ℝ := fun k => perpPair (uR ((k.1 : ℝ) / (M : ℝ))) (uR (((k.1 : ℝ) + 1) / (M : ℝ)))
  have hc_spec (k : Fin M) :
      c k ≠ 0 ∧ dot3 (c k) (uR ((k.1 : ℝ) / (M : ℝ))) = 0 ∧ dot3 (c k) (uR (((k.1 : ℝ) + 1) / (M : ℝ))) = 0 :=
    perpPair_spec (huR_unit _) (huR_unit _)
  obtain ⟨t₀, ht₀⟩ := exists_nat_quadratic_ne c (fun k => (hc_spec k).1)
  let p₀ : Fin 3 → ℝ := ![1, (t₀.1 : ℝ), (t₀.1 : ℝ) ^ 2]
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0; have := congr_fun h0 0; norm_num [p₀] at this
  let w₀ : {u : Fin 3 → ℝ // normSq3 u = 1} := normalize3 p₀ hp₀_ne
  have hdot_w₀_ne (k : Fin M) : dot3 (c k) w₀.1 ≠ 0 := by
    dsimp [w₀, normalize3]
    have hid : dot3 (c k) ((norm3 p₀)⁻¹ • p₀) = (norm3 p₀)⁻¹ * dot3 (c k) p₀ := by
      simp [dot3]; ring
    rw [hid]
    exact mul_ne_zero (inv_ne_zero (norm3_pos_of_ne hp₀_ne).ne') (ht₀ k)
  have hgC_dot_zero (z : Circle) : ∃ k : Fin M, dot3 (c k) (gC z) = 0 := by
    obtain ⟨k, ⟨α, hseg⟩, _⟩ := hgC_prop z
    refine ⟨k, ?_⟩
    rw [hseg]
    have hlin : dot3 (c k) ((1 - α) • uR ((k.1 : ℝ) / (M : ℝ)) + α • uR (((k.1 : ℝ) + 1) / (M : ℝ))) =
        (1 - α) * dot3 (c k) (uR ((k.1 : ℝ) / (M : ℝ))) +
        α * dot3 (c k) (uR (((k.1 : ℝ) + 1) / (M : ℝ))) := by
      simp [dot3]; ring
    rw [hlin, (hc_spec k).2.1, (hc_spec k).2.2, mul_zero, mul_zero, add_zero]
  let gNorm : C(Circle, {u : Fin 3 → ℝ // normSq3 u = 1}) :=
    { toFun := fun z => normalize3 (gC z) (hgC_ne z)
      continuous_toFun := Continuous.subtype_mk
        (((continuous_norm3.comp gC.continuous).inv₀ (fun z => (norm3_pos_of_ne (hgC_ne z)).ne')).smul
          gC.continuous) _ }
  have hgNorm_ne_w₀ (z : Circle) : gNorm z ≠ w₀ := by
    intro heq
    obtain ⟨k, hk⟩ := hgC_dot_zero z
    have h1 : dot3 (c k) (gNorm z).1 = dot3 (c k) w₀.1 := by rw [heq]
    have h2 : dot3 (c k) (gNorm z).1 = (norm3 (gC z))⁻¹ * dot3 (c k) (gC z) := by
      dsimp [gNorm, normalize3]; simp [dot3]; ring
    rw [h2, hk, mul_zero] at h1
    exact hdot_w₀_ne k h1.symm
  have h1_ne (t : unitInterval) (z : Circle) : (1 - (t : ℝ)) • (φ z).1 + (t : ℝ) • gC z ≠ 0 := by
    intro h0
    set u := (φ z).1
    set d := gC z - (φ z).1
    have hrew : (1 - (t : ℝ)) • u + (t : ℝ) • gC z = u + (t : ℝ) • d := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, d]; ring
    have hns0 : normSq3 (u + (t : ℝ) • d) = 0 := by rw [← hrew, h0]; simp [normSq3]
    have hid : normSq3 (u + (t : ℝ) • d) =
        (1 + (t : ℝ) * dot3 u d) ^ 2 + (t : ℝ) ^ 2 * (normSq3 d - dot3 u d ^ 2) := by
      have hid1 : normSq3 (u + (t : ℝ) • d) = normSq3 u + 2 * (t : ℝ) * dot3 u d + (t : ℝ) ^ 2 * normSq3 d := by
        simp [normSq3, dot3]; ring
      rw [hid1, (φ z).2]; ring
    have hcs : 0 ≤ normSq3 d - dot3 u d ^ 2 := by
      have := cauchy_schwarz3 u d; rw [(φ z).2, one_mul] at this; linarith
    obtain ⟨_, _, hd_lt⟩ := hgC_prop z
    have hdot_sq : dot3 u d ^ 2 < 81 / 100 := by
      have := cauchy_schwarz3 u d; rw [(φ z).2, one_mul] at this; linarith
    have hdot_bd : -(9 / 10 : ℝ) < dot3 u d := by
      have hlt : |dot3 u d| < 9 / 10 := by
        rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
        exact sq_lt_sq.mp (by nlinarith)
      linarith [abs_lt.mp hlt]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h1t : 1 / 10 < 1 + (t : ℝ) * dot3 u d := by nlinarith
    have hpos1 : 0 < (1 + (t : ℝ) * dot3 u d) ^ 2 := by positivity
    have hpos2 : 0 ≤ (t : ℝ) ^ 2 * (normSq3 d - dot3 u d ^ 2) := by positivity
    linarith
  let H1 : φ.Homotopy gNorm :=
    { toFun := fun p => normalize3 ((1 - (p.1 : ℝ)) • (φ p.2).1 + (p.1 : ℝ) • gC p.2) (h1_ne p.1 p.2)
      continuous_toFun := by
        have hraw : Continuous fun p : unitInterval × Circle =>
            (1 - (p.1 : ℝ)) • (φ p.2).1 + (p.1 : ℝ) • gC p.2 :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (φ.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul (gC.continuous.comp continuous_snd))
        exact Continuous.subtype_mk
          (((continuous_norm3.comp hraw).inv₀ fun p => (norm3_pos_of_ne (h1_ne p.1 p.2)).ne').smul hraw) _
      map_zero_left := fun z => by
        apply Subtype.ext
        dsimp [normalize3]
        have hsum : (1 - (0 : ℝ)) • (φ z).1 + (0 : ℝ) • gC z = (φ z).1 := by
          ext i; simp
        change (norm3 ((1 - (0 : ℝ)) • (φ z).1 + (0 : ℝ) • gC z))⁻¹ •
            ((1 - (0 : ℝ)) • (φ z).1 + (0 : ℝ) • gC z) = (φ z).1
        rw [hsum]
        have hn1 : norm3 (φ z).1 = 1 := by unfold norm3; rw [(φ z).2, Real.sqrt_one]
        rw [hn1, inv_one, one_smul]
      map_one_left := fun z => by
        apply Subtype.ext
        dsimp [gNorm, normalize3]
        have hsum : (1 - (1 : ℝ)) • (φ z).1 + (1 : ℝ) • gC z = gC z := by
          ext i; simp
        change (norm3 ((1 - (1 : ℝ)) • (φ z).1 + (1 : ℝ) • gC z))⁻¹ •
            ((1 - (1 : ℝ)) • (φ z).1 + (1 : ℝ) • gC z) = (norm3 (gC z))⁻¹ • gC z
        rw [hsum] }
  let negw₀ : {u : Fin 3 → ℝ // normSq3 u = 1} := ⟨-w₀.1, by simpa [normSq3] using w₀.2⟩
  have h2_ne (t : unitInterval) (z : Circle) : (1 - (t : ℝ)) • (gNorm z).1 + (t : ℝ) • negw₀.1 ≠ 0 := by
    intro h0
    set v := (gNorm z).1
    have hrew : (1 - (t : ℝ)) • v + (t : ℝ) • (-w₀.1) = (1 - (t : ℝ)) • v + (t : ℝ) • negw₀.1 := rfl
    have hns0 : normSq3 ((1 - (t : ℝ)) • v + (t : ℝ) • (-w₀.1)) = 0 := by
      rw [hrew, h0]; simp [normSq3]
    have hid : normSq3 ((1 - (t : ℝ)) • v + (t : ℝ) • (-w₀.1)) =
        (1 - 2 * (t : ℝ)) ^ 2 + 2 * (t : ℝ) * (1 - (t : ℝ)) * (1 - dot3 v w₀.1) := by
      have hid1 : normSq3 ((1 - (t : ℝ)) • v + (t : ℝ) • (-w₀.1)) =
          (1 - (t : ℝ)) ^ 2 * normSq3 v + (t : ℝ) ^ 2 * normSq3 w₀.1 -
          2 * (t : ℝ) * (1 - (t : ℝ)) * dot3 v w₀.1 := by
        simp [normSq3, dot3]; ring
      rw [hid1, (gNorm z).2, w₀.2]; ring
    have hvw_ne : v ≠ w₀.1 := fun h => hgNorm_ne_w₀ z (Subtype.ext h)
    have hdiff_pos : 0 < normSq3 (v - w₀.1) := normSq3_pos_of_ne (sub_ne_zero.mpr hvw_ne)
    have hdot_lt : dot3 v w₀.1 < 1 := by
      have hid2 : normSq3 (v - w₀.1) = normSq3 v + normSq3 w₀.1 - 2 * dot3 v w₀.1 := by
        simp [normSq3, dot3]; ring
      rw [hid2, (gNorm z).2, w₀.2] at hdiff_pos
      linarith
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rw [hid] at hns0
    by_cases ht_half : (t : ℝ) = 1 / 2
    · rw [ht_half] at hns0; linarith
    · have hsq_pos : 0 < (1 - 2 * (t : ℝ)) ^ 2 := sq_pos_of_ne_zero (by intro heq; apply ht_half; linarith)
      have hterm2_nn : 0 ≤ 2 * (t : ℝ) * (1 - (t : ℝ)) * (1 - dot3 v w₀.1) := by
        have h1 : 0 ≤ 2 * (t : ℝ) * (1 - (t : ℝ)) := by nlinarith
        have h2 : 0 ≤ 1 - dot3 v w₀.1 := by linarith
        exact mul_nonneg h1 h2
      linarith
  let H2 : gNorm.Homotopy (ContinuousMap.const Circle negw₀) :=
    { toFun := fun p => normalize3 ((1 - (p.1 : ℝ)) • (gNorm p.2).1 + (p.1 : ℝ) • negw₀.1) (h2_ne p.1 p.2)
      continuous_toFun := by
        have hraw : Continuous fun p : unitInterval × Circle =>
            (1 - (p.1 : ℝ)) • (gNorm p.2).1 + (p.1 : ℝ) • negw₀.1 :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (gNorm.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        exact Continuous.subtype_mk
          (((continuous_norm3.comp hraw).inv₀ fun p => (norm3_pos_of_ne (h2_ne p.1 p.2)).ne').smul hraw) _
      map_zero_left := fun z => by
        apply Subtype.ext
        dsimp [normalize3]
        have hsum : (1 - (0 : ℝ)) • (gNorm z).1 + (0 : ℝ) • negw₀.1 = (gNorm z).1 := by ext i; simp
        change (norm3 ((1 - (0 : ℝ)) • (gNorm z).1 + (0 : ℝ) • negw₀.1))⁻¹ •
            ((1 - (0 : ℝ)) • (gNorm z).1 + (0 : ℝ) • negw₀.1) = (gNorm z).1
        rw [hsum]
        have hn1 : norm3 (gNorm z).1 = 1 := by unfold norm3; rw [(gNorm z).2, Real.sqrt_one]
        rw [hn1, inv_one, one_smul]
      map_one_left := fun z => by
        apply Subtype.ext
        dsimp [normalize3]
        have hsum : (1 - (1 : ℝ)) • (gNorm z).1 + (1 : ℝ) • negw₀.1 = negw₀.1 := by ext i; simp
        change (norm3 ((1 - (1 : ℝ)) • (gNorm z).1 + (1 : ℝ) • negw₀.1))⁻¹ •
            ((1 - (1 : ℝ)) • (gNorm z).1 + (1 : ℝ) • negw₀.1) = negw₀.1
        rw [hsum]
        have hn1 : norm3 negw₀.1 = 1 := by unfold norm3; rw [negw₀.2, Real.sqrt_one]
        rw [hn1, inv_one, one_smul] }
  exact ⟨negw₀, ⟨H1.trans H2⟩⟩

private lemma exceptional_not_manifold :
    ¬ ∃ (U : TopologicalSpace.Opens (spectra 4))
        (W : TopologicalSpace.Opens {v : Fin 3 → ℝ | 0 ≤ v 0}),
      p_exc ∈ U ∧ Nonempty (U ≃ₜ W) := by
  rintro ⟨U, W, hpU, ⟨φ⟩⟩
  let qH : {v : Fin 3 → ℝ | 0 ≤ v 0} := (φ ⟨p_exc, hpU⟩).1
  let q0 : Fin 3 → ℝ := qH.1
  have hq0_nn : 0 ≤ q0 0 := qH.2
  let VW : Set W := φ.symm ⁻¹' {u : U | u.1 ∈ B_eps}
  have hVW_open : IsOpen VW :=
    (isOpen_B_eps.preimage continuous_subtype_val).preimage φ.symm.continuous
  let VH : Set {v : Fin 3 → ℝ | 0 ≤ v 0} := Subtype.val '' VW
  have hVH_open : IsOpen VH := W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hVW_open
  obtain ⟨S, hS_open, hS_eq⟩ := isOpen_induced_iff.mp hVH_open
  have hqH_VH : qH ∈ VH := by
    refine ⟨φ ⟨p_exc, hpU⟩, ?_, rfl⟩
    change (φ.symm (φ ⟨p_exc, hpU⟩)).1 ∈ B_eps
    rw [φ.symm_apply_apply]
    intro k; simp [p_exc, d4, exceptional, idx4]
  have hq0_S : q0 ∈ S := by
    have : qH ∈ (Subtype.val ⁻¹' S : Set {v : Fin 3 → ℝ | 0 ≤ v 0}) := hS_eq ▸ hqH_VH
    exact this
  obtain ⟨r0, hr0, hr0_spec⟩ := Metric.isOpen_iff.mp hS_open q0 hq0_S
  let r : ℝ := if 0 < q0 0 then min r0 (q0 0) else r0
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with hq
    · exact lt_min hr0 hq
    · exact hr0
  have hr_le : r ≤ r0 := by
    dsimp [r]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hr_q0 (hq : 0 < q0 0) : r ≤ q0 0 := by dsimp [r]; rw [if_pos hq]; exact min_le_right _ _
  have hball_S (v : Fin 3 → ℝ) (hv : normSq3 (v - q0) < r ^ 2) : v ∈ S := by
    apply hr0_spec
    refine (dist_pi_lt_iff hr0).mpr fun i => ?_
    rw [Real.dist_eq]
    have hisq : (v i - q0 i) ^ 2 ≤ normSq3 (v - q0) := by
      fin_cases i <;> dsimp [normSq3, Pi.sub_apply] <;> nlinarith [sq_nonneg (v 0 - q0 0),
        sq_nonneg (v 1 - q0 1), sq_nonneg (v 2 - q0 2)]
    have hlt : (v i - q0 i) ^ 2 < r0 ^ 2 := by nlinarith
    have habs : |v i - q0 i| < |r0| := sq_lt_sq.mp hlt
    rwa [abs_of_pos hr0] at habs
  have hball_W (v : Fin 3 → ℝ) (hv0 : 0 ≤ v 0) (hv : normSq3 (v - q0) < r ^ 2) :
      ∃ hvW : (⟨v, hv0⟩ : {w : Fin 3 → ℝ | 0 ≤ w 0}) ∈ W,
        (φ.symm ⟨⟨v, hv0⟩, hvW⟩).1 ∈ B_eps := by
    have hv_VH : (⟨v, hv0⟩ : {w : Fin 3 → ℝ | 0 ≤ w 0}) ∈ VH := by
      rw [← hS_eq]; exact hball_S v hv
    rcases hv_VH with ⟨w, hwVW, hw_eq⟩
    have hwW : (⟨v, hv0⟩ : {w : Fin 3 → ℝ | 0 ≤ w 0}) ∈ W := by
      rw [← hw_eq]; exact w.2
    refine ⟨hwW, ?_⟩
    have hweq' : (⟨⟨v, hv0⟩, hwW⟩ : W) = w := Subtype.ext hw_eq.symm
    rw [hweq']
    exact hwVW
  let U0 : Set U := {u : U | u.1 ∈ B_eps ∧ normSq3 ((φ u).1.1 - q0) < r ^ 2 / 4}
  have hU0_open : IsOpen U0 :=
    (isOpen_B_eps.preimage continuous_subtype_val).inter
      ((isOpen_Iio).preimage ((continuous_normSq3.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp φ.continuous)).sub
          continuous_const))))
  let VU : Set (spectra 4) := Subtype.val '' U0
  have hVU_open : IsOpen VU := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hU0_open
  obtain ⟨T, hT_open, hT_eq⟩ := isOpen_induced_iff.mp hVU_open
  have hex_T : exceptional ∈ T := by
    have hp_mem : p_exc ∈ VU := by
      refine ⟨⟨p_exc, hpU⟩, ⟨?_, ?_⟩, rfl⟩
      · intro k; simp [p_exc, d4, exceptional, idx4]
      · have hqeq : (φ ⟨p_exc, hpU⟩).1.1 - q0 = 0 := sub_self q0
        rw [hqeq]; simp [normSq3]; positivity
    rwa [← hT_eq] at hp_mem
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.isOpen_iff.mp hT_open exceptional hex_T
  let ε : ℝ := min (1 / 200) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 / 120 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_delta : ε ≤ δ / 2 := min_le_right _ _
  have hgamma_U (z : Circle) : ∃ hzU : (gammaLoop ε hε0 hε1 z).1 ∈ U,
      normSq3 ((φ ⟨(gammaLoop ε hε0 hε1 z).1, hzU⟩).1.1 - q0) < r ^ 2 / 4 := by
    have hdist : dist ((gammaLoop ε hε0 hε1 z).1.1) exceptional < δ := by
      refine (dist_pi_lt_iff hδ).mpr fun i => ?_
      rw [Real.dist_eq]
      set x := (z : ℂ).re
      set y := (z : ℂ).im
      have hxy : x ^ 2 + y ^ 2 = 1 := by
        have := Circle.normSq_coe z; rw [Complex.normSq_apply, ← sq, ← sq] at this; exact this
      have hx1 : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y]
      have hy1 : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x]
      have hbd1 : |ε * x| ≤ ε := by rw [abs_mul, abs_of_pos hε0]; nlinarith
      have hbd2 : |ε * y / 4| ≤ ε / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hε0]; nlinarith
      have hsum_bd : |ε * x| + |ε * y / 4| < δ := by linarith
      have hgv : (gammaLoop ε hε0 hε1 z).1.1 =
          if 0 ≤ y then gammaVec1 ε x y else gammaVec2 ε x y := by
        dsimp [gammaLoop, gammaLoopFun]
        split_ifs <;> rfl
      rw [hgv]
      by_cases hy : 0 ≤ y
      · rw [if_pos hy]
        fin_cases i
        · change |1 / 12 + ε * x - ((0 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 1 / 12 + ε * x - ((0 : ℕ) + 1 : ℝ) / 12 = ε * x by norm_num]; linarith
        · change |2 / 12 - ε * x - ε * y / 4 - ((1 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 2 / 12 - ε * x - ε * y / 4 - ((1 : ℕ) + 1 : ℝ) / 12 = -(ε * x + ε * y / 4) by norm_num; ring,
            abs_neg]
          exact lt_of_le_of_lt (abs_add_le _ _) hsum_bd
        · change |3 / 12 + ε * y / 4 - ((2 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 3 / 12 + ε * y / 4 - ((2 : ℕ) + 1 : ℝ) / 12 = ε * y / 4 by norm_num]; linarith
        · change |4 / 12 + ε * x + ε * y / 4 - ((3 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 4 / 12 + ε * x + ε * y / 4 - ((3 : ℕ) + 1 : ℝ) / 12 = ε * x + ε * y / 4 by norm_num; ring]
          exact lt_of_le_of_lt (abs_add_le _ _) hsum_bd
        · change |5 / 12 - ε * x - ((4 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 5 / 12 - ε * x - ((4 : ℕ) + 1 : ℝ) / 12 = -(ε * x) by norm_num, abs_neg]; linarith
        · change |6 / 12 - ((5 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show (6 / 12 - ((5 : ℕ) + 1 : ℝ) / 12 : ℝ) = 0 by norm_num, abs_zero]; exact hδ
      · rw [if_neg hy]
        fin_cases i
        · change |1 / 12 + ε * x - ((0 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 1 / 12 + ε * x - ((0 : ℕ) + 1 : ℝ) / 12 = ε * x by norm_num]; linarith
        · change |2 / 12 - ε * x - ((1 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 2 / 12 - ε * x - ((1 : ℕ) + 1 : ℝ) / 12 = -(ε * x) by norm_num, abs_neg]; linarith
        · change |3 / 12 - ((2 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show (3 / 12 - ((2 : ℕ) + 1 : ℝ) / 12 : ℝ) = 0 by norm_num, abs_zero]; exact hδ
        · change |4 / 12 + ε * x + ε * y / 4 - ((3 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 4 / 12 + ε * x + ε * y / 4 - ((3 : ℕ) + 1 : ℝ) / 12 = ε * x + ε * y / 4 by norm_num; ring]
          exact lt_of_le_of_lt (abs_add_le _ _) hsum_bd
        · change |5 / 12 - ε * x - ε * y / 4 - ((4 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 5 / 12 - ε * x - ε * y / 4 - ((4 : ℕ) + 1 : ℝ) / 12 = -(ε * x + ε * y / 4) by norm_num; ring,
            abs_neg]
          exact lt_of_le_of_lt (abs_add_le _ _) hsum_bd
        · change |6 / 12 + ε * y / 4 - ((5 : ℕ) + 1 : ℝ) / 12| < δ
          rw [show 6 / 12 + ε * y / 4 - ((5 : ℕ) + 1 : ℝ) / 12 = ε * y / 4 by norm_num]; linarith
    have hmem_VU : (gammaLoop ε hε0 hε1 z).1 ∈ VU := by
      rw [← hT_eq]; exact hδ_spec hdist
    rcases hmem_VU with ⟨u, hu0, hueq⟩
    have hzU : (gammaLoop ε hε0 hε1 z).1 ∈ U := by rw [← hueq]; exact u.2
    refine ⟨hzU, ?_⟩
    have hueq' : (⟨(gammaLoop ε hε0 hε1 z).1, hzU⟩ : U) = u := Subtype.ext hueq.symm
    rw [hueq']; exact hu0.2
  let E_punct := {v : Fin 3 → ℝ // 0 ≤ v 0 ∧ normSq3 (v - q0) < r ^ 2 ∧ v ≠ q0}
  let backMap : C(E_punct, X_punct) :=
    { toFun := fun v =>
        let hb := hball_W v.1 v.2.1 v.2.2.1
        ⟨(φ.symm ⟨⟨v.1, v.2.1⟩, hb.1⟩).1, hb.2, fun heq => by
          apply v.2.2.2
          have hu : φ.symm ⟨⟨v.1, v.2.1⟩, hb.1⟩ = ⟨p_exc, hpU⟩ := Subtype.ext heq
          have hw := congr_arg φ hu
          rw [φ.apply_symm_apply] at hw
          exact congr_arg (fun w : W => w.1.1) hw⟩
      continuous_toFun := by
        let inner : C(E_punct, W) :=
          { toFun := fun v => ⟨⟨v.1, v.2.1⟩, (hball_W v.1 v.2.1 v.2.2.1).1⟩
            continuous_toFun := Continuous.subtype_mk
              (Continuous.subtype_mk continuous_subtype_val _) _ }
        exact Continuous.subtype_mk
          (continuous_subtype_val.comp (φ.symm.continuous.comp inner.continuous)) _ }
  let η : C(Circle, E_punct) :=
    { toFun := fun z =>
        let hzU := (hgamma_U z).1
        let y := (φ ⟨(gammaLoop ε hε0 hε1 z).1, hzU⟩).1
        ⟨y.1, y.2, by nlinarith [(hgamma_U z).2, hr_pos], fun heq => by
          apply (gammaLoop ε hε0 hε1 z).2.2
          have hw : φ ⟨(gammaLoop ε hε0 hε1 z).1, hzU⟩ = φ ⟨p_exc, hpU⟩ :=
            Subtype.ext (Subtype.ext heq)
          exact congr_arg Subtype.val (φ.injective hw)⟩
      continuous_toFun := by
        let liftU : C(Circle, U) :=
          { toFun := fun z => ⟨(gammaLoop ε hε0 hε1 z).1, (hgamma_U z).1⟩
            continuous_toFun := Continuous.subtype_mk
              (continuous_subtype_val.comp (gammaLoop ε hε0 hε1).continuous) _ }
        exact Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_subtype_val.comp (φ.continuous.comp liftU.continuous))) _ }
  have hcomp_eq : backMap.comp η = gammaLoop ε hε0 hε1 := by
    ext z i
    let u0 : U := ⟨(gammaLoop ε hε0 hε1 z).1, (hgamma_U z).1⟩
    let w0 : W := φ u0
    have hw : (⟨⟨w0.1.1, w0.1.2⟩, (hball_W w0.1.1 w0.1.2 (η z).2.2.1).1⟩ : W) = w0 :=
      Subtype.ext (Subtype.ext rfl)
    change (φ.symm ⟨⟨w0.1.1, w0.1.2⟩, (hball_W w0.1.1 w0.1.2 (η z).2.2.1).1⟩).1.1 i = u0.1.1 i
    rw [hw, φ.symm_apply_apply]
  have hη_null : ∃ v0 : E_punct, Nonempty (η.Homotopy (ContinuousMap.const Circle v0)) := by
    by_cases hq0_eq : q0 0 = 0
    · let v0_raw : Fin 3 → ℝ := fun i => if i = 0 then r / 2 else q0 i
      have hv0_nn : 0 ≤ v0_raw 0 := by dsimp [v0_raw]; positivity
      have hv0_diff : normSq3 (v0_raw - q0) = (r / 2) ^ 2 := by
        simp [normSq3, v0_raw, hq0_eq]
      have hv0_ball : normSq3 (v0_raw - q0) < r ^ 2 := by rw [hv0_diff]; nlinarith
      have hv0_ne : v0_raw ≠ q0 := by
        intro heq
        have := congr_fun heq 0; dsimp [v0_raw] at this; linarith
      let v0 : E_punct := ⟨v0_raw, hv0_nn, hv0_ball, hv0_ne⟩
      refine ⟨v0, ⟨{
        toFun := fun p =>
          let t := (p.1 : ℝ)
          let w := (1 - t) • (η p.2).1 + t • v0_raw
          ⟨w,
            by
              have h1 : 0 ≤ (1 - t) * (η p.2).1 0 := mul_nonneg (sub_nonneg.mpr p.1.2.2) (η p.2).2.1
              have h2 : 0 ≤ t * v0_raw 0 := mul_nonneg p.1.2.1 hv0_nn
              dsimp [w]; linarith,
            by
              have hrew : w - q0 = (1 - t) • ((η p.2).1 - q0) + t • (v0_raw - q0) := by
                ext i; simp [w]; ring
              rw [hrew]
              exact normSq3_convex_lt (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring) hr_pos
                (η p.2).2.2.1 hv0_ball,
            fun heq => by
              by_cases ht0 : t = 0
              · apply (η p.2).2.2.2
                have hw : w = (η p.2).1 := by
                  ext i; simp [w, ht0]
                rwa [← hw]
              · have ht_pos : 0 < t := lt_of_le_of_ne p.1.2.1 (Ne.symm ht0)
                have h0 : w 0 = q0 0 := congr_fun heq 0
                have h1 : 0 ≤ (1 - t) * (η p.2).1 0 := mul_nonneg (sub_nonneg.mpr p.1.2.2) (η p.2).2.1
                have h2 : 0 < t * (r / 2) := by positivity
                dsimp [w, v0_raw] at h0
                linarith⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (η.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _
        map_zero_left := fun z => by apply Subtype.ext; ext i; simp
        map_one_left := fun z => by apply Subtype.ext; ext i; simp [v0] }⟩⟩
    · have hq0_pos : 0 < q0 0 := lt_of_le_of_ne hq0_nn (Ne.symm hq0_eq)
      have hrq : r ≤ q0 0 := hr_q0 hq0_pos
      let toE : C({u : Fin 3 → ℝ // normSq3 u = 1}, E_punct) :=
        { toFun := fun u => ⟨q0 + (r / 2) • u.1,
            by
              have hu0 : (u.1 0) ^ 2 ≤ 1 := by
                have := u.2; dsimp [normSq3] at this; nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2)]
              have hu0_ge : -1 ≤ u.1 0 := by
                by_contra hlt
                push Not at hlt
                nlinarith
              dsimp; nlinarith,
            by
              have hid : normSq3 ((q0 + (r / 2) • u.1) - q0) = (r / 2) ^ 2 * normSq3 u.1 := by
                simp [normSq3]; ring
              rw [hid, u.2]; nlinarith,
            fun heq => by
              have hsmul : (r / 2) • u.1 = 0 := by
                have := sub_eq_zero.mpr heq
                simpa using this
              have hns : normSq3 ((r / 2) • u.1) = 0 := by rw [hsmul]; simp [normSq3]
              rw [normSq3_smul, u.2, mul_one] at hns
              nlinarith⟩
          continuous_toFun := Continuous.subtype_mk
            (Continuous.add continuous_const
              (Continuous.const_smul (continuous_subtype_val : Continuous fun u :
                {u : Fin 3 → ℝ // normSq3 u = 1} => u.1) (r / 2))) _ }
      let radialMap : C(Circle, {u : Fin 3 → ℝ // normSq3 u = 1}) :=
        { toFun := fun z => normalize3 ((η z).1 - q0) (sub_ne_zero.mpr (η z).2.2.2)
          continuous_toFun := by
            have hraw : Continuous fun z : Circle => (η z).1 - q0 :=
              (continuous_subtype_val.comp η.continuous).sub continuous_const
            exact Continuous.subtype_mk
              (((continuous_norm3.comp hraw).inv₀ fun z =>
                (norm3_pos_of_ne (sub_ne_zero.mpr (η z).2.2.2)).ne').smul hraw) _ }
      have hrad_hom : Nonempty (η.Homotopy (toE.comp radialMap)) := by
        refine ⟨{
          toFun := fun p =>
            let t := (p.1 : ℝ)
            let v := (η p.2).1 - q0
            have hv_ne : v ≠ 0 := sub_ne_zero.mpr (η p.2).2.2.2
            have hv_norm_pos : 0 < norm3 v := norm3_pos_of_ne hv_ne
            have hv_norm_lt : norm3 v < r :=
              (abs_lt_of_sq_lt_sq' (by rw [norm3_sq]; exact (η p.2).2.2.1) hr_pos.le).2
            let c : ℝ := (1 - t) + t * ((r / 2) / norm3 v)
            have hc_pos : 0 < c := by
              by_cases ht0 : t = 0
              · rw [show c = 1 by simp [c, ht0]]; norm_num
              · have ht_pos : 0 < t := lt_of_le_of_ne p.1.2.1 (Ne.symm ht0)
                have h1 : 0 ≤ 1 - t := sub_nonneg.mpr p.1.2.2
                have h2 : 0 < (r / 2) / norm3 v := by positivity
                nlinarith
            have hcn_lt : c * norm3 v < r := by
              have hc_mul : c * norm3 v = (1 - t) * norm3 v + t * (r / 2) := by
                dsimp [c]; field_simp
              rw [hc_mul]
              have h1 : (1 - t) * norm3 v ≤ (1 - t) * r :=
                mul_le_mul_of_nonneg_left hv_norm_lt.le (sub_nonneg.mpr p.1.2.2)
              nlinarith [p.1.2.1, p.1.2.2]
            have hns_lt : normSq3 (c • v) < r ^ 2 := by
              rw [normSq3_smul, ← norm3_sq v, ← mul_pow]
              have hnn : 0 ≤ c * norm3 v := mul_nonneg hc_pos.le hv_norm_pos.le
              exact pow_lt_pow_left₀ hcn_lt hnn (by norm_num)
            have hv0_bd : |c * v 0| < r := by
              have hsq : (c * v 0) ^ 2 ≤ normSq3 (c • v) := by
                dsimp [normSq3]; nlinarith [sq_nonneg (c * v 1), sq_nonneg (c * v 2)]
              have hsq_lt : (c * v 0) ^ 2 < r ^ 2 := lt_of_le_of_lt hsq hns_lt
              rwa [← abs_of_pos hr_pos, ← sq_lt_sq]
            ⟨q0 + c • v,
              by have := (abs_lt.mp hv0_bd).1; dsimp; linarith,
              by simpa [sub_eq_add_neg] using hns_lt,
              fun heq => by
                have hzero : c • v = 0 := by have := sub_eq_zero.mpr heq; simpa using this
                have hns0 : normSq3 (c • v) = 0 := by rw [hzero]; simp [normSq3]
                rw [normSq3_smul] at hns0
                have hpos_ns : 0 < c ^ 2 * normSq3 v :=
                  mul_pos (sq_pos_of_ne_zero hc_pos.ne') (normSq3_pos_of_ne hv_ne)
                linarith⟩
          continuous_toFun := by
            have hv_cont : Continuous fun p : unitInterval × Circle => (η p.2).1 - q0 :=
              (continuous_subtype_val.comp (η.continuous.comp continuous_snd)).sub continuous_const
            have hc_cont : Continuous fun p : unitInterval × Circle =>
                (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((r / 2) / norm3 ((η p.2).1 - q0)) :=
              (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
                ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_const.div (continuous_norm3.comp hv_cont) fun p =>
                    (norm3_pos_of_ne (sub_ne_zero.mpr (η p.2).2.2.2)).ne'))
            exact Continuous.subtype_mk (continuous_const.add (hc_cont.smul hv_cont)) _
          map_zero_left := fun z => by
            apply Subtype.ext; ext i; simp
          map_one_left := fun z => by
            apply Subtype.ext; ext i
            have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
            simp only [ContinuousMap.comp_apply, toE, radialMap, normalize3, ContinuousMap.coe_mk,
              h1, sub_self, zero_add, one_mul, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]
            ring }⟩
      obtain ⟨u0, hu0⟩ := circle_to_S2_nullhomotopic radialMap
      refine ⟨toE u0, ⟨(hrad_hom.some).trans ((ContinuousMap.Homotopy.refl toE).comp hu0.some)⟩⟩
  obtain ⟨v0, hη_null⟩ := hη_null
  have hcomp_null : ContinuousMap.Homotopic (psiMap.comp (gammaLoop ε hε0 hε1))
      (ContinuousMap.const Circle ((psiMap.comp backMap) v0)) := by
    rw [← hcomp_eq]
    have h1 : ContinuousMap.Homotopic ((psiMap.comp backMap).comp η)
        ((psiMap.comp backMap).comp (ContinuousMap.const Circle v0)) :=
      (ContinuousMap.Homotopic.refl (psiMap.comp backMap)).comp hη_null
    exact h1
  have hid_null : ContinuousMap.Homotopic (ContinuousMap.id Circle)
      (ContinuousMap.const Circle ((psiMap.comp backMap) v0)) :=
    (ContinuousMap.Homotopic.symm (psi_comp_gamma_homotopic_id ε hε0 hε1)).trans hcomp_null
  exact no_nullhomotopy_id_circle ⟨(psiMap.comp backMap) v0, hid_null⟩

end Part3

end OMA.Proof_mo_164861

theorem OMA.solution : type_of% @OMA.S_mo_164861.main :=
  ⟨OMA.Proof_mo_164861.part1_polyhedral_union,
   OMA.Proof_mo_164861.spectra3_equiv_gapTriangle,
   ⟨OMA.Proof_mo_164861.exceptional_mem_spectra4,
    OMA.Proof_mo_164861.exceptional_not_manifold⟩⟩
