import OMAStatements.S_mo_394762

open scoped BigOperators
open InnerProductSpace

section

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem rieszRepresentative [CompleteSpace H] (φ : H →L[𝕜] 𝕜) :
    ∃! r : H, ∀ x : H, φ x = inner 𝕜 r x := by
  obtain ⟨r, rfl⟩ := (toDual 𝕜 H).surjective φ
  refine ⟨r, fun _ => rfl, fun s hs => ?_⟩
  apply (toDual 𝕜 H).injective
  exact ContinuousLinearMap.ext fun x => (hs x).symm

private theorem existsPairingOne {z : H} (hz : z ≠ 0) :
    ∃ u : H, inner 𝕜 u z = 1 := by
  refine ⟨(starRingEnd 𝕜 (inner 𝕜 z z)⁻¹) • z, ?_⟩
  simp only [inner_smul_left, starRingEnd_apply, star_star]
  exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hz)

private theorem rankOneAction (A : Subalgebra 𝕜 (H →L[𝕜] H))
    (hA : ∀ y u : H, rankOne 𝕜 y u ∈ A) [Nontrivial H] :
    IsSimpleModule A H ∧ ∀ f : Module.End A H, ∃ c : 𝕜, ∀ x : H, f x = c • x := by
  constructor
  · apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
    refine ⟨inferInstance, fun z hz y => ?_⟩
    obtain ⟨u, hu⟩ := existsPairingOne (𝕜 := 𝕜) hz
    refine ⟨⟨rankOne 𝕜 y u, hA y u⟩, ?_⟩
    change inner 𝕜 u z • y = y
    rw [hu, one_smul]
  · intro f
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    obtain ⟨u, hu⟩ := existsPairingOne (𝕜 := 𝕜) hz
    refine ⟨inner 𝕜 u (f z), fun x => ?_⟩
    let T : A := ⟨rankOne 𝕜 x u, hA x u⟩
    have hT : T • z = x := by
      change inner 𝕜 u z • x = x
      rw [hu, one_smul]
    calc
      f x = f (T • z) := by rw [hT]
      _ = T • f z := f.map_smul T z
      _ = inner 𝕜 u (f z) • x := rfl

private theorem rieszCoordinates {n : ℕ} {x : Fin n → H} (hx : LinearIndependent 𝕜 x) :
    ∃ u : Fin n → Submodule.span 𝕜 (Set.range x),
      ∀ i j, inner 𝕜 (u i : H) (x j) = if i = j then 1 else 0 := by
  let V := Submodule.span 𝕜 (Set.range x)
  let b : Module.Basis (Fin n) 𝕜 V := Module.Basis.span hx
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let φ (i : Fin n) : V →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap (b.coord i)
  choose u hu using fun i => (rieszRepresentative (φ i)).exists
  refine ⟨u, fun i j => ?_⟩
  calc
    inner 𝕜 (u i : H) (x j) = inner 𝕜 (u i) (b j) := by
      change inner 𝕜 (u i : H) (x j) = inner 𝕜 (u i : H) (b j : H)
      rw [Module.Basis.coe_span_apply]
    _ = φ i (b j) := (hu i (b j)).symm
    _ = if i = j then 1 else 0 := by
      change b.repr (b j) i = _
      rw [b.repr_self_apply]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]

end

theorem OMA.solution : type_of% @OMA.S_mo_394762.main := by
  refine ⟨fun R U _ _ _ _ φ X => jacobson_density φ X, ?_⟩
  intro 𝕜 H _ _ _ _
  refine ⟨rieszRepresentative, ?_⟩
  intro A hA
  refine ⟨fun _ => rankOneAction A hA, ?_⟩
  intro n x hx
  obtain ⟨u, hu⟩ := rieszCoordinates hx
  refine ⟨u, hu, fun y => ⟨A.sum_mem (fun i _ => hA (y i) (u i)), fun j => ?_⟩⟩
  simp [sum_apply, rankOne_apply, hu, ite_smul]
