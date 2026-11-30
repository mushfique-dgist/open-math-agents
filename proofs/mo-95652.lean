import OMAStatements.S_mo_95652

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace OMA.S_mo_95652

private abbrev k := AlgebraicClosure (ZMod 2)
private abbrev A := curve.CoordinateRing

private theorem unramified : Algebra.FormallyUnramified k[X] A := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f g heq
  let t := AdjoinRoot.root curve.polynomial
  have rel (u : A →ₐ[k[X]] B) :
      u t ^ 2 + u t - algebraMap k[X] B (X ^ 3) = 0 := by
    simpa [curve, Affine.polynomial, t, k] using! AdjoinRoot.aeval_algHom_eq_zero curve.polynomial u
  have hmem : f t - g t ∈ I := Ideal.Quotient.eq.mp (AlgHom.congr_fun heq t)
  have hsq : (f t - g t) ^ 2 = 0 := by
    have h := Ideal.mul_mem_mul hmem hmem
    rwa [← sq, ← sq, hI, Ideal.mem_bot] at h
  have htwo : (2 : B) = 0 := by
    simpa only [map_ofNat, map_zero] using! congrArg (algebraMap k[X] B) (CharTwo.two_eq_zero (R := k[X]))
  apply AdjoinRoot.algHom_ext
  apply sub_eq_zero.mp
  change f t - g t = 0
  linear_combination rel f - rel g - hsq - (f t - g t) * g t * htwo

private theorem dedekind : IsDedekindDomain A := by
  classical
  let : Module.Finite k[X] A := Module.Finite.of_basis (CoordinateRing.basis curve)
  let : Algebra.FormallyUnramified k[X] A := unramified
  exact isDedekindDomain.of_formallyUnramified k[X] A


private theorem infinite_classes : Infinite (ClassGroup A) := by
  classical
  have h (y : k) : ∃ x : k, curve.Nonsingular x y := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 + y) (n := 3) (by decide)
    refine ⟨x, (curve.nonsingular_iff' x y).mpr ⟨?_, Or.inr ?_⟩⟩
    · simpa [Affine.equation_iff, curve] using hx.symm
    · simp [CharTwo.two_eq_zero (R := k)]
  let P (y : k) : curve.Point := .some (h y).choose y (h y).choose_spec
  have hinj : Function.Injective P := by
    intro y z e
    exact (Affine.Point.some.inj e).2
  exact Infinite.of_injective (fun y => Affine.Point.toClass (P y)) (Affine.Point.toClass_injective.comp hinj)

end OMA.S_mo_95652

theorem OMA.solution : type_of% @OMA.S_mo_95652.main :=
  ⟨OMA.S_mo_95652.dedekind, OMA.S_mo_95652.infinite_classes⟩
