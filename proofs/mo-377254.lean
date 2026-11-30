import OMAStatements.S_mo_377254

namespace OMA.S_mo_377254

open MvPolynomial

variable {m : ℕ} {n : Fin m → ℕ}

private def flatten (n : Fin m → ℕ) : Blocks n ≃ₗ[ℂ] (Entry n → ℂ) where
  toFun v c := v c.1 c.2.1 c.2.2
  invFun w i j k := w ⟨i,j,k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dimension (n : Fin m → ℕ) :
    Module.finrank ℂ (Blocks n) = Fintype.card (Entry n) :=
  (flatten n).finrank_eq.trans (Module.finrank_pi ℂ)

private def rows (v : Entry n → Blocks n) : Matrix (Entry n) (Entry n) ℂ :=
  fun a => flatten n (v a)

private theorem independent_iff (v : Entry n → Blocks n) :
    LinearIndependent ℂ v ↔ (rows v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact ((flatten n).toLinearMap.linearIndependent_iff (LinearEquiv.ker _) (v := v)).symm

private theorem proper_iff_zero {σ : Type} [Finite σ] (S : Set (MvPolynomial σ ℚ)) :
    Ideal.span S ≠ ⊤ ↔ ∃ x : σ → ℂ, ∀ p ∈ S, aeval x p = 0 := by
  constructor
  · intro h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    subst M
    exact ⟨x, fun p hp => (mem_vanishingIdeal_singleton_iff x p).mp
      (hle (Ideal.subset_span hp))⟩
  · rintro ⟨x, hx⟩
    have hle : Ideal.span S ≤ RingHom.ker (aeval (R := ℚ) x) :=
      Ideal.span_le.mpr hx
    exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) hle

private def values (x : Vars n → ℂ) : Entry n → Blocks n :=
  fun a i j k => x (some (a, ⟨i,j,k⟩))

private theorem eval_det (x : Vars n → ℂ) :
    aeval x (genericRows n).det = (rows (values x)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext a c
  exact aeval_X _ _

private theorem on_union {α : Type} (S T : Set α) (P : α → Prop) :
    (∀ p ∈ S ∪ T, P p) ↔ (∀ p ∈ S, P p) ∧ (∀ p ∈ T, P p) :=
  ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
   fun ⟨h, k⟩ p hp => hp.elim (h p) (k p)⟩

private theorem zero_iff (e : Entry n) (t : Entry n → Entry n → Entry n)
    (x : Vars n → ℂ) :
    (∀ p ∈ equations n e t, aeval x p = 0) ↔
      (x none * (rows (values x)).det = 1 ∧
       values x e = 1 ∧ ∀ a b, values x (t a b) = values x a * values x b) := by
  have hif (p : Prop) [Decidable p] :
      aeval (R := ℚ) x (if p then 1 else 0) = (if p then 1 else 0) := by
    split <;> simp
  simp only [equations, on_union, Set.mem_singleton_iff, forall_eq,
    Set.forall_mem_range, map_sub, map_mul, map_one, eval_det, aeval_X,
    sub_eq_zero, map_sum, hif, Prod.forall]
  have hX (a c : Entry n) : aeval x (genericRows n a c) = x (some (a,c)) := aeval_X _ _
  simp only [hX]
  constructor
  · rintro ⟨⟨hd, he⟩, ht⟩
    refine ⟨hd, ?_, ?_⟩
    · funext i j k
      change x (some (e, ⟨i,j,k⟩)) = (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) j k
      rw [Matrix.one_apply]
      exact he ⟨i,j,k⟩
    · intro a b
      funext i j k
      exact (ht a b ⟨i,j,k⟩).trans (Matrix.mul_apply (M := values x a i) (N := values x b i) (i := j) (k := k)).symm
  · rintro ⟨hd, he, ht⟩
    refine ⟨⟨hd, ?_⟩, ?_⟩
    · intro c
      exact (congrArg (fun v : Blocks n => v c.1 c.2.1 c.2.2) he).trans Matrix.one_apply
    · intro a b c
      exact (congrArg (fun v : Blocks n => v c.1 c.2.1 c.2.2) (ht a b)).trans
        (Matrix.mul_apply ..)

private theorem proper_iff_family (e : Entry n) (t : Entry n → Entry n → Entry n) :
    Ideal.span (equations n e t) ≠ ⊤ ↔
      ∃ v : Entry n → Blocks n, LinearIndependent ℂ v ∧ v e = 1 ∧
        ∀ a b, v (t a b) = v a * v b := by
  rw [proper_iff_zero]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hd, he, ht⟩ := (zero_iff e t x).mp hx
    exact ⟨values x, (independent_iff _).mpr (right_ne_zero_of_mul_eq_one hd), he, ht⟩
  · rintro ⟨v, hv, he, ht⟩
    let x : Vars n → ℂ
      | none => (rows v).det⁻¹
      | some (a,c) => flatten n (v a) c
    refine ⟨x, (zero_iff e t x).mpr ?_⟩
    exact ⟨inv_mul_cancel₀ ((independent_iff v).mp hv), he, ht⟩

private theorem table_of_group (G : Type) [Group G] [Finite G]
    (f : MonoidAlgebra ℂ G ≃ₐ[ℂ] Blocks n) :
    ∃ (e : Entry n) (t : Entry n → Entry n → Entry n),
      (∀ a, ∃ b, t b a = e) ∧ Ideal.span (equations n e t) ≠ ⊤ := by
  classical
  let := Fintype.ofFinite G
  let B := (MonoidAlgebra.basis G ℂ).map f.toLinearEquiv
  let s : G ≃ Entry n := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis B).symm.trans (dimension n))
  let t (a b : Entry n) := s (s.symm a * s.symm b)
  refine ⟨s 1, t, ?_, (proper_iff_family _ _).mpr ?_⟩
  · intro a
    exact ⟨s (s.symm a)⁻¹, by simp [t]⟩
  · let F : G →* Blocks n := f.toAlgHom.toMonoidHom.comp (MonoidAlgebra.of ℂ G)
    refine ⟨fun a => F (s.symm a), ?_, ?_, ?_⟩
    · have hB : ⇑(B.reindex s) = fun a => F (s.symm a) := by
        funext a
        rw [Module.Basis.reindex_apply, show B (s.symm a) = f ((MonoidAlgebra.basis G ℂ) (s.symm a)) from Module.Basis.map_apply ..]
        rfl
      exact hB ▸ (B.reindex s).linearIndependent
    · simp
    · intro a b
      simp [t]

private theorem algebra_of_table (e : Entry n) (t : Entry n → Entry n → Entry n)
    (hi : ∀ a, ∃ b, t b a = e) (h : Ideal.span (equations n e t) ≠ ⊤) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Blocks n) := by
  classical
  obtain ⟨v, hv, he, ht⟩ := (proper_iff_family e t).mp h
  let : Mul (Entry n) := ⟨t⟩
  let : One (Entry n) := ⟨e⟩
  let : Inv (Entry n) := ⟨fun a => (hi a).choose⟩
  let : Group (Entry n) := Group.ofLeftAxioms
    (fun a b c => hv.injective (by change v (t (t a b) c) = v (t a (t b c)); simp only [ht, mul_assoc]))
    (fun a => hv.injective (by change v (t e a) = v a; rw [ht, he, one_mul]))
    (fun a => (hi a).choose_spec)
  let F : Entry n →* Blocks n := ⟨⟨v, he⟩, ht⟩
  let L := MonoidAlgebra.lift ℂ (Blocks n) (Entry n) F
  let B := MonoidAlgebra.basis (Entry n) ℂ
  let C := basisOfLinearIndependentOfCardEqFinrank' v hv (dimension n).symm
  let E := B.equiv C (Equiv.refl _)
  have hL : L.toLinearMap = E.toLinearMap := by
    apply B.ext
    intro a
    change L (B a) = E (B a)
    rw [show E (B a) = C a from B.equiv_apply ..]
    have hC : ⇑C = v := coe_basisOfLinearIndependentOfCardEqFinrank' ..
    rw [hC]
    simp [L, B, F]
  refine ⟨Entry n, inferInstance, inferInstance, ⟨AlgEquiv.ofBijective L ?_⟩⟩
  change Function.Bijective L.toLinearMap
  rw [hL]
  exact E.bijective

end OMA.S_mo_377254

open OMA.S_mo_377254 in
theorem OMA.solution : type_of% @OMA.S_mo_377254.main := by
  intro m n
  constructor
  · rintro ⟨G, g, h, ⟨f⟩⟩
    exact table_of_group G f
  · rintro ⟨e, t, hi, h⟩
    exact algebra_of_table e t hi h
