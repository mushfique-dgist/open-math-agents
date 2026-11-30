import OMAStatements.S_mo_408748

namespace OMA.S_mo_408748

open MvPowerSeries

private theorem reduction_surjective (p n : ℕ) (hn : 1 < n) :
    Function.Surjective (reduction p n hn) := by
  classical
  let h : p ∣ p ^ n := dvd_pow_self p (by omega)
  intro y
  exact ⟨fun i => (ZMod.castHom_surjective h (y i)).choose,
    funext fun i => (ZMod.castHom_surjective h (y i)).choose_spec⟩

private theorem ker_le_prime (p n : ℕ) [Fact p.Prime] (hn : 1 < n)
    (P : Ideal (Series (p ^ n))) (hP : P.IsPrime) :
    RingHom.ker (reduction p n hn) ≤ P := by
  have hp := Fact.out (p := p.Prime)
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let c := C (σ := Fin 2) (p : ZMod (p ^ n))
  have hc : c ∈ P := by
    apply hP.mem_of_pow_mem n
    have hzero : c ^ n = 0 := by
      dsimp [c]
      rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
    rw [hzero]
    exact P.zero_mem
  intro x hx
  change reduction p n hn x = 0 at hx
  have hd (i : Fin 2 →₀ ℕ) : p ∣ (x i).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have he := congrArg (coeff i) hx
    change (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)) (x i) = 0 at he
    rw [← ZMod.natCast_zmod_val (x i), map_natCast] at he
    exact he
  choose t ht using hd
  have hx' : x = c * (show Series (p ^ n) from fun i => (t i : ZMod (p ^ n))) := by
    apply MvPowerSeries.ext
    intro i
    rw [show c = C (p : ZMod (p ^ n)) from rfl, coeff_C_mul]
    change x i = (p : ZMod (p ^ n)) * (t i : ZMod (p ^ n))
    rw [← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
  rw [hx']
  exact P.mul_mem_right _ hc

private theorem filtration {R D M : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing D] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρ : R →+* D) (hs : Function.Surjective ρ)
    (hk : ∀ P : Ideal R, P.IsPrime → RingHom.ker ρ ≤ P) (N : Submodule R M) :
    Relation.ReflTransGen (PrimeStep ρ) N ⊤ := by
  classical
  induction N using (IsNoetherian.wf (inferInstance : IsNoetherian R M)).induction with
  | h N ih =>
    by_cases ht : N = ⊤
    · subst N
      exact .refl
    have : Nontrivial (M ⧸ N) := (Submodule.Quotient.nontrivial_iff).mpr ht
    obtain ⟨P, hP⟩ := associatedPrimes.nonempty R (M ⧸ N)
    obtain ⟨hprime, y, hy⟩ := isAssociatedPrime_iff.mp hP
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    have hx (a : R) : a ∈ P ↔ a • x ∈ N := by
      rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul]
      exact Submodule.Quotient.mk_eq_zero N
    have hxN : x ∉ N := by
      intro h
      apply hprime.one_notMem
      exact (hx 1).mpr (by simpa using h)
    have hlt : N < N ⊔ Submodule.span R {x} := by
      refine lt_of_le_of_ne le_sup_left fun he => hxN ?_
      rw [he]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    have hker := hk P hprime
    have hcomap : (P.map ρ).comap ρ = P := by
      rw [Ideal.comap_map_of_surjective ρ hs, ← RingHom.ker_eq_comap_bot, sup_of_le_left hker]
    apply Relation.ReflTransGen.head _ (ih _ hlt)
    refine ⟨x, P.map ρ, Ideal.map_isPrime_of_surjective hs hker, rfl, fun a => ?_⟩
    change a • x ∈ N ↔ a ∈ (P.map ρ).comap ρ
    rw [hcomap]
    exact (hx a).symm

private theorem scaled_powers_injective {A : Type*} [CommRing A] {a : A} (ha : a ≠ 0) :
    Function.Injective (fun k : ℕ => C a * (X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ k) := by
  classical
  intro i j hij
  by_contra h
  have hne : Finsupp.single (0 : Fin 2) i ≠ Finsupp.single 0 j := fun he =>
    h (Finsupp.single_injective _ he)
  have hh := congrArg (coeff (Finsupp.single (0 : Fin 2) i)) hij
  simp [coeff_X_pow, hne, ha] at hh

private theorem no_free_coordinate {R M V : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
    (c : R) (hc : ∀ x : M, c • x = 0) (u : ℕ → R)
    (hu : Function.Injective fun k => c * u k) {r : ℕ}
    (f : M →ₗ[R] ((Fin r → R) × V)) [Finite (_ ⧸ LinearMap.range f)] (j : Fin r) :
    False := by
  let v (k : ℕ) : (Fin r → R) × V := (fun _ => u k, 0)
  apply not_injective_infinite_finite (fun k => f.range.mkQ (v k))
  intro k l h
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq f.range).mp h
  have he : c • (v k - v l) = 0 := by
    rw [← hx, ← map_smul, hc, map_zero]
  have he' := congrArg (fun z : (Fin r → R) × V => z.1 j) he
  change c * (u k - u l) = 0 at he'
  exact hu (sub_eq_zero.mp ((mul_sub ..).symm.trans he'))

private theorem counterexample (p n : ℕ) [Fact p.Prime] (hn : 1 < n) :
    letI := (reduction p n hn).toAlgebra
    ¬ HasElementaryForm (Series (p ^ n)) (Series p) := by
  classical
  let R := Series (p ^ n)
  let D := Series p
  let ρ := reduction p n hn
  let := ρ.toAlgebra
  intro ⟨r, s, P, e, hP, f, hker, hcoker⟩
  let c : R := C (p : ZMod (p ^ n))
  have hc (x : D) : c • x = 0 := by
    change ρ (p : R) * x = 0
    rw [map_natCast]
    change C (p : ZMod p) * x = 0
    rw [ZMod.natCast_self, map_zero, zero_mul]
  have hp := Fact.out (p := p.Prime)
  have hpnonzero : (p : ZMod (p ^ n)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hp.pos (lt_self_pow₀ hp.one_lt hn)
  have hempty (j : Fin r) : False :=
    no_free_coordinate c hc (fun k => (X (0 : Fin 2) : R) ^ k)
      (scaled_powers_injective hpnonzero) f j
  have : IsDomain (Series p) := NoZeroDivisors.to_isDomain _
  have hprime : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  have hmin : RingHom.ker ρ ∈ minimalPrimes R := by
    refine ⟨⟨hprime, bot_le⟩, ?_⟩
    intro Q hQ _
    exact ker_le_prime p n hn Q hQ.1
  have hheight : (RingHom.ker ρ).height = 0 := Ideal.height_eq_zero_iff.mpr hmin
  have hex (i : Fin s) : ∃ a ∈ P i, ρ a ≠ 0 := by
    by_contra! h
    have heq : P i = RingHom.ker ρ :=
      le_antisymm (fun a ha => h a ha) (ker_le_prime p n hn _ (hP i).1)
    have := (hP i).2.1
    rw [heq, hheight] at this
    exact zero_ne_one this
  choose a ha hnonzero using hex
  let b : R := ∏ i, (a i) ^ (e i)
  have hb (i : Fin s) : b ∈ P i ^ e i :=
    Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun j => a j ^ e j) (Finset.mem_univ i))
      (Ideal.pow_mem_pow (ha i) _)
  have hbn : ρ b ≠ 0 := by
    dsimp only [b]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ (hnonzero i)
  have hbker (x : D) : b • x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_smul]
    apply Prod.ext
    · funext j
      exact (hempty j).elim
    · funext i
      change b • (f x).2 i = 0
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (hb i),
        zero_mul]
  let g (x : D) : LinearMap.ker f := ⟨b • x, hbker x⟩
  have hinj : Function.Injective g := by
    intro x y h
    exact mul_left_cancel₀ hbn (congrArg Subtype.val h)
  have : Infinite D := Infinite.of_injective _ (scaled_powers_injective (one_ne_zero : (1 : ZMod p) ≠ 0))
  exact not_injective_infinite_finite g hinj

end OMA.S_mo_408748

open OMA.S_mo_408748 in
theorem OMA.solution : type_of% @OMA.S_mo_408748.main := by
  intro p n hp hn
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hs := reduction_surjective p n hn
  refine ⟨fun M _ _ _ => filtration _ hs (ker_le_prime p n hn) ⊥, ?_⟩
  exact ⟨RingHom.Finite.of_surjective _ hs, counterexample p n hn⟩
