import OMAStatements.S_mo_291619

open scoped Matrix.Norms.Elementwise
open Polynomial Matrix IsUltrametricDist Filter

namespace PowerMinors

variable {I K : Type*} [Fintype I] [DecidableEq I] [NormedField K] [IsUltrametricDist K]

local instance : IsUltrametricDist (Matrix I I K) :=
  inferInstanceAs (IsUltrametricDist (I → I → K))

local instance [ProperSpace K] : ProperSpace (Matrix I I K) :=
  inferInstanceAs (ProperSpace (I → I → K))

private lemma matrix_mul_bound (A B : Matrix I I K) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).2
  intro i j
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t _
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
    (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)

private lemma vector_mul_bound (A : Matrix I I K) (v : I → K) : ‖A *ᵥ v‖ ≤ ‖A‖ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t _
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A) (norm_le_pi_norm v t)
    (norm_nonneg _) (norm_nonneg _)

private noncomputable def factors (s : Multiset K) : K[X] := (s.map (fun x => X - C x)).prod

/-- Removing a linear factor gives a first-order inhomogeneous recurrence.
The ultrametric inequality bounds it uniformly after rescaling. -/
private lemma root_bound (A : Matrix I I K) (r : ℝ) (hr : 0 < r)
    (s : Multiset K) (D : Matrix I I K) (h : aeval A (factors s) * D = 0)
    (hs : ∀ x ∈ s, ‖x‖ ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖A ^ n * D‖ ≤ r ^ n * C := by
  classical
  induction s using Multiset.induction_on generalizing D with
  | empty =>
    have hD : D = 0 := by simpa [factors] using h
    exact ⟨0, le_rfl, by simp [hD]⟩
  | cons a s ih =>
    let E := (A - algebraMap K _ a) * D
    have hE : aeval A (factors s) * E = 0 := by
      simpa [factors, mul_comm (X - C a), E, mul_assoc] using h
    obtain ⟨b, hb, hpow⟩ := ih E hE (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    let c := max ‖D‖ (b / r)
    have hc : 0 ≤ c := (norm_nonneg _).trans (le_max_left ..)
    refine ⟨c, hc, ?_⟩
    intro n
    induction n with
    | zero => simpa [c] using (le_max_left ‖D‖ (b / r))
    | succ n hn =>
      have step : A ^ (n+1) * D = A ^ n * E + a • (A ^ n * D) := by
        simp [E, mul_sub, sub_mul, pow_succ, mul_assoc, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul]
      rw [step]
      apply (norm_add_le_max ..).trans
      apply max_le
      · calc
          _ ≤ r ^ n * b := hpow n
          _ ≤ r ^ n * (c * r) := by
            gcongr
            exact (div_le_iff₀ hr).mp (le_max_right ..)
          _ = _ := by rw [pow_succ]; ring
      · rw [norm_smul]
        calc
          _ ≤ r * (r ^ n * c) := by
            gcongr
            exact hs a (Multiset.mem_cons_self ..)
          _ = _ := by rw [pow_succ]; ring

/-- Bounded powers fixing a nonzero vector have eventually periodic norms:
two close powers stay close under all subsequent multiplications. -/
private lemma bounded_period [ProperSpace K] (A : Matrix I I K)
    (upper : ∃ b : ℝ, ∀ n : ℕ, ‖A ^ n‖ ≤ b)
    (lower : ∀ n : ℕ, 1 ≤ ‖A ^ n‖) :
    ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, ‖A ^ (n + T)‖ = ‖A ^ n‖ := by
  obtain ⟨b, hb⟩ := upper
  have bpos : 0 < b := zero_lt_one.trans_le ((lower 0).trans (hb 0))
  let f (n : ℕ) := A ^ n
  obtain ⟨_, _, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : Matrix I I K)) (r := b))
    (x := f) (fun n => by simpa [Metric.mem_closedBall, dist_zero_right, f] using hb n)
  obtain ⟨i, hi⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (1 / b) (by positivity)
  let u := φ i
  let v := φ (i+1)
  have huv : u < v := hφ (Nat.lt_succ_self i)
  have close : ‖A^v - A^u‖ < 1 / b := by
    simpa [dist_eq_norm, f, u, v] using hi (i+1) (by omega) i le_rfl
  refine ⟨u, v-u, by omega, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have eqn : u + m + (v - u) = v + m := by omega
  rw [eqn]
  have hdist : ‖A^(v+m) - A^(u+m)‖ < 1 := by
    rw [pow_add, pow_add, ← sub_mul]
    apply (matrix_mul_bound ..).trans_lt
    calc
      _ ≤ ‖A^v - A^u‖ * b := by gcongr; exact hb m
      _ < 1 := (lt_div_iff₀ bpos).mp close
  have := norm_eq_of_add_norm_lt_max (x := A^(v+m)) (y := -(A^(u+m))) (by
    simpa [← sub_eq_add_neg] using hdist.trans_le ((lower (u+m)).trans (le_max_right _ _)))
  simpa using this


private def Recurs (s : ℕ → ℝ) : Prop :=
  ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, s (n+T) = (s (N+T) / s N) * s n

private lemma split_recurrence [ProperSpace K] (A : Matrix I I K)
    (sp : A.charpoly.Splits) : Recurs (fun n => ‖A^n‖) := by
  classical
  let s := A.charpoly.roots
  have hfac : A.charpoly = factors s := sp.eq_prod_roots_of_monic A.charpoly_monic
  have hann : aeval A (factors s) = 0 := by rw [← hfac, A.aeval_self_charpoly]
  by_cases hall : ∀ a ∈ s, a = 0
  · have hpoly : factors s = X ^ s.card := by
      unfold factors
      conv_lhs => rw [Multiset.eq_replicate_of_mem hall]
      simp
    have hz : A^s.card = 0 := by simpa [hpoly] using hann
    have he (n : ℕ) (hn : s.card ≤ n) : A^n = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, hz, zero_mul]
    exact ⟨s.card, 1, by decide, fun n hn => by simp [he _ (by omega : s.card ≤ n+1), he n hn]⟩
  push Not at hall
  obtain ⟨a, ha, hane⟩ := hall
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image s.toFinset (fun x => ‖x‖)
    ⟨a, Multiset.mem_toFinset.mpr ha⟩
  have hzpos : 0 < ‖z‖ := (norm_pos_iff.mpr hane).trans_le (hmax a (by simpa using ha))
  have hzne : z ≠ 0 := norm_pos_iff.mp hzpos
  obtain ⟨b, _, hb⟩ := root_bound A ‖z‖ hzpos s 1 (by simpa using hann)
    (fun x hx => hmax x (Multiset.mem_toFinset.mpr hx))
  let B := z⁻¹ • A
  have hnorm (n : ℕ) : ‖B^n‖ = (‖z‖^n)⁻¹ * ‖A^n‖ := by
    simp [B, _root_.smul_pow, norm_smul]
  have hupper (n : ℕ) : ‖B^n‖ ≤ b := by
    rw [hnorm, inv_mul_le_iff₀ (pow_pos hzpos n)]
    simpa using hb n
  have root : A.charpoly.IsRoot z :=
    (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have hdet : (Matrix.scalar I z - A).det = 0 := by
    simpa only [← Matrix.eval_charpoly] using root.eq_zero
  obtain ⟨v, hv, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have eigen : A *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at heq
    simpa [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec] using heq.symm
  have fixv : B *ᵥ v = v := by
    simp [B, Matrix.smul_mulVec, eigen, smul_smul, hzne]
  have fixpow (n : ℕ) : B^n *ᵥ v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, fixv, ih]
  have hlower (n : ℕ) : 1 ≤ ‖B^n‖ := by
    apply (le_of_mul_le_mul_right (a := ‖v‖) · (norm_pos_iff.mpr hv))
    simpa only [one_mul, fixpow] using vector_mul_bound (B^n) v
  obtain ⟨N, T, hT, hperiod⟩ := bounded_period B ⟨b, hupper⟩ hlower
  have shift (n : ℕ) (hn : N ≤ n) : ‖A^(n+T)‖ = ‖z‖^T * ‖A^n‖ := by
    have recover (j : ℕ) : ‖A^j‖ = ‖z‖^j * ‖B^j‖ := by
      rw [hnorm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hzpos.ne'), one_mul]
    rw [recover (n+T), hperiod n hn, recover n, pow_add]
    ring
  have hnon : ‖A^N‖ ≠ 0 := by
    intro h
    have := hlower N
    rw [hnorm, h, mul_zero] at this
    exact (not_le_of_gt zero_lt_one) this
  exact ⟨N, T, hT, fun n hn => by
    dsimp only
    rw [shift n hn, shift N le_rfl, mul_div_cancel_right₀ _ hnon]⟩

private lemma padic_recurrence {p : ℕ} [Fact p.Prime] (A : Matrix I I ℚ_[p]) :
    Recurs (fun n => ‖A^n‖) := by
  let L := A.charpoly.SplittingField
  letI : NormedField L := spectralNorm.normedField ℚ_[p] L
  letI : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
  letI : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := L))
  letI : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let f := algebraMap ℚ_[p] L
  have h := split_recurrence (A.map f) (by
    rw [Matrix.charpoly_map]
    exact Polynomial.SplittingField.splits A.charpoly)
  have eqn (n : ℕ) : ‖(A.map f)^n‖ = ‖A^n‖ := by
    rw [← Matrix.map_pow, Matrix.norm_map_eq]
    intro x
    exact spectralNorm_extends x
  simpa only [eqn] using h

private noncomputable def compound {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (A : Matrix (Fin d) (Fin d) R) :=
  let b := (Pi.basisFun R (Fin d)).exteriorPower k
  LinearMap.toMatrix b b (exteriorPower.map k A.mulVecLin)

private lemma compound_pow {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    compound k (A^n) = (compound k A)^n := by
  induction n with
  | zero => simp only [pow_zero, compound, Matrix.mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    unfold compound
    rw [Matrix.mulVecLin_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R (Fin d)).exteriorPower k)]

private lemma compound_entry {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (A : Matrix (Fin d) (Fin d) R) (s t : Set.powersetCard (Fin d) k) :
    compound k A s t = (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
      (Set.powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [compound, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family]
  unfold exteriorPower.ιMulti_family
  rw [exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.transpose_apply, Matrix.submatrix_apply, Function.comp_def, Pi.basisFun_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one]

private lemma rational_norm {p : ℕ} [Fact p.Prime] (A : Matrix I I ℚ_[p]) :
    ∃ q : ℚ, (q : ℝ) = ‖A‖ := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    have e : A = 0 := Subsingleton.elim _ _
    exact ⟨0, by simp [e]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (fun i j => A i j)).1
    obtain ⟨j, hj⟩ := (IsGreatest.pi_norm (A i)).1
    exact ⟨padicNormE (A i j), hj.trans hi⟩

end PowerMinors

theorem OMA.solution : type_of% @OMA.S_mo_291619.main := by
  intro p d hp A _ k _
  let M := PowerMinors.compound k A
  let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have h := PowerMinors.padic_recurrence (M.map f)
  have eqn (n : ℕ) : ‖(M.map f)^n‖ = OMA.S_mo_291619.minorNorm k (A^n) := by
    rw [← Matrix.map_pow, Matrix.norm_map_eq (M^n) f (fun _ => rfl)]
    change ‖(PowerMinors.compound k A)^n‖ = _
    rw [← PowerMinors.compound_pow]
    unfold OMA.S_mo_291619.minorNorm
    congr 1
    ext s t
    exact PowerMinors.compound_entry .. 
  choose q hq using fun n : ℕ => PowerMinors.rational_norm ((M.map f)^n)
  obtain ⟨N, T, hT, hstep⟩ := h
  refine ⟨N, T, fun i => q i, q (N+T) / q N, hT, ?_, ?_⟩
  · intro i
    exact ((hq i).trans (eqn i)).symm
  · intro n hn
    simpa only [Rat.cast_div, hq, ← eqn] using hstep n hn
