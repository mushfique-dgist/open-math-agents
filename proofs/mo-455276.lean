import OMAStatements.S_mo_455276

namespace OMA.S_mo_455276

open Matrix

private theorem weightedWalk_eq_power {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R) (k : ℕ) :
    weightedWalk G w k = (G.adjMatrix R ^ k) *ᵥ w := by
  funext v
  simp only [weightedWalk, Matrix.mulVec, dotProduct,
    SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  rfl

private theorem walk_step {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R) (k : ℕ) :
    G.adjMatrix R *ᵥ weightedWalk G w k = weightedWalk G w (k + 1) := by
  simp only [weightedWalk_eq_power, Matrix.mulVec_mulVec, pow_succ']

private theorem companion_shift {K : Type*} [Field K] {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Polynomial K) (k : Fin n)
    (v : Fin (n + 1)) :
    (U * companion (n := n) p) v k.castSucc = U v k.succ := by
  simp [Matrix.mul_apply, companion, mul_ite]

private theorem columns_of_intertwining {K : Type*} [Field K] {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Polynomial K)
    (h : G.adjMatrix K * U = U * companion p) :
    U = walkMatrix G (U.col 0) 0 := by
  have hcol (j : Fin (n + 1)) : U.col j = weightedWalk G (U.col 0) j.val := by
    induction j using Fin.induction with
    | zero => simp [weightedWalk_eq_power]
    | succ k ih =>
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ, ← walk_step, ← ih]
      funext v
      change U v k.succ = (G.adjMatrix K * U) v k.castSucc
      rw [h, companion_shift]
  ext v j
  exact congrFun (hcol j) v

private theorem mul_walkMatrix {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R) :
    G.adjMatrix R * walkMatrix G w 0 = walkMatrix G w 1 := by
  ext v j
  exact congrFun (walk_step G w j.val) v

/-- Cayley–Hamilton supplies the final companion column for every choice of weights. -/
private theorem walk_intertwines {K : Type*} [Field K] {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (w : Fin (n + 1) → K) :
    G.adjMatrix K * walkMatrix G w 0 =
      walkMatrix G w 0 * companion (G.adjMatrix K).charpoly := by
  let A := G.adjMatrix K
  have hdeg : A.charpoly.natDegree = n + 1 := by simp
  have htop : A.charpoly.coeff (n + 1) = 1 := by
    simpa only [hdeg] using A.charpoly_monic.coeff_natDegree
  have hCH := A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, htop, one_smul,
    ← Fin.sum_univ_eq_sum_range] at hCH
  have hpow : A ^ (n + 1) =
      -(∑ k : Fin (n + 1), A.charpoly.coeff k • A ^ k.val) :=
    eq_neg_of_add_eq_zero_right hCH
  rw [mul_walkMatrix]
  ext v j
  induction j using Fin.lastCases with
  | cast k => rw [companion_shift]; rfl
  | last =>
    change weightedWalk G w (n + 1) v =
      (walkMatrix G w 0 * companion (n := n) A.charpoly) v (Fin.last n)
    rw [weightedWalk_eq_power]
    change (A ^ (n + 1) *ᵥ w) v = _
    rw [hpow, Matrix.neg_mulVec, Matrix.sum_mulVec]
    simp [Matrix.mul_apply, companion, walkMatrix, weightedWalk_eq_power, Matrix.smul_mulVec, Finset.sum_apply, A, mul_comm]

private theorem signedFamilies_det {K : Type*} [Field K] {d m : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → K)
    (rows cols : Fin m → Fin d) :
    ((walkMatrix G w 0).submatrix rows cols).det = signedFamilies G w rows cols := by
  rw [Matrix.det_apply]
  rfl

private theorem map_walkMatrix {R S : Type*} [Semiring R] [Semiring S] {d : ℕ}
    (f : R →+* S) (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R) :
    (walkMatrix G w 0).map f = walkMatrix G (fun v => f (w v)) 0 := by
  ext v j
  simp [walkMatrix, weightedWalk]

/-- The determinant is a polynomial in the endpoint weights. A nonzero value
at any weight vector implies a nonzero value on the grid of natural weights. -/
private theorem exists_natural_weights {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → K)
    (hw : (walkMatrix G w 0).det ≠ 0) :
    ∃ c : Fin d → ℕ, (walkMatrix G (fun i => (c i : K)) 0).det ≠ 0 := by
  classical
  let P := (walkMatrix G (MvPolynomial.X : Fin d → MvPolynomial (Fin d) K) 0).det
  have heval (x : Fin d → K) :
      MvPolynomial.eval x P = (walkMatrix G x 0).det := by
    dsimp only [P]
    rw [RingHom.map_det]
    change ((walkMatrix G MvPolynomial.X 0).map (MvPolynomial.eval x)).det = _
    simp only [map_walkMatrix, MvPolynomial.eval_X]
  by_contra! hz
  have hzero : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    have hx' (i : Fin d) : ∃ a : ℕ, (a : K) = x i := hx i (Set.mem_univ i)
    choose c hc using hx'
    rw [heval, map_zero, ← funext hc]
    exact hz c
  exact hw (by rw [← heval, hzero, map_zero])

end OMA.S_mo_455276

open OMA.S_mo_455276 in
theorem OMA.solution : type_of% @OMA.S_mo_455276.main := by
  intro K _ _ n G _ U A C hdet hsim w
  have hcomm : A * U = U * C := by
    calc
      A * U = (U * C * U⁻¹) * U := congrArg (· * U) hsim
      _ = U * C := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hdet)
  have hU : U = walkMatrix G w 0 := columns_of_intertwining G U A.charpoly hcomm
  refine ⟨hU, ?_, ?_, ?_⟩
  · calc
      A * U = A * walkMatrix G w 0 := congrArg (A * ·) hU
      _ = walkMatrix G w 1 := mul_walkMatrix G w
  · intro j v
    have hden : U.det = signedFamilies G w id id := by
      calc
        U.det = (walkMatrix G w 0).det := congrArg Matrix.det hU
        _ = _ := signedFamilies_det G w id id
    have hnum : (U.submatrix v.succAbove j.succAbove).det =
        signedFamilies G w v.succAbove j.succAbove := by
      rw [hU]
      exact signedFamilies_det G w _ _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      Matrix.adjugate_fin_succ_eq_det_submatrix, hden, hnum, div_eq_mul_inv, mul_comm]
  · have hw : (walkMatrix G w 0).det ≠ 0 := by rwa [← hU]
    obtain ⟨c, hc⟩ := exists_natural_weights G w hw
    refine ⟨c, ?_⟩
    let M := (walkMatrix G c 0).map (Nat.castRingHom K)
    change M.det ≠ 0 ∧ A = M * C * M⁻¹
    dsimp only [M]
    rw [map_walkMatrix]
    refine ⟨hc, ?_⟩
    let V := walkMatrix G (fun i => (c i : K)) 0
    have hVC : A * V = V * C := walk_intertwines G _
    change A = V * C * V⁻¹
    rw [← hVC, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hc)]
