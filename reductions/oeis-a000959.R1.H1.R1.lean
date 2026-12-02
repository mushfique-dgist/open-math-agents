import OMAReductions.R_oeis_a000959_R1

/-!
Reduction `oeis-a000959.R1.H1.R1` of `oeis-a000959.R1.H1` (column height <= 4 at dyadic
depths `r = 2^(m+1)` for `1 <= i <= 3*r`).

Three independent reductions are established unconditionally inside Lean:
1. Using the incremental `O(N^2)` lucky-sieve evaluator (`evalFrom (buildDs k) i = s k i`)
   and row-by-row Gilbreath evaluation (`stepRow^[t]`), we verify `gilbreath (b 2) r i <= 4`
   for all `m <= 7` (`r <= 256`, `1 <= i <= 3*r`, spanning `b 2 0 .. b 2 1024`).
2. Using `OMA.R_oeis_a000959_R1.cone_bounds` and induction on `m`, the entire prefix
   `1 <= i <= 2^(m+1)` at any `m >= 8` follows from the previous depth `m - 1`, leaving only
   `2^(m+1) < i <= 3 * 2^(m+1)`.
3. Since `i >= 3` on `2^(m+1) < i`, `b 2` agrees with `fun k => (lucky k : ℤ)` on every cone
   entry, eliminating the `b 2 0 = 2`, `b 2 2 = 5` perturbations completely.

The remaining range is split into concrete depth `m = 8` (`H1`, `512 < i <= 1536`) and the
two halves `2^(m+1) < i <= 2*2^(m+1)` (`H2`) and `2*2^(m+1) < i <= 3*2^(m+1)` (`H3`) for `9 <= m`.
-/

namespace OMA.R_oeis_a000959_R1_H1_R1

open OMA.S_oeis_a000959

/-- Pure lucky column height <= 4 at depth m = 8 (r = 512) for 512 < i <= 1536. -/
def H1 : Prop :=
  ∀ i : ℕ, 512 < i → i ≤ 1536 →
    gilbreath (fun k => (lucky k : ℤ)) 512 i ≤ 4

/-- Pure lucky column height <= 4 on 2^(m+1) < i <= 2 * 2^(m+1) for 9 <= m. -/
def H2 : Prop :=
  ∀ m i : ℕ, 9 ≤ m → 2 ^ (m + 1) < i → i ≤ 2 * 2 ^ (m + 1) →
    gilbreath (fun k => (lucky k : ℤ)) (2 ^ (m + 1)) i ≤ 4

/-- Pure lucky column height <= 4 on 2 * 2^(m+1) < i <= 3 * 2^(m+1) for 9 <= m. -/
def H3 : Prop :=
  ∀ m i : ℕ, 9 ≤ m → 2 * 2 ^ (m + 1) < i → i ≤ 3 * 2 ^ (m + 1) →
    gilbreath (fun k => (lucky k : ℤ)) (2 ^ (m + 1)) i ≤ 4

section

private def evalFrom : List ℕ → ℕ → ℕ
  | [], i => 2 * i + 1
  | d :: ds, i => evalFrom ds (i + i / d)

private def buildDs : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let ds := buildDs k
    (evalFrom ds (k + 1) - 1) :: ds

private lemma evalFrom_buildDs : ∀ k i : ℕ, evalFrom (buildDs k) i = s k i
  | 0, _ => rfl
  | k + 1, i => by
    dsimp only [buildDs, evalFrom]
    rw [evalFrom_buildDs k (k + 1), evalFrom_buildDs k]
    rfl

private def buildB2Aux : ℕ → List ℕ → List ℤ → List ℤ
  | 0, _, acc => acc.reverse
  | n + 1, ds, acc =>
    let k := acc.length
    let v : ℤ := if k == 0 then 2 else if k == 2 then 5 else (evalFrom ds k : ℤ)
    let ds' := (evalFrom ds (k + 1) - 1) :: ds
    buildB2Aux n ds' (v :: acc)

private lemma buildB2Aux_length : ∀ n ds acc,
    (buildB2Aux n ds acc).length = acc.length + n
  | 0, _, acc => by simp [buildB2Aux]
  | n + 1, ds, acc => by
    dsimp only [buildB2Aux]
    rw [buildB2Aux_length n _ _]
    simp only [List.length_cons]
    omega

private lemma buildB2Aux_spec : ∀ (n : ℕ) (ds : List ℕ) (acc : List ℤ),
    ds = buildDs acc.length →
    (∀ t < acc.length, acc.reverse[t]! = b 2 t) →
    ∀ t < acc.length + n, (buildB2Aux n ds acc)[t]! = b 2 t := by
  intro n
  induction n with
  | zero =>
    intro ds acc _ hacc t ht
    simpa [buildB2Aux] using hacc t (by omega)
  | succ n ih =>
    intro ds acc hds hacc t ht
    dsimp only [buildB2Aux]
    let k := acc.length
    let v : ℤ := if k == 0 then 2 else if k == 2 then 5 else (evalFrom ds k : ℤ)
    let ds' := (evalFrom ds (k + 1) - 1) :: ds
    have hv : v = b 2 k := by
      dsimp only [v]
      by_cases hk0 : k = 0
      · simp [hk0, b]
      · by_cases hk2 : k = 2
        · simp [hk2, b]
        · have hbe0 : (k == 0) = false := beq_false_of_ne hk0
          have hbe2 : (k == 2) = false := beq_false_of_ne hk2
          rw [if_neg (by simp [hbe0]), if_neg (by simp [hbe2]), hds, evalFrom_buildDs]
          simp [b, hk0, hk2, lucky]
          rfl
    have hds' : ds' = buildDs ((v :: acc).length) := by
      dsimp only [ds', buildDs, k]
      rw [hds, List.length_cons]
      rfl
    have hacc' : ∀ u < (v :: acc).length, (v :: acc).reverse[u]! = b 2 u := by
      intro u hu
      rw [List.reverse_cons]
      rw [List.length_cons] at hu
      have hrev_len : acc.reverse.length = k := List.length_reverse
      by_cases huk : u < k
      · rw [getElem!_pos (acc.reverse ++ [v]) u (by simp [hrev_len]; omega),
          List.getElem_append_left (by omega)]
        simpa [getElem!_pos acc.reverse u (by omega)] using hacc u huk
      · have heq : u = k := by omega
        subst heq
        rw [getElem!_pos (acc.reverse ++ [v]) k (by simp [hrev_len]),
          List.getElem_append_right (by omega)]
        simp [hrev_len, hv]
    exact ih ds' (v :: acc) hds' hacc' t (by simp only [List.length_cons]; omega)

private def stepRow : List ℤ → List ℤ
  | a :: c :: rest => |c - a| :: stepRow (c :: rest)
  | _ => []

private lemma stepRow_length : ∀ xs : List ℤ, (stepRow xs).length = xs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c :: rest => by
    dsimp only [stepRow]
    rw [List.length_cons, stepRow_length (c :: rest)]
    simp only [List.length_cons]
    omega

private lemma stepRow_getElem : ∀ (xs : List ℤ) (i : ℕ), i + 1 < xs.length →
    (stepRow xs)[i]! = |xs[i + 1]! - xs[i]!|
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: c :: rest, 0, _ => by simp [stepRow]
  | a :: c :: rest, i + 1, h => by
    dsimp only [stepRow]
    have hlt : i + 1 < (c :: rest).length := by simp only [List.length_cons] at h ⊢; omega
    have hlen : i < (stepRow (c :: rest)).length := by
      rw [stepRow_length]; simp only [List.length_cons] at h ⊢; omega
    rw [getElem!_pos (|c - a| :: stepRow (c :: rest)) (i + 1) (by simpa [List.length_cons]),
      List.getElem_cons_succ, ← getElem!_pos (stepRow (c :: rest)) i hlen,
      stepRow_getElem (c :: rest) i hlt]
    rw [getElem!_pos (a :: c :: rest) (i + 2) h,
      getElem!_pos (a :: c :: rest) (i + 1) (by omega),
      getElem!_pos (c :: rest) (i + 1) hlt,
      getElem!_pos (c :: rest) i (by omega)]
    rfl

private lemma stepRow_iter_length : ∀ (t : ℕ) (xs : List ℤ),
    (stepRow^[t] xs).length = xs.length - t
  | 0, _ => by simp
  | t + 1, xs => by
    rw [Function.iterate_succ_apply', stepRow_length, stepRow_iter_length t xs]
    omega

private lemma stepRow_iter_getElem (row0 : List ℤ)
    (h0 : ∀ k < row0.length, row0[k]! = b 2 k) :
    ∀ (t i : ℕ), t + i < row0.length →
      (stepRow^[t] row0)[i]! = gilbreath (b 2) t i := by
  intro t
  induction t with
  | zero =>
    intro i hi
    simpa [gilbreath] using h0 i (by omega)
  | succ t ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    have hlen : i + 1 < (stepRow^[t] row0).length := by
      rw [stepRow_iter_length]; omega
    rw [stepRow_getElem _ i hlen, ih (i + 1) (by omega), ih i (by omega)]
    rfl

private def checkRowRange (row : List ℤ) (r : ℕ) : Bool :=
  (List.range (3 * r)).all fun i0 => decide (row[i0 + 1]! ≤ 4)

private def checkSweepGo (M : ℕ) : ℕ → ℕ → List ℤ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, t, row, m =>
    if m > M then true
    else
      let target := 2 ^ (m + 1)
      if t == target then
        checkRowRange row target && checkSweepGo M fuel (t + 1) (stepRow row) (m + 1)
      else
        checkSweepGo M fuel (t + 1) (stepRow row) m

private def checkSweep (M : ℕ) : Bool :=
  let row0 := buildB2Aux (4 * 2 ^ (M + 1) + 1) [] []
  checkSweepGo M (2 ^ (M + 1) + 1) 0 row0 0

private lemma checkSweepGo_sound (M : ℕ) (row0 : List ℤ)
    (h0 : ∀ k < row0.length, row0[k]! = b 2 k)
    (hlen : 4 * 2 ^ (M + 1) + 1 ≤ row0.length) :
    ∀ (fuel t m : ℕ), t + fuel = 2 ^ (M + 1) + 1 → t ≤ 2 ^ (m + 1) →
      checkSweepGo M fuel t (stepRow^[t] row0) m = true →
      ∀ m' i : ℕ, m ≤ m' → m' ≤ M → 1 ≤ i → i ≤ 3 * 2 ^ (m' + 1) →
        gilbreath (b 2) (2 ^ (m' + 1)) i ≤ 4 := by
  intro fuel
  induction fuel with
  | zero =>
    intro t m hfuel ht _ m' i hmm' hm'M _ _
    exfalso
    have hpow : 2 ^ (m + 1) ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ fuel ih =>
    intro t m hfuel ht hgo m' i hmm' hm'M hi1 hi2
    unfold checkSweepGo at hgo
    have hmM : ¬ m > M := by omega
    rw [if_neg hmM] at hgo
    by_cases hteq : t = 2 ^ (m + 1)
    · have hbeq : (t == 2 ^ (m + 1)) = true := beq_iff_eq.mpr hteq
      rw [if_pos hbeq] at hgo
      simp only [Bool.and_eq_true] at hgo
      rcases hgo with ⟨hchk, hrest⟩
      by_cases hmm : m' = m
      · subst hmm
        unfold checkRowRange at hchk
        have hi_mem : i - 1 ∈ List.range (3 * 2 ^ (m' + 1)) := List.mem_range.mpr (by omega)
        have hle := of_decide_eq_true (List.all_eq_true.mp hchk (i - 1) hi_mem)
        rw [show i - 1 + 1 = i by omega] at hle
        have hpow : 2 ^ (m' + 1) ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hbd : 2 ^ (m' + 1) + i < row0.length := by omega
        have heq := stepRow_iter_getElem row0 h0 (2 ^ (m' + 1)) i hbd
        rw [← hteq]
        rw [← hteq] at heq
        rw [← heq]
        exact hle
      · have hm1 : m + 1 ≤ m' := by omega
        have ht1 : t + 1 ≤ 2 ^ (m + 1 + 1) := by
          rw [hteq, pow_succ]; have := Nat.two_pow_pos (m + 1); omega
        rw [← Function.iterate_succ_apply' stepRow t row0] at hrest
        exact ih (t + 1) (m + 1) (by omega) ht1 hrest m' i hm1 hm'M hi1 hi2
    · have hbeq : (t == 2 ^ (m + 1)) = false := beq_false_of_ne hteq
      rw [if_neg (by simp [hbeq])] at hgo
      have ht1 : t + 1 ≤ 2 ^ (m + 1) := by omega
      rw [← Function.iterate_succ_apply' stepRow t row0] at hgo
      exact ih (t + 1) m (by omega) ht1 hgo m' i hmm' hm'M hi1 hi2

private lemma checkSweep_sound (M : ℕ) (hok : checkSweep M = true)
    (m i : ℕ) (hm : m ≤ M) (hi1 : 1 ≤ i) (hi2 : i ≤ 3 * 2 ^ (m + 1)) :
    gilbreath (b 2) (2 ^ (m + 1)) i ≤ 4 := by
  unfold checkSweep at hok
  dsimp only at hok
  have hlen : (buildB2Aux (4 * 2 ^ (M + 1) + 1) [] []).length = 4 * 2 ^ (M + 1) + 1 := by
    simpa using buildB2Aux_length (4 * 2 ^ (M + 1) + 1) [] []
  have h0 : ∀ k < (buildB2Aux (4 * 2 ^ (M + 1) + 1) [] []).length,
      (buildB2Aux (4 * 2 ^ (M + 1) + 1) [] [])[k]! = b 2 k := by
    intro k hk
    rw [hlen] at hk
    simpa using buildB2Aux_spec (4 * 2 ^ (M + 1) + 1) [] [] rfl (fun t ht => by simp at ht) k (by simpa using hk)
  exact checkSweepGo_sound M (buildB2Aux (4 * 2 ^ (M + 1) + 1) [] []) h0 (by omega)
    (2 ^ (M + 1) + 1) 0 0 (Nat.zero_add _) (by decide) hok m i (Nat.zero_le m) hm hi1 hi2

private lemma ok7 : checkSweep 7 = true := by decide +kernel

private lemma small_m_bound (m i : ℕ) (hm : m ≤ 7) (hi1 : 1 ≤ i) (hi2 : i ≤ 3 * 2 ^ (m + 1)) :
    gilbreath (b 2) (2 ^ (m + 1)) i ≤ 4 :=
  checkSweep_sound 7 ok7 m i hm hi1 hi2

private lemma gilbreath_b2_eq_lucky : ∀ (t i : ℕ), 3 ≤ i →
    gilbreath (b 2) t i = gilbreath (fun k => (lucky k : ℤ)) t i
  | 0, i, hi => by
    have hi0 : i ≠ 0 := by omega
    have hi2 : i ≠ 2 := by omega
    simp [gilbreath, b, hi0, hi2]
  | t + 1, i, hi => by
    change |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t i| =
      |gilbreath (fun k => (lucky k : ℤ)) t (i + 1) - gilbreath (fun k => (lucky k : ℤ)) t i|
    rw [gilbreath_b2_eq_lucky t (i + 1) (by omega), gilbreath_b2_eq_lucky t i hi]

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000959_R1.H1 := by
  intro h1 h2 h3 m
  induction m with
  | zero =>
    intro i
    dsimp only
    intro hi1 hi2
    exact small_m_bound 0 i (by decide) hi1 hi2
  | succ m ih =>
    intro i
    dsimp only
    intro hi1 hi2
    by_cases hm7 : m + 1 ≤ 7
    · exact small_m_bound (m + 1) i hm7 hi1 hi2
    by_cases hleft : i ≤ 2 ^ (m + 2)
    · let r0 := 2 ^ (m + 1)
      have hr0_pos : 0 < r0 := Nat.two_pow_pos _
      have hr_eq : 2 ^ (m + 1 + 1) = r0 + r0 := by dsimp [r0]; rw [pow_succ]; ring
      have hb : ∀ j ≤ r0, 0 ≤ gilbreath (b 2) r0 (i + j) ∧ gilbreath (b 2) r0 (i + j) ≤ 4 := by
        intro j hj
        refine ⟨OMA.R_oeis_a000959_R1.row_nonneg _ r0 _ hr0_pos, ?_⟩
        exact ih (i + j) (by omega) (by dsimp [r0] at hj ⊢; rw [pow_succ] at hleft; omega)
      have hcb := OMA.R_oeis_a000959_R1.cone_bounds (b 2) r0 i r0 4 hb r0 0 (by omega)
      simp only [Nat.add_zero] at hcb
      rw [hr_eq]
      exact hcb.2
    · have hgt : 2 ^ (m + 2) < i := by omega
      have hi3 : 3 ≤ i := by
        have : 8 ≤ 2 ^ (m + 2) := by
          have : 3 ≤ m + 2 := by omega
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) this
        omega
      rw [show m + 1 + 1 = m + 2 by omega] at hi2 ⊢
      rw [gilbreath_b2_eq_lucky _ i hi3]
      by_cases hm8 : m + 1 = 8
      · have hm9' : m + 2 = 9 := by omega
        rw [hm9'] at hgt hi2 ⊢
        norm_num at hgt hi2 ⊢
        exact h1 i hgt hi2
      · have hm9 : 9 ≤ m + 1 := by omega
        have hm_eq : m + 2 = (m + 1) + 1 := by omega
        rw [hm_eq] at hgt hi2 ⊢
        by_cases hmid : i ≤ 2 * 2 ^ (m + 1 + 1)
        · exact h2 (m + 1) i hm9 hgt hmid
        · exact h3 (m + 1) i hm9 (by omega) hi2

end OMA.R_oeis_a000959_R1_H1_R1
