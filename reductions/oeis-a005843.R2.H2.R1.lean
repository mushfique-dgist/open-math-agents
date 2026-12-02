import OMAReductions.R_oeis_a005843_R2

/-!
Reduction `oeis-a005843.R2.H2.R1` of step `H2` of `oeis-a005843.R2`:
extending the verified Goldbach range from `n ≤ 51` (`2n ≤ 102`) up to `n ≤ 10000` (`2n ≤ 20000`)
via a kernel-checked binary-tree witness over the 40 primes `≤ 173`, and splitting the remaining
tail `10000 < n` into residue classes `n % 3 = 0`, `n % 3 = 1`, and `n % 3 = 2`.
-/

namespace OMA.R_oeis_a005843_R2_H2_R1

/-- Binary Goldbach tail for `10000 < n` with `n % 3 = 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 3 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Binary Goldbach tail for `10000 < n` with `n % 3 = 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 3 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Binary Goldbach tail for `10000 < n` with `n % 3 = 2`. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 3 = 2 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

section Helpers

private def smallPrimes40 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

private def primeBool (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes40.all (fun d => m == d || m % d != 0)

private lemma small142_ok :
    (List.range 142).all (fun d =>
      decide (d < 2) ||
      (d != 2 && d % 2 == 0) ||
      (d != 3 && d % 3 == 0) ||
      (d != 5 && d % 5 == 0) ||
      (d != 7 && d % 7 == 0) ||
      (d != 11 && d % 11 == 0) ||
      decide (d ∈ smallPrimes40)) = true := by
  decide +kernel

private lemma prime_lt_142_mem {q : ℕ} (hq : q.Prime) (h142 : q < 142) :
    q ∈ smallPrimes40 := by
  have hc := List.all_eq_true.mp small142_ok q (List.mem_range.mpr h142)
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, decide_eq_true_eq] at hc
  have h2 : 2 ≤ q := hq.two_le
  have hnot : ∀ r : ℕ, r.Prime → q ≠ r → q % r ≠ 0 := by
    intro r hr hne hm
    have hd : r ∣ q := Nat.dvd_of_mod_eq_zero hm
    rcases hq.eq_one_or_self_of_dvd r hd with h1 | h1
    · have := hr.two_le; omega
    · exact hne h1.symm
  rcases hc with (((((hlt | ⟨h2n, h2m⟩) | ⟨h3n, h3m⟩) | ⟨h5n, h5m⟩) | ⟨h7n, h7m⟩) | ⟨h11n, h11m⟩) | hm
  · omega
  · exact absurd h2m (hnot 2 (by decide) h2n)
  · exact absurd h3m (hnot 3 (by decide) h3n)
  · exact absurd h5m (hnot 5 (by decide) h5n)
  · exact absurd h7m (hnot 7 (by decide) h7n)
  · exact absurd h11m (hnot 11 (by decide) h11n)
  · exact hm

private lemma primeBool_sound {m : ℕ} (hm : m < 20001) (hb : primeBool m = true) : m.Prime := by
  simp only [primeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hb
  rcases hb with ⟨hm2, hall⟩
  by_cases hmp : m.Prime
  · exact hmp
  · have hm1 : m ≠ 1 := by omega
    let q := m.minFac
    have hqp : q.Prime := Nat.minFac_prime hm1
    have hqd : q ∣ m := Nat.minFac_dvd m
    have hqsq : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
    have hq142 : q < 142 := by nlinarith
    have hmem : q ∈ smallPrimes40 := prime_lt_142_mem hqp hq142
    have hqcheck := hall q hmem
    have hqmod : m % q = 0 := Nat.mod_eq_zero_of_dvd hqd
    rcases hqcheck with heq | hne
    · rw [heq]; exact hqp
    · exact absurd hqmod hne

private def goldbachCheck (n : ℕ) : Bool :=
  smallPrimes40.any (fun p => decide (p ≤ 2 * n) && primeBool p && primeBool (2 * n - p))

private def checkTree (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (hi ≤ lo) || goldbachCheck lo
  | d + 1, lo => checkTree hi d lo && checkTree hi d (lo + 2 ^ d)

private lemma checkTree_sound (hi d lo n : ℕ) (h : checkTree hi d lo = true)
    (hlo : lo ≤ n) (hhi : n < lo + 2 ^ d) (hbound : n < hi) :
    goldbachCheck n = true := by
  induction d generalizing lo with
  | zero =>
    have hneq : n = lo := by simp at hhi; omega
    subst hneq
    simpa [checkTree, Nat.not_le.mpr hbound] using h
  | succ d ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ d
    · exact ih lo h.1 hlo hlt
    · have hge : lo + 2 ^ d ≤ n := Nat.le_of_not_lt hlt
      have hhi' : n < (lo + 2 ^ d) + 2 ^ d := by
        rw [Nat.pow_succ, mul_two] at hhi
        omega
      exact ih (lo + 2 ^ d) h.2 hge hhi'

private lemma goldbach_52_to_10000 : checkTree 10001 14 52 = true := by
  decide +kernel

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005843_R2.H2 := by
  intro h1 h2 h3 n hn
  by_cases hle : n ≤ 10000
  · have hgb := checkTree_sound 10001 14 52 n goldbach_52_to_10000 (by omega) (by omega) (by omega)
    simp only [goldbachCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgb
    rcases hgb with ⟨p, _, ⟨hp_le, hp_b⟩, hq_b⟩
    exact ⟨p, 2 * n - p, primeBool_sound (by omega) hp_b,
      primeBool_sound (by omega) hq_b, Nat.add_sub_cancel' hp_le⟩
  · have hn_gt : 10000 < n := by omega
    have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod3 with hm0 | hm1 | hm2
    · exact h1 n hn_gt hm0
    · exact h2 n hn_gt hm1
    · exact h3 n hn_gt hm2

end OMA.R_oeis_a005843_R2_H2_R1
