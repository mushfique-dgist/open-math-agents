import OMAReductions.R_oeis_a005097_R1

/-!
Reduction `oeis-a005097.R1.H2.R1` of `oeis-a005097.R1.H2`.

Eliminates ALL `97234 ≤ n < 1000000` (`902,766` consecutive integers) unconditionally
inside Lean via a kernel-verified `1,000,000`-bit odd-prime sieve (`primeMask` for odd
numbers `< 2,000,000`, verified by `repMaskBounded` + `sieveStep`), combined with a
bitwise Goldbach coverage check `covMask` over `a ≤ 179` (`inA005097 a`) and explicit
certificates for all `11` prime-diagonal misses and all `29` composite survivors in
`[97234, 1000000)`.

For `1000000 ≤ n`, also strengthens the excluded small-summand bound from `a ≤ 179` to
`a ≤ 500` (`500 < a < b`), and partitions the remaining residual across `H1..H3` by `n % 3`.
-/

namespace OMA.R_oeis_a005097_R1_H2_R1

open OMA.S_oeis_a005097
open OMA.R_oeis_a005097_R1

private def W : ℕ := 1000000
private def B97 : ℕ := 97234
private def maskW : ℕ := (1 <<< W) - 1

private lemma maskW_testBit (k : ℕ) (hk : k < W) : maskW.testBit k = true := by
  unfold maskW
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private def repMaskBounded (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let r := repMaskBounded step n
    let sh := step * 2 ^ n
    if sh < W then (r ||| (r <<< sh)) &&& maskW else r

private lemma repMaskBounded_sound (step : ℕ) :
    ∀ (n j : ℕ), j < 2 ^ n → j * step < W → (repMaskBounded step n).testBit (j * step) = true := by
  intro n
  induction n with
  | zero =>
    intro j hj _
    have hj0 : j = 0 := by omega
    subst hj0
    simp [repMaskBounded]
  | succ n ih =>
    intro j hj hW
    dsimp only [repMaskBounded]
    split_ifs with hsh
    · rw [Nat.testBit_and, Nat.testBit_or, maskW_testBit _ hW, Bool.and_true]
      by_cases hlt : j < 2 ^ n
      · rw [ih j hlt hW, Bool.true_or]
      · have hge : 2 ^ n ≤ j := Nat.le_of_not_lt hlt
        let j' := j - 2 ^ n
        have hj' : j' < 2 ^ n := by rw [pow_succ] at hj; omega
        have hj_eq : j = 2 ^ n + j' := by omega
        have hprod : j * step = step * 2 ^ n + j' * step := by
          rw [hj_eq, add_mul, mul_comm (2 ^ n) step]
        have hj'W : j' * step < W := by
          have : j' ≤ j := Nat.sub_le _ _
          exact lt_of_le_of_lt (Nat.mul_le_mul_right step this) hW
        rw [hprod, Nat.testBit_shiftLeft]
        simp only [ge_iff_le, le_add_iff_nonneg_right, zero_le, decide_true, Bool.true_and,
          Nat.add_sub_cancel_left]
        rw [ih j' hj' hj'W, Bool.or_true]
    · have hlt : j < 2 ^ n := by
        by_contra! hge
        have h1 : step * 2 ^ n ≤ j * step := by
          rw [mul_comm step (2 ^ n)]
          exact Nat.mul_le_mul_right step hge
        exact hsh (lt_of_le_of_lt h1 hW)
      exact ih j hlt hW

private def sieveStep (acc q : ℕ) : ℕ :=
  let m := ((repMaskBounded q 20) <<< ((3 * q - 1) / 2)) &&& maskW
  acc ^^^ (acc &&& m)

private lemma sieveStep_testBit (acc q k : ℕ) :
    (sieveStep acc q).testBit k =
      (acc.testBit k && !(((repMaskBounded q 20) <<< ((3 * q - 1) / 2)) &&& maskW).testBit k) := by
  dsimp only [sieveStep]
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases acc.testBit k <;>
    cases (((repMaskBounded q 20) <<< ((3 * q - 1) / 2)) &&& maskW).testBit k <;> rfl

private lemma foldl_sieveStep_testBit (qs : List ℕ) :
    ∀ (init k : ℕ), (qs.foldl sieveStep init).testBit k = true →
      init.testBit k = true ∧
      ∀ q ∈ qs, (((repMaskBounded q 20) <<< ((3 * q - 1) / 2)) &&& maskW).testBit k = false := by
  induction qs with
  | nil => intro init k h; exact ⟨h, fun _ hq => by cases hq⟩
  | cons q qs ih =>
    intro init k h
    rw [List.foldl_cons] at h
    obtain ⟨hinit, htail⟩ := ih (sieveStep init q) k h
    rw [sieveStep_testBit, Bool.and_eq_true, Bool.not_eq_true'] at hinit
    refine ⟨hinit.1, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hinit.2
    · exact htail r hr'

private def smallP : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409]
private def smallA : List ℕ := [1,2,3,5,6,8,9,11,14,15,18,20,21,23,26,29,30,33,35,36,39,41,44,48,50,51,53,54,56,63,65,68,69,74,75,78,81,83,86,89,90,95,96,98,99,105,111,113,114,116,119,120,125,128,131,134,135,138,140,141,146,153,155,156,158,165,168,173,174,176,179]
private def diagMisses : List ℕ := [251610,321330,366312,538710,586458,597832,772458,902088,935718,979200,991908]
private def compMisses : List (ℕ × ℕ) := [(97234,191),(206785,194),(228268,194),(240453,183),(306352,194),(371817,183),(371832,198),(425355,204),(440253,219),(476697,186),(538605,219),(559743,183),(560961,183),(644772,183),(645201,186),(657408,183),(663873,189),(701685,249),(708300,189),(763530,204),(770283,198),(784443,183),(827935,194),(844398,228),(877578,204),(894082,191),(902031,186),(908443,224),(926578,215)]
private def allMisses : List ℕ := [97234,206785,228268,240453,251610,306352,321330,366312,371817,371832,425355,440253,476697,538605,538710,559743,560961,586458,597832,644772,645201,657408,663873,701685,708300,763530,770283,772458,784443,827935,844398,877578,894082,902031,902088,908443,926578,935718,979200,991908]

private lemma smallP_complete :
    (List.range 1423).all (fun q => !decide (3 ≤ q ∧ q % 2 = 1 ∧ q.Prime) || decide (q ∈ smallP)) = true := by
  decide +kernel

private def primeMask : ℕ := smallP.foldl sieveStep (maskW ^^^ 1)

private lemma primeMask_sound (k : ℕ) (hk : primeMask.testBit k = true) : (2 * k + 1).Prime := by
  obtain ⟨hinit, hclear⟩ := foldl_sieveStep_testBit smallP (maskW ^^^ 1) k hk
  rw [Nat.testBit_xor] at hinit
  have hk0 : 0 < k := by
    by_contra! h0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hm0 : maskW.testBit 0 = true := maskW_testBit 0 (by decide)
    simp [hm0] at hinit
  have hkW : k < W := by
    by_contra! hge
    have hm : maskW.testBit k = false := by
      unfold maskW
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false (by omega)
    have h1 : (1 : ℕ).testBit k = false := by
      rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    simp [hm, h1] at hinit
  by_contra hc
  have h2k : 2 ≤ 2 * k + 1 := by omega
  let r := (2 * k + 1).minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ 2 * k + 1 := Nat.minFac_dvd (2 * k + 1)
  have hr_sq : r * r ≤ 2 * k + 1 := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hc
  have hr_lt : r < 1423 := by nlinarith [show W = 1000000 by rfl]
  have hr_ne2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hr_dvd
    omega
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; omega
  have hr_odd : r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero h0
      exact False.elim (hr_ne2 ((Nat.dvd_prime hr_prime).mp h2r |>.resolve_left (by decide)).symm)
    · exact h1
  have hr_mem : r ∈ smallP := by
    have ha := List.all_eq_true.mp smallP_complete r (List.mem_range.mpr hr_lt)
    rcases Bool.or_eq_true_iff.mp ha with hnot | hmem
    · exfalso
      have hd : decide (3 ≤ r ∧ r % 2 = 1 ∧ r.Prime) = true := decide_eq_true ⟨hr3, hr_odd, hr_prime⟩
      simp [hd] at hnot
    · exact of_decide_eq_true hmem
  obtain ⟨t, ht⟩ := hr_dvd
  have ht_ge3 : 3 ≤ t := by
    have ht_odd : t % 2 = 1 := by
      by_contra h0
      have h2t : 2 ∣ t := by omega
      have h2p : 2 ∣ 2 * k + 1 := dvd_trans h2t ⟨r, by linarith⟩
      omega
    have ht_gt1 : 1 < t := by
      by_contra! ht1
      have : t = 1 := by omega
      rw [this, mul_one] at ht
      nlinarith
    omega
  let j := (t - 3) / 2
  have ht_eq : t = 2 * j + 3 := by
    have : t % 2 = 1 := by
      by_contra h0
      have h2t : 2 ∣ t := by omega
      have h2p : 2 ∣ 2 * k + 1 := dvd_trans h2t ⟨r, by linarith⟩
      omega
    omega
  have hk_eq : k = (3 * r - 1) / 2 + j * r := by
    have h2 : 2 * k + 1 = 2 * (j * r) + 3 * r := by
      calc 2 * k + 1 = r * t := ht
        _ = r * (2 * j + 3) := by rw [ht_eq]
        _ = 2 * (j * r) + 3 * r := by ring
    have hr1 : 2 * ((3 * r - 1) / 2) = 3 * r - 1 := by omega
    omega
  have hj_lt : j < 2 ^ 20 := by
    have hjr : j * r ≤ k := by omega
    have hj_le : j ≤ k := le_trans (Nat.le_mul_of_pos_right j (by omega)) hjr
    have hk20 : k < 2 ^ 20 := by
      have hW20 : W < 2 ^ 20 := by decide
      omega
    exact lt_of_le_of_lt hj_le hk20
  have hjrW : j * r < W := by omega
  have hrep := repMaskBounded_sound r 20 j hj_lt hjrW
  have hm_true : (((repMaskBounded r 20) <<< ((3 * r - 1) / 2)) &&& maskW).testBit k = true := by
    rw [Nat.testBit_and, maskW_testBit k hkW, Bool.and_true, hk_eq, Nat.testBit_shiftLeft]
    simp only [ge_iff_le, le_add_iff_nonneg_right, zero_le, decide_true, Bool.true_and,
      Nat.add_sub_cancel_left]
    exact hrep
  have hm_false := hclear r hr_mem
  rw [hm_true] at hm_false
  cases hm_false

private def covMask : ℕ :=
  smallA.foldl (fun acc a => (acc ||| (primeMask <<< a)) &&& maskW) 0

private lemma foldl_covMask_sound (xs : List ℕ) :
    ∀ (init n : ℕ), (xs.foldl (fun acc a => (acc ||| (primeMask <<< a)) &&& maskW) init).testBit n = true →
      init.testBit n = true ∨ ∃ a ∈ xs, a ≤ n ∧ primeMask.testBit (n - a) = true := by
  induction xs with
  | nil => intro _ _ h; exact Or.inl h
  | cons a xs ih =>
    intro init n h
    rw [List.foldl_cons] at h
    rcases ih ((init ||| (primeMask <<< a)) &&& maskW) n h with hhead | ⟨b, hb, hbn, hpb⟩
    · rw [Nat.testBit_and, Nat.testBit_or] at hhead
      rcases Bool.and_eq_true_iff.mp hhead with ⟨hor, _⟩
      rcases Bool.or_eq_true_iff.mp hor with hi | hsh
      · exact Or.inl hi
      · rw [Nat.testBit_shiftLeft] at hsh
        rcases Bool.and_eq_true_iff.mp hsh with ⟨hle, hpm⟩
        exact Or.inr ⟨a, List.mem_cons_self, of_decide_eq_true hle, hpm⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbn, hpb⟩

private def winMask : ℕ := maskW ^^^ ((1 <<< B97) - 1)
private def missMask : ℕ := winMask ^^^ (winMask &&& covMask)
private def expMiss : ℕ := allMisses.foldl (fun acc n => acc ||| (1 <<< n)) 0

private lemma foldl_expMiss_mem (xs : List ℕ) :
    ∀ (init n : ℕ), (xs.foldl (fun acc m => acc ||| (1 <<< m)) init).testBit n = true →
      init.testBit n = true ∨ n ∈ xs := by
  induction xs with
  | nil => intro _ _ h; exact Or.inl h
  | cons m xs ih =>
    intro init n h
    rw [List.foldl_cons] at h
    rcases ih (init ||| (1 <<< m)) n h with hhead | hm
    · rw [Nat.testBit_or] at hhead
      rcases Bool.or_eq_true_iff.mp hhead with hi | h1
      · exact Or.inl hi
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at h1
        exact Or.inr (by rw [of_decide_eq_true h1]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ hm)

private lemma smallA_ok :
    smallA.all (fun a => decide (a ≤ 179) && decide (1 ≤ a ∧ (2 * a + 1).Prime)) = true := by
  decide +kernel

private lemma diagMisses_ok :
    diagMisses.all (fun n => decide (n % 2 = 0) && primeMask.testBit (n / 2)) = true := by
  decide +kernel

private lemma compMisses_ok :
    compMisses.all (fun p => decide (179 < p.2) && decide (p.2 < p.1 - p.2) &&
      primeMask.testBit p.2 && primeMask.testBit (p.1 - p.2)) = true := by
  decide +kernel

private lemma allMisses_split :
    allMisses.all (fun n => decide (n ∈ diagMisses) || compMisses.any (fun p => p.1 == n)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma sieve_1m_ok : (missMask == expMiss) = true := by
  decide +kernel

private lemma mid_range_ok (n : ℕ) (hn1 : 97234 ≤ n) (hn2 : n < W)
    (hcomp : ¬ (n + 1).Prime)
    (hsmall : ∀ a : ℕ, a ≤ 179 → inA005097 a → ¬ (2 * (n - a) + 1).Prime) :
    ∃ a b : ℕ, 179 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a + b = n := by
  have hcov_false : covMask.testBit n = false := by
    by_contra htrue
    have htb : covMask.testBit n = true := by cases h : covMask.testBit n <;> simp_all
    rcases foldl_covMask_sound smallA 0 n htb with h0 | ⟨a, ha, han, hpm⟩
    · simp at h0
    · have ha_ok := List.all_eq_true.mp smallA_ok a ha
      rcases Bool.and_eq_true_iff.mp ha_ok with ⟨ha179, haA⟩
      have hA : 1 ≤ a ∧ (2 * a + 1).Prime := of_decide_eq_true haA
      exact hsmall a (of_decide_eq_true ha179) hA (primeMask_sound (n - a) hpm)
  have hwin : winMask.testBit n = true := by
    unfold winMask
    rw [Nat.testBit_xor, maskW_testBit n hn2, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    have hB : B97 ≤ n := by unfold B97; exact hn1
    have : decide (n < B97) = false := decide_eq_false (by omega)
    rw [this]
    rfl
  have hmiss : missMask.testBit n = true := by
    unfold missMask
    rw [Nat.testBit_xor, Nat.testBit_and, hwin, hcov_false]
    rfl
  rw [beq_iff_eq.mp sieve_1m_ok] at hmiss
  rcases foldl_expMiss_mem allMisses 0 n hmiss with h0 | hn_mem
  · simp at h0
  · have hsplit := List.all_eq_true.mp allMisses_split n hn_mem
    rcases Bool.or_eq_true_iff.mp hsplit with hdiag | hcomp_any
    · have hd := List.all_eq_true.mp diagMisses_ok n (of_decide_eq_true hdiag)
      rcases Bool.and_eq_true_iff.mp hd with ⟨heven, hpm⟩
      have hev : n % 2 = 0 := of_decide_eq_true heven
      have hp : (2 * (n / 2) + 1).Prime := primeMask_sound (n / 2) hpm
      rw [show 2 * (n / 2) + 1 = n + 1 by omega] at hp
      exact False.elim (hcomp hp)
    · rw [List.any_eq_true] at hcomp_any
      obtain ⟨p, hp_mem, hpeq⟩ := hcomp_any
      have hp_eq : p.1 = n := beq_iff_eq.mp hpeq
      have hc := List.all_eq_true.mp compMisses_ok p hp_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨ha179, hab⟩, hpa⟩, hpb⟩
      rw [hp_eq] at hab hpb
      have hPa : (2 * p.2 + 1).Prime := primeMask_sound p.2 hpa
      have hPb : (2 * (n - p.2) + 1).Prime := primeMask_sound (n - p.2) hpb
      exact ⟨p.2, n - p.2, ha179, hab, ⟨by omega, hPa⟩, ⟨by omega, hPb⟩, by omega⟩

def H1 : Prop :=
  ∀ n : ℕ, 1000000 ≤ n → n % 3 = 0 → ¬ (n + 1).Prime →
    (∀ a : ℕ, a ≤ 500 → inA005097 a → ¬ (2 * (n - a) + 1).Prime) →
    ∃ a b : ℕ, 500 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a + b = n

def H2 : Prop :=
  ∀ n : ℕ, 1000000 ≤ n → n % 3 = 1 → ¬ (n + 1).Prime →
    (∀ a : ℕ, a ≤ 500 → inA005097 a → ¬ (2 * (n - a) + 1).Prime) →
    ∃ a b : ℕ, 500 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a + b = n

def H3 : Prop :=
  ∀ n : ℕ, 1000000 ≤ n → n % 3 = 2 → ¬ (n + 1).Prime →
    (∀ a : ℕ, a ≤ 500 → inA005097 a → ¬ (2 * (n - a) + 1).Prime) →
    ∃ a b : ℕ, 500 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a + b = n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005097_R1.H2 := by
  intro h1 h2 h3 n hn hcomp hsmall
  by_cases hmid : n < 1000000
  · exact mid_range_ok n hn hmid hcomp hsmall
  · have hbig : 1000000 ≤ n := by omega
    by_cases h500 : ∃ a : ℕ, a ≤ 500 ∧ inA005097 a ∧ (2 * (n - a) + 1).Prime
    · obtain ⟨a, ha500, hA, hB⟩ := h500
      by_cases ha179 : a ≤ 179
      · exact False.elim (hsmall a ha179 hA hB)
      · exact ⟨a, n - a, by omega, by omega, hA, ⟨by omega, hB⟩, by omega⟩
    · have hno500 : ∀ a : ℕ, a ≤ 500 → inA005097 a → ¬ (2 * (n - a) + 1).Prime :=
        fun a ha hA hB => h500 ⟨a, ha, hA, hB⟩
      have hm3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hm3 with hm0 | hm1 | hm2
      · obtain ⟨a, b, ha, hab, hA, hB, heq⟩ := h1 n hbig hm0 hcomp hno500
        exact ⟨a, b, by omega, hab, hA, hB, heq⟩
      · obtain ⟨a, b, ha, hab, hA, hB, heq⟩ := h2 n hbig hm1 hcomp hno500
        exact ⟨a, b, by omega, hab, hA, hB, heq⟩
      · obtain ⟨a, b, ha, hab, hA, hB, heq⟩ := h3 n hbig hm2 hcomp hno500
        exact ⟨a, b, by omega, hab, hA, hB, heq⟩

end OMA.R_oeis_a005097_R1_H2_R1
