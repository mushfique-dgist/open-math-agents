import OMAReductions.R_oeis_a006960_R1

namespace OMA.R_oeis_a006960_R1_H1_R1

open OMA.S_oeis_a006960

def H1 : Prop := ∀ k : ℕ, 1000 ≤ k → k ≤ 100000 → k % 2 = 0 → ¬ IsPalindrome (revAdd^[k] 196)

def H2 : Prop := ∀ k : ℕ, 100000 < k → k % 2 = 0 → ¬ IsPalindrome (revAdd^[k] 196)

section

private lemma iter_nonpal_even :
    ∀ (steps idx cur : ℕ),
      (Nat.rec (motive := fun _ => ℕ × ℕ → Bool)
        (fun _ => true)
        (fun _ rec p =>
          (if decide (80 ≤ p.1 ∧ p.1 % 2 = 0) then
            !decide ((Nat.digits 10 p.2).reverse = Nat.digits 10 p.2) else true) &&
          rec (p.1 + 1, revAdd p.2))
        steps (idx, cur)) = true →
      ∀ j < steps, 80 ≤ idx + j → (idx + j) % 2 = 0 →
        ¬ IsPalindrome (revAdd^[j] cur) := by
  intro steps
  induction steps with
  | zero =>
      intro idx cur _ j hj
      omega
  | succ s ih =>
      intro idx cur hrec j hj h80 hev
      change ((if decide (80 ≤ idx ∧ idx % 2 = 0) then
          !decide ((Nat.digits 10 cur).reverse = Nat.digits 10 cur) else true) &&
        Nat.rec (motive := fun _ => ℕ × ℕ → Bool)
          (fun _ => true)
          (fun _ rec p =>
            (if decide (80 ≤ p.1 ∧ p.1 % 2 = 0) then
              !decide ((Nat.digits 10 p.2).reverse = Nat.digits 10 p.2) else true) &&
            rec (p.1 + 1, revAdd p.2))
          s (idx + 1, revAdd cur)) = true at hrec
      rw [Bool.and_eq_true] at hrec
      rcases hrec with ⟨hhead, htail⟩
      cases j with
      | zero =>
          simp only [Nat.add_zero] at h80 hev
          rw [if_pos (by simp [h80, hev])] at hhead
          rw [Bool.not_eq_true', decide_eq_false_iff_not] at hhead
          simpa [IsPalindrome] using hhead
      | succ j' =>
          rw [Function.iterate_succ_apply]
          exact ih (idx + 1) (revAdd cur) htail j' (by omega) (by omega) (by omega)

private lemma cert_1000 :
    (Nat.rec (motive := fun _ => ℕ × ℕ → Bool)
      (fun _ => true)
      (fun _ rec p =>
        (if decide (80 ≤ p.1 ∧ p.1 % 2 = 0) then
          !decide ((Nat.digits 10 p.2).reverse = Nat.digits 10 p.2) else true) &&
        rec (p.1 + 1, revAdd p.2))
      1000 (0, 196)) = true := by
  decide +kernel

end

theorem main : H1 → H2 → OMA.R_oeis_a006960_R1.H1 := by
  intro h1 h2 k hk80 hev
  by_cases hk1000 : k < 1000
  · simpa using iter_nonpal_even 1000 0 196 cert_1000 k hk1000 (by omega) (by omega)
  · by_cases hk100k : k ≤ 100000
    · exact h1 k (by omega) hk100k hev
    · exact h2 k (by omega) hev

end OMA.R_oeis_a006960_R1_H1_R1
