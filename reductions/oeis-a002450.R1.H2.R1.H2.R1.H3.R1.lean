import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H2.R1.H3.R1 of step H3 of oeis-a002450.R1.H2.R1.H2.R1
(45 Collatz residue classes modulo 16384 = 2^14).

Lifts each class 9 bits to 23040 classes modulo 2^23 = 8388608, certifies 12497 classes (54.24%)
whose accelerated Collatz trajectory remains affine and drops strictly below its starting value
within at most 23 accelerated steps, and partitions the 10543 surviving classes across H1..H4
via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 16384 ∈ ([8283, 8295, 8303, 8319, 8347, 8551, 8603, 8795, 8831, 9051, 9063, 9087] : List ℕ) →
  (0x8080008000808800088080800080888080800880008008000880808000808000808008800080880008008080008088800080088000808800008000000080888ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4020200020222000200220002022000020000000202220202000200020220002202020002022202020022000200200022020200020200020200220002022000208eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e2002200020220000200000002022202020002000202200022020200020222020200220002002000220202000202000202002200020220002002020002022200054564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416065057460572ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0080880008808080008088808080088000800800088080800080800080800880008088000800808000808880008008800080880000800000008088808080008001959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d8a7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aef00010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100000001011101010001fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664 : ℕ).testBit (([8283, 8295, 8303, 8319, 8347, 8551, 8603, 8795, 8831, 9051, 9063, 9087] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 16384 ∈ ([9307, 9319, 9343, 9371, 9575, 9599, 9819, 9831, 9855, 10075, 10087] : List ℕ) →
  (0xff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7b88808080008000808800088080800080888080800880008008000880808000808000808008800080880008008080008088800080088000808800008000000080ffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7f72545646741574165605160672454605765416467414461454451606325746054654560670117606564516067217020476444644741576165644160650574605ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b23302020002020002020022000202200020020200020222000200220002022000020000000202220202000200020220002202020002022202020022000200200022505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416060440404000404000404004400040440004004040004044400040044000404400004000000040444040400040004044000440404000404440404004400040040000010111010100010001011000110101000101110101001100010010001101010001010001010011000101100010010100010111000100110001011000010000 : ℕ).testBit (([9307, 9319, 9343, 9371, 9575, 9599, 9819, 9831, 9855, 10075, 10087] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 16384 ∈ ([10095, 10111, 10331, 10343, 10351, 10367, 10599, 10651, 10843, 10863, 10879] : List ℕ) →
  (0x8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f000000020222020200020002022000220202000202220202002200020020002202020002020002020022000202200020020200020222000200220002022000020aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233afc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbdb567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37d26feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e7b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f3714644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764454560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460546 : ℕ).testBit (([10095, 10111, 10331, 10343, 10351, 10367, 10599, 10651, 10843, 10863, 10879] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 16384 ∈ ([11111, 11119, 11135, 11355, 11367, 11375, 11391, 11419, 11623, 11887, 11903] : List ℕ) →
  (0xffffffffefefffffffffffffefffeffffffffffffff7ffffffffffffefffffffeeffffffffffffffffffffffeffffbffffffffffffffffffffffffffefffffffc882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2caeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffb654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460547ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff001011000110101000101110101001100010010001101010001010001010011000101100010010100010111000100110001011000010000000101110101000105fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd15d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c91518af178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fff02200020220000200000002022202020002000202200022020200020222020200220002002000220202000202000202002200020220002002020002022200020dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4 : ℕ).testBit (([11111, 11119, 11135, 11355, 11367, 11375, 11391, 11419, 11623, 11887, 11903] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0x8080008000808800088080800080888080800880008008000880808000808000808008800080880008008080008088800080088000808800008000000080888ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4020200020222000200220002022000020000000202220202000200020220002202020002022202020022000200200022020200020200020200220002022000208eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e2002200020220000200000002022202020002000202200022020200020222020200220002002000220202000202000202002200020220002002020002022200054564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416065057460572ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0080880008808080008088808080088000800800088080800080800080800880008088000800808000808880008008800080880000800000008088808080008001959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d8a7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aef00010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100000001011101010001fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664
private def M2 : ℕ := 0xff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7b88808080008000808800088080800080888080800880008008000880808000808000808008800080880008008080008088800080088000808800008000000080ffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7f72545646741574165605160672454605765416467414461454451606325746054654560670117606564516067217020476444644741576165644160650574605ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b23302020002020002020022000202200020020200020222000200220002022000020000000202220202000200020220002202020002022202020022000200200022505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416060440404000404000404004400040440004004040004044400040044000404400004000000040444040400040004044000440404000404440404004400040040000010111010100010001011000110101000101110101001100010010001101010001010001010011000101100010010100010111000100110001011000010000
private def M3 : ℕ := 0x8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f000000020222020200020002022000220202000202220202002200020020002202020002020002020022000202200020020200020222000200220002022000020aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233afc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbdb567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37d26feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e7b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f3714644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764454560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460546
private def M4 : ℕ := 0xffffffffefefffffffffffffefffeffffffffffffff7ffffffffffffefffffffeeffffffffffffffffffffffeffffbffffffffffffffffffffffffffefffffffc882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2caeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffb654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460547ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff001011000110101000101110101001100010010001101010001010001010011000101100010010100010111000100110001011000010000000101110101000105fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd15d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c91518af178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fff02200020220000200000002022202020002000202200022020200020222020200220002002000220202000202000202002200020220002002020002022200020dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4

private def G1 : List ℕ := [8283, 8295, 8303, 8319, 8347, 8551, 8603, 8795, 8831, 9051, 9063, 9087]
private def G2 : List ℕ := [9307, 9319, 9343, 9371, 9575, 9599, 9819, 9831, 9855, 10075, 10087]
private def G3 : List ℕ := [10095, 10111, 10331, 10343, 10351, 10367, 10599, 10651, 10843, 10863, 10879]
private def G4 : List ℕ := [11111, 11119, 11135, 11355, 11367, 11375, 11391, 11419, 11623, 11887, 11903]

private def accelStep (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def dropsAux (b0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, j, v, w =>
    if j ≤ 23 ∧ v < b0 ∧ w ≤ 8388608 + v then true
    else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)

private def checkClass (mask b0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 512 + t) ||
      dropsAux (b0 + 16384 * t) 23 1 (accelStep (b0 + 16384 * t))
        (accelStep (8388608 + (b0 + 16384 * t)))) &&
    checkClass mask b0 idx count (t + 1)

private def checkGroups (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, b0 :: bs => checkClass mask b0 idx 512 0 && checkGroups mask (idx + 1) bs

private lemma dropsAux_sound (b0 : ℕ) : ∀ rem j v w : ℕ,
    v = accelStep^[j] b0 →
    w = accelStep^[j] (8388608 + b0) →
    dropsAux b0 rem j v w = true →
    ∃ j' : ℕ, j' ≤ 23 ∧ accelStep^[j'] b0 < b0 ∧
      accelStep^[j'] (8388608 + b0) ≤ 8388608 + accelStep^[j'] b0
  | 0, _, _, _, _, _, h => by cases h
  | rem + 1, j, v, w, hv, hw, h => by
    change (if j ≤ 23 ∧ v < b0 ∧ w ≤ 8388608 + v then true
      else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)) = true at h
    split_ifs at h with hcond
    · exact ⟨j, hcond.1, hv ▸ hcond.2.1, hv ▸ hw ▸ hcond.2.2⟩
    · have hv' : accelStep v = accelStep^[j + 1] b0 := by
        rw [hv, iterate_succ_apply']
      have hw' : accelStep w = accelStep^[j + 1] (8388608 + b0) := by
        rw [hw, iterate_succ_apply']
      exact dropsAux_sound b0 rem (j + 1) (accelStep v) (accelStep w) hv' hw' h

private lemma checkClass_sound (mask b0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask b0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 512 + t') = true ∨
        dropsAux (b0 + 16384 * t') 23 1 (accelStep (b0 + 16384 * t'))
          (accelStep (8388608 + (b0 + 16384 * t'))) = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 512 + t) ||
      dropsAux (b0 + 16384 * t) 23 1 (accelStep (b0 + 16384 * t))
        (accelStep (8388608 + (b0 + 16384 * t)))) &&
      checkClass mask b0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask b0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 512,
      mask.testBit ((idx + gs.idxOf x) * 512 + t) = true ∨
        dropsAux (x + 16384 * t) 23 1 (accelStep (x + 16384 * t))
          (accelStep (8388608 + (x + 16384 * t))) = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, b0 :: bs, hchk, x, hx, t, ht => by
    change (checkClass mask b0 idx 512 0 && checkGroups mask (idx + 1) bs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : b0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask b0 idx 512 0 hhead t (Nat.zero_le _) ht
    · have hx' : x ∈ bs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (bs.idxOf x + 1) = (idx + 1) + bs.idxOf x by omega]
      exact checkGroups_sound mask (idx + 1) bs htail x hx' t ht

private lemma groups_ok :
    checkGroups M1 0 G1 = true ∧ checkGroups M2 0 G2 = true ∧
    checkGroups M3 0 G3 = true ∧ checkGroups M4 0 G4 = true := by
  decide +kernel

private lemma list_part :
    ([8283, 8295, 8303, 8319, 8347, 8551, 8603, 8795, 8831, 9051, 9063, 9087, 9307, 9319, 9343, 9371, 9575, 9599, 9819, 9831, 9855, 10075, 10087, 10095, 10111, 10331, 10343, 10351, 10367, 10599, 10651, 10843, 10863, 10879, 11111, 11119, 11135, 11355, 11367, 11375, 11391, 11419, 11623, 11887, 11903] : List ℕ) =
    G1 ++ G2 ++ G3 ++ G4 := rfl

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1)
    (hmem : n % 16384 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hh : ∀ n' : ℕ, 1 < n' → n' % 2 = 1 → n' % 16384 ∈ gs →
      mask.testBit (gs.idxOf (n' % 16384) * 512 + n' / 16384 % 512) = true →
      ∃ k : ℕ, collatz^[k] n' < n') :
    ∃ k : ℕ, collatz^[k] n < n := by
  have ht : n / 16384 % 512 < 512 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 16384) hmem (n / 16384 % 512) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n hn hodd hmem hbit
  · let b := n % 16384 + 16384 * (n / 16384 % 512)
    let q := n / 8388608
    have hb_eq : b = n % 8388608 := by
      have h1 : n % 8388608 % 16384 = n % 16384 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 8388608 / 16384 = n / 16384 % 512 := by
        rw [show (8388608 : ℕ) = 16384 * 512 by norm_num]
        exact Nat.mod_mul_right_div_self n 16384 512
      dsimp [b]
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 8388608) 16384
    have hnq : n = 8388608 * q + b := by
      dsimp [q]
      rw [hb_eq]
      exact (Nat.div_add_mod n 8388608).symm
    obtain ⟨j, hj, hlt, hslope⟩ := dropsAux_sound b 23 1 (accelStep b) (accelStep (8388608 + b))
      rfl rfl hdrop
    let d := 2 ^ (23 - j)
    have hd : 2 ^ j * d = 8388608 := by
      dsimp [d]
      rw [← pow_add, show j + (23 - j) = 23 by omega]
      norm_num
    obtain ⟨a, ha⟩ := OMA.R_oeis_a002450_R1_H2_R1.residue_affine accelStep (fun _ => rfl) j b
    have ha' := ha d
    rw [hd] at ha'
    have had : a * d ≤ 8388608 := by omega
    have hcalc : accelStep^[j] n = a * d * q + accelStep^[j] b := by
      calc accelStep^[j] n = accelStep^[j] (2 ^ j * (d * q) + b) := by
            rw [← Nat.mul_assoc, hd, ← hnq]
        _ = a * d * q + accelStep^[j] b := by rw [ha, Nat.mul_assoc]
    obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate accelStep (fun _ => rfl) n j
    exact ⟨k, by rw [hk, hcalc]; have := Nat.mul_le_mul_right q had; omega⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1
