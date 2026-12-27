import P196.NeutralNineCap.EightBulkThreeFourLatePrefixExclusion

/-!
SOURCE ONLY, UNCOMPILED.
Four early-clock prefix families contradict accepted Crop ports.
The fifth family reuses the separately preserved general late-cycle
exclusion. All equations keep the same actual full rows and scans.
Width four permits current index eleven and successor scan twelve.
-/
namespace NeutralNineCap.EightBulkHeadThreeOddMarginPrefixes

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkThreeFourLatePrefixExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem head_three_two_ten_8
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 8 8=3) (_a1 : A 8 9=2)
    (_a2 : A 8 10=10)
    (_a3lo : 18≤A 8 11) (_a3hi : A 8 11≤18) :
    A 9 8=3 ∧ A 9 9=5 ∧ A 9 10=3 ∧
      10≤A 9 11 ∧ A 9 11≤10 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    omega
  have _l10 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    omega
  have _l11 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    omega
  have _tail : H 8 12≤1 := tr.high_bits 8 12
  have _h11 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    omega
  have _h10 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    omega
  have _h9 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    omega
  have _h8 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+
    (A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+
    (A 8 8+H 8 9)%10 at eq9
  have eq10 := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
  change A 9 10=(A 8 10+L 8 10)%10+
    (A 8 9+H 8 10)%10 at eq10
  have eq11 := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
  change A 9 11=(A 8 11+L 8 11)%10+
    (A 8 10+H 8 11)%10 at eq11
  omega

private theorem head_three_two_ten_9
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 9 8=3) (_a1 : A 9 9=5)
    (_a2 : A 9 10=3)
    (_a3lo : 10≤A 9 11) (_a3hi : A 9 11≤10) :
    A 10 8=7 ∧ A 10 9=10 ∧ A 10 10=7 ∧
      0≤A 10 11 ∧ A 10 11≤1 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    omega
  have _l10 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    omega
  have _l11 : L 9 11=0 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    omega
  have _tail : H 9 12≤1 := tr.high_bits 9 12
  have _h11 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    omega
  have _h10 : H 9 10=0 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    omega
  have _h9 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 9 (by decide) (by decide) 8 (by decide) (by decide)
  change A 10 8=(A 9 8+L 9 8)%10+
    (A 9 8+H 9 9)%10 at eq8
  have eq9 := tr.step 9 (by decide) (by decide) 9 (by decide) (by decide)
  change A 10 9=(A 9 9+L 9 9)%10+
    (A 9 9+H 9 10)%10 at eq9
  have eq10 := tr.step 9 (by decide) (by decide) 10 (by decide) (by decide)
  change A 10 10=(A 9 10+L 9 10)%10+
    (A 9 10+H 9 11)%10 at eq10
  have eq11 := tr.step 9 (by decide) (by decide) 11 (by decide) (by decide)
  change A 10 11=(A 9 11+L 9 11)%10+
    (A 9 11+H 9 12)%10 at eq11
  omega

private theorem head_three_two_ten_10
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 10 8=7) (_a1 : A 10 9=10)
    (_a2 : A 10 10=7)
    (_a3lo : 0≤A 10 11) (_a3hi : A 10 11≤1) :
    A 11 8=7 ∧ A 11 9=8 ∧ A 11 10=8 ∧
      7≤A 11 11 ∧ A 11 11≤8 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    omega
  have _l10 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    omega
  have _l11 : L 10 11=0 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    omega
  have _tail : H 10 12≤1 := tr.high_bits 10 12
  have _h11 : H 10 11=0 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    omega
  have _h10 : H 10 10=0 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    omega
  have _h9 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    omega
  have _h8 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    omega
  have _bulk : A 10 7=0 := tr.even_bulk 10 (by omega)
  have eq8 := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
  change A 11 8=(A 10 8+L 10 8)%10+
    (A 10 7+H 10 8)%10 at eq8
  have eq9 := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
  change A 11 9=(A 10 9+L 10 9)%10+
    (A 10 8+H 10 9)%10 at eq9
  have eq10 := tr.step 10 (by decide) (by decide) 10 (by decide) (by decide)
  change A 11 10=(A 10 10+L 10 10)%10+
    (A 10 9+H 10 10)%10 at eq10
  have eq11 := tr.step 10 (by decide) (by decide) 11 (by decide) (by decide)
  change A 11 11=(A 10 11+L 10 11)%10+
    (A 10 10+H 10 11)%10 at eq11
  omega

private theorem head_three_two_sixteen_8
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 8 8=3) (_a1 : A 8 9=2)
    (_a2 : A 8 10=16)
    (_a3lo : 18≤A 8 11) (_a3hi : A 8 11≤18) :
    A 9 8=3 ∧ A 9 9=5 ∧ A 9 10=9 ∧
      16≤A 9 11 ∧ A 9 11≤16 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    omega
  have _l10 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    omega
  have _l11 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    omega
  have _tail : H 8 12≤1 := tr.high_bits 8 12
  have _h11 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    omega
  have _h10 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    omega
  have _h9 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    omega
  have _h8 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+
    (A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+
    (A 8 8+H 8 9)%10 at eq9
  have eq10 := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
  change A 9 10=(A 8 10+L 8 10)%10+
    (A 8 9+H 8 10)%10 at eq10
  have eq11 := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
  change A 9 11=(A 8 11+L 8 11)%10+
    (A 8 10+H 8 11)%10 at eq11
  omega

private theorem head_three_two_sixteen_9
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 9 8=3) (_a1 : A 9 9=5)
    (_a2 : A 9 10=9)
    (_a3lo : 16≤A 9 11) (_a3hi : A 9 11≤16) :
    A 10 8=7 ∧ A 10 9=11 ∧ A 10 10=9 ∧
      12≤A 10 11 ∧ A 10 11≤13 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    omega
  have _l10 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    omega
  have _l11 : L 9 11=0 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    omega
  have _tail : H 9 12≤1 := tr.high_bits 9 12
  have _h11 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    omega
  have _h10 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    omega
  have _h9 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 9 (by decide) (by decide) 8 (by decide) (by decide)
  change A 10 8=(A 9 8+L 9 8)%10+
    (A 9 8+H 9 9)%10 at eq8
  have eq9 := tr.step 9 (by decide) (by decide) 9 (by decide) (by decide)
  change A 10 9=(A 9 9+L 9 9)%10+
    (A 9 9+H 9 10)%10 at eq9
  have eq10 := tr.step 9 (by decide) (by decide) 10 (by decide) (by decide)
  change A 10 10=(A 9 10+L 9 10)%10+
    (A 9 10+H 9 11)%10 at eq10
  have eq11 := tr.step 9 (by decide) (by decide) 11 (by decide) (by decide)
  change A 10 11=(A 9 11+L 9 11)%10+
    (A 9 11+H 9 12)%10 at eq11
  omega

private theorem head_three_two_sixteen_10
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 10 8=7) (_a1 : A 10 9=11)
    (_a2 : A 10 10=9)
    (_a3lo : 12≤A 10 11) (_a3hi : A 10 11≤13) :
    A 11 8=7 ∧ A 11 9=9 ∧ A 11 10=2 ∧
      3≤A 11 11 ∧ A 11 11≤4 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    omega
  have _l10 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    omega
  have _l11 : L 10 11=1 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    omega
  have _tail : H 10 12≤1 := tr.high_bits 10 12
  have _h11 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    omega
  have _h10 : H 10 10=1 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    omega
  have _h9 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    omega
  have _h8 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    omega
  have _bulk : A 10 7=0 := tr.even_bulk 10 (by omega)
  have eq8 := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
  change A 11 8=(A 10 8+L 10 8)%10+
    (A 10 7+H 10 8)%10 at eq8
  have eq9 := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
  change A 11 9=(A 10 9+L 10 9)%10+
    (A 10 8+H 10 9)%10 at eq9
  have eq10 := tr.step 10 (by decide) (by decide) 10 (by decide) (by decide)
  change A 11 10=(A 10 10+L 10 10)%10+
    (A 10 9+H 10 10)%10 at eq10
  have eq11 := tr.step 10 (by decide) (by decide) 11 (by decide) (by decide)
  change A 11 11=(A 10 11+L 10 11)%10+
    (A 10 10+H 10 11)%10 at eq11
  omega

private theorem head_three_six_fourteen_8
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 8 8=3) (_a1 : A 8 9=6)
    (_a2 : A 8 10=14)
    (_a3lo : 18≤A 8 11) (_a3hi : A 8 11≤18) :
    A 9 8=3 ∧ A 9 9=9 ∧ A 9 10=11 ∧
      14≤A 9 11 ∧ A 9 11≤14 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    omega
  have _l10 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    omega
  have _l11 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    omega
  have _tail : H 8 12≤1 := tr.high_bits 8 12
  have _h11 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    omega
  have _h10 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    omega
  have _h9 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    omega
  have _h8 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+
    (A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+
    (A 8 8+H 8 9)%10 at eq9
  have eq10 := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
  change A 9 10=(A 8 10+L 8 10)%10+
    (A 8 9+H 8 10)%10 at eq10
  have eq11 := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
  change A 9 11=(A 8 11+L 8 11)%10+
    (A 8 10+H 8 11)%10 at eq11
  omega

private theorem head_three_eight_sixteen_8
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 8 8=3) (_a1 : A 8 9=8)
    (_a2 : A 8 10=16)
    (_a3lo : 18≤A 8 11) (_a3hi : A 8 11≤18) :
    A 9 8=3 ∧ A 9 9=11 ∧ A 9 10=15 ∧
      16≤A 9 11 ∧ A 9 11≤16 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    omega
  have _l10 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    omega
  have _l11 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    omega
  have _tail : H 8 12≤1 := tr.high_bits 8 12
  have _h11 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    omega
  have _h10 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    omega
  have _h9 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    omega
  have _h8 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+
    (A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+
    (A 8 8+H 8 9)%10 at eq9
  have eq10 := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
  change A 9 10=(A 8 10+L 8 10)%10+
    (A 8 9+H 8 10)%10 at eq10
  have eq11 := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
  change A 9 11=(A 8 11+L 8 11)%10+
    (A 8 10+H 8 11)%10 at eq11
  omega

private theorem two_ten_eleven_port_zero
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (ha : A 8 8=3) (hb : A 8 9=2) (hc : A 8 10=10) (hd : A 8 11=18) :
    A 11 8=7 ∧ H 11 9=0 := by
  rcases head_three_two_ten_8 A L H tr ha hb hc (by omega) (by omega) with
    ⟨a90,a91,a92,a93lo,a93hi⟩
  rcases head_three_two_ten_9 A L H tr a90 a91 a92 a93lo a93hi with
    ⟨a100,a101,a102,a103lo,a103hi⟩
  rcases head_three_two_ten_10 A L H tr a100 a101 a102 a103lo a103hi with
    ⟨a110,a111,_a112,_a113lo,_a113hi⟩
  have bit := tr.high_bits 11 10
  have step := tr.high 11 9 (by decide) (by decide)
  exact ⟨a110,by omega⟩

private theorem two_sixteen_eleven_port_zero
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (ha : A 8 8=3) (hb : A 8 9=2) (hc : A 8 10=16) (hd : A 8 11=18) :
    A 11 8=7 ∧ H 11 9=0 := by
  rcases head_three_two_sixteen_8 A L H tr ha hb hc (by omega) (by omega) with
    ⟨a90,a91,a92,a93lo,a93hi⟩
  rcases head_three_two_sixteen_9 A L H tr a90 a91 a92 a93lo a93hi with
    ⟨a100,a101,a102,a103lo,a103hi⟩
  rcases head_three_two_sixteen_10 A L H tr a100 a101 a102 a103lo a103hi with
    ⟨a110,a111,a112,_a113lo,_a113hi⟩
  have bit := tr.high_bits 11 11
  have high10 : H 11 10=0 := by
    have step := tr.high 11 10 (by decide) (by decide)
    omega
  have step := tr.high 11 9 (by decide) (by decide)
  exact ⟨a110,by omega⟩

private theorem six_fourteen_nine_port_one
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (ha : A 8 8=3) (hb : A 8 9=6) (hc : A 8 10=14) (hd : A 8 11=18) :
    A 9 8=3 ∧ H 9 9=1 := by
  rcases head_three_six_fourteen_8 A L H tr ha hb hc (by omega) (by omega) with
    ⟨a90,a91,a92,_a93lo,_a93hi⟩
  have bit := tr.high_bits 9 11
  have high10 : H 9 10=1 := by
    have step := tr.high 9 10 (by decide) (by decide)
    omega
  have step := tr.high 9 9 (by decide) (by decide)
  exact ⟨a90,by omega⟩

private theorem eight_sixteen_nine_port_one
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (ha : A 8 8=3) (hb : A 8 9=8) (hc : A 8 10=16) (hd : A 8 11=18) :
    A 9 8=3 ∧ H 9 9=1 := by
  rcases head_three_eight_sixteen_8 A L H tr ha hb hc (by omega) (by omega) with
    ⟨a90,a91,_a92,_a93lo,_a93hi⟩
  have bit := tr.high_bits 9 10
  have step := tr.high 9 9 (by decide) (by decide)
  exact ⟨a90,by omega⟩

theorem returning_head_three_odd_margin_prefixes_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=3)
    (hprefix :
      (cell (fullRow k R 8) 9=2 ∧
        (cell (fullRow k R 8) 10=10 ∨ cell (fullRow k R 8) 10=16)) ∨
      (cell (fullRow k R 8) 9=4 ∧ cell (fullRow k R 8) 10=12) ∨
      (cell (fullRow k R 8) 9=6 ∧ cell (fullRow k R 8) 10=14) ∨
      (cell (fullRow k R 8) 9=8 ∧ cell (fullRow k R 8) 10=16))
    (hd : cell (fullRow k R 8) 11=18) : False := by
  have tr := existingThreeFourLateActualTrace k R hk h hw
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have range := returning_phase_eight_first_cap_range k R hk h (by omega)
  rcases hprefix with ⟨second,third⟩ | ⟨second,third⟩ | ⟨second,third⟩ | ⟨second,third⟩
  · rcases third with ten | sixteen
    · have port := two_ten_eleven_port_zero _ _ _ tr ha second ten hd
      rcases crop.2.2.2.2.2 with one | three | five | seven <;> omega
    · have port := two_sixteen_eleven_port_zero _ _ _ tr ha second sixteen hd
      rcases crop.2.2.2.2.2 with one | three | five | seven <;> omega
  · exact returning_phase_eight_three_four_ten_twelve_prefix_impossible
      k R hk h hw ha second (Or.inr third) hd
  · have port := six_fourteen_nine_port_one _ _ _ tr ha second third hd
    rcases range.2 with small | large <;> omega
  · have port := eight_sixteen_nine_port_one _ _ _ tr ha second third hd
    rcases range.2 with small | large <;> omega

#print axioms returning_head_three_odd_margin_prefixes_impossible
end NeutralNineCap.EightBulkHeadThreeOddMarginPrefixes
