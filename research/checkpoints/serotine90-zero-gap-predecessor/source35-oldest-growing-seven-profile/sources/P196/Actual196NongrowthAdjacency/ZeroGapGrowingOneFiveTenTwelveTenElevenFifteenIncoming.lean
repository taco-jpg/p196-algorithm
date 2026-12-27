import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME growing row with next prefix [1,5,10,12,10,11,15]
has a seven-cell profile whose seven bits are actual carry values.
The first six bits are low cuts2..7 and the last bit is the reflected cutS-7.
All coefficients and both complete carry vectors are retained. There is
no claim that every local bit assignment is globally realizable.
The private growing emission helper is copied literally from accepted
ZeroGapTwoElevenIncomingClock source5207a3; no clock proof is recompiled.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapGrowingOneFiveTenTwelveTenElevenFifteenIncoming

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem growing_successor_emission
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i+1 < L)
    (hG : carry q L = 1) :
    nextColumns q L (i+1) =
      (q (i+1) + carry q (i+1)) % 10 +
        (q i + carry q (L-(i+1))) % 10 := by
  have hd := folded_delay_update q L i (by omega) hq.2.2.2.1
  have hindex : L-1-i = L-(i+1) := by omega
  rw [hindex] at hd
  have he := folded_emission_overflow q L (i+1) hi hG
  rw [hd] at he
  exact he

theorem growing_one_five_ten_twelve_ten_eleven_fifteen_profile
    (s : Nat → Nat) (S : Nat)
    (hs : Admissible S s) (hS : 7 ≤ S)
    (hG : carry s S = 1)
    (hHead : [nextColumns s S 0,nextColumns s S 1,nextColumns s S 2,
      nextColumns s S 3,nextColumns s S 4,nextColumns s S 5,nextColumns s S 6] =
      [1,5,10,12,10,11,15]) :
    ∃ a b c d e f g : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧
      [s 0,s 1,s 2,s 3,s 4,s 5,s 6] =
        [10,4+9*a,6+9*b,6+9*c,4+9*d,7+9*e,8+9*f] ∧
      [carry s 0,carry s 1,carry s 2,carry s 3,
        carry s 4,carry s 5,carry s 6,carry s 7] = [0,1,a,b,c,d,e,f] ∧
      [carry s S,carry s (S-1),carry s (S-2),carry s (S-3),
        carry s (S-4),carry s (S-5),carry s (S-6),carry s (S-7)] =
        [1,a,b,c,d,e,f,g] := by
  have h0 : nextColumns s S 0 = 1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hHead
  have h1 : nextColumns s S 1 = 5 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hHead
  have h2 : nextColumns s S 2 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hHead
  have h3 : nextColumns s S 3 = 12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hHead
  have h4 : nextColumns s S 4 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hHead
  have h5 : nextColumns s S 5 = 11 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hHead
  have h6 : nextColumns s S 6 = 15 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hHead
  have bS0 := hs.2.2.1 0 (by omega)
  have bS1 := hs.2.2.1 1 (by omega)
  have bS2 := hs.2.2.1 2 (by omega)
  have bS3 := hs.2.2.1 3 (by omega)
  have bS4 := hs.2.2.1 4 (by omega)
  have bS5 := hs.2.2.1 5 (by omega)
  have bS6 := hs.2.2.1 6 (by omega)
  have hPositive := hs.2.1
  have hLow0 : carry s 0 = 0 := rfl
  have bLow1 := carry_bounded s S hs.2.2.1 1 (by omega)
  have bLow2 := carry_bounded s S hs.2.2.1 2 (by omega)
  have bLow3 := carry_bounded s S hs.2.2.1 3 (by omega)
  have bLow4 := carry_bounded s S hs.2.2.1 4 (by omega)
  have bLow5 := carry_bounded s S hs.2.2.1 5 (by omega)
  have bLow6 := carry_bounded s S hs.2.2.1 6 (by omega)
  have bLow7 := carry_bounded s S hs.2.2.1 7 (by omega)
  have bHigh1 := carry_bounded s S hs.2.2.1 (S-1) (Nat.sub_le S 1)
  have bHigh2 := carry_bounded s S hs.2.2.1 (S-2) (Nat.sub_le S 2)
  have bHigh3 := carry_bounded s S hs.2.2.1 (S-3) (Nat.sub_le S 3)
  have bHigh4 := carry_bounded s S hs.2.2.1 (S-4) (Nat.sub_le S 4)
  have bHigh5 := carry_bounded s S hs.2.2.1 (S-5) (Nat.sub_le S 5)
  have bHigh6 := carry_bounded s S hs.2.2.1 (S-6) (Nat.sub_le S 6)
  have bHigh7 := carry_bounded s S hs.2.2.1 (S-7) (Nat.sub_le S 7)
  have hOuter := next_column_overflow_outer s S hs.1 hG
  rw [h0] at hOuter
  have hS0 : s 0 = 10 := by omega
  have hLow1 : carry s 1 = 1 := by omega
  have hIndex1 : S-1-1 = S-2 := by omega
  obtain ⟨hLow2, hHigh1⟩ :=
    folded_carry_transition s S 1 (by omega) hs.2.2.2.1
  change carry s 2 = (s 1 + carry s 1) / 10 at hLow2
  rw [hIndex1] at hHigh1
  have hEmit1 := growing_successor_emission s S 0 hs (by omega) hG
  change nextColumns s S 1 =
    (s 1 + carry s 1) % 10 + (s 0 + carry s (S-1)) % 10 at hEmit1
  rw [h1] at hEmit1
  have hCell1 : s 1 = 4 + 9 * carry s 2 ∧
      carry s (S-1) = carry s 2 := by omega
  obtain ⟨hS1, hPort1⟩ := hCell1
  have hIndex2 : S-1-2 = S-3 := by omega
  obtain ⟨hLow3, hHigh2⟩ :=
    folded_carry_transition s S 2 (by omega) hs.2.2.2.1
  change carry s 3 = (s 2 + carry s 2) / 10 at hLow3
  rw [hIndex2] at hHigh2
  have hEmit2 := growing_successor_emission s S 1 hs (by omega) hG
  change nextColumns s S 2 =
    (s 2 + carry s 2) % 10 + (s 1 + carry s (S-2)) % 10 at hEmit2
  rw [h2] at hEmit2
  have hCell2 : s 2 = 6 + 9 * carry s 3 ∧
      carry s (S-2) = carry s 3 := by omega
  obtain ⟨hS2, hPort2⟩ := hCell2
  have hIndex3 : S-1-3 = S-4 := by omega
  obtain ⟨hLow4, hHigh3⟩ :=
    folded_carry_transition s S 3 (by omega) hs.2.2.2.1
  change carry s 4 = (s 3 + carry s 3) / 10 at hLow4
  rw [hIndex3] at hHigh3
  have hEmit3 := growing_successor_emission s S 2 hs (by omega) hG
  change nextColumns s S 3 =
    (s 3 + carry s 3) % 10 + (s 2 + carry s (S-3)) % 10 at hEmit3
  rw [h3] at hEmit3
  have hCell3 : s 3 = 6 + 9 * carry s 4 ∧
      carry s (S-3) = carry s 4 := by omega
  obtain ⟨hS3, hPort3⟩ := hCell3
  have hIndex4 : S-1-4 = S-5 := by omega
  obtain ⟨hLow5, hHigh4⟩ :=
    folded_carry_transition s S 4 (by omega) hs.2.2.2.1
  change carry s 5 = (s 4 + carry s 4) / 10 at hLow5
  rw [hIndex4] at hHigh4
  have hEmit4 := growing_successor_emission s S 3 hs (by omega) hG
  change nextColumns s S 4 =
    (s 4 + carry s 4) % 10 + (s 3 + carry s (S-4)) % 10 at hEmit4
  rw [h4] at hEmit4
  have hCell4 : s 4 = 4 + 9 * carry s 5 ∧
      carry s (S-4) = carry s 5 := by omega
  obtain ⟨hS4, hPort4⟩ := hCell4
  have hIndex5 : S-1-5 = S-6 := by omega
  obtain ⟨hLow6, hHigh5⟩ :=
    folded_carry_transition s S 5 (by omega) hs.2.2.2.1
  change carry s 6 = (s 5 + carry s 5) / 10 at hLow6
  rw [hIndex5] at hHigh5
  have hEmit5 := growing_successor_emission s S 4 hs (by omega) hG
  change nextColumns s S 5 =
    (s 5 + carry s 5) % 10 + (s 4 + carry s (S-5)) % 10 at hEmit5
  rw [h5] at hEmit5
  have hCell5 : s 5 = 7 + 9 * carry s 6 ∧
      carry s (S-5) = carry s 6 := by omega
  obtain ⟨hS5, hPort5⟩ := hCell5
  have hIndex6 : S-1-6 = S-7 := by omega
  obtain ⟨hLow7, hHigh6⟩ :=
    folded_carry_transition s S 6 (by omega) hs.2.2.2.1
  change carry s 7 = (s 6 + carry s 6) / 10 at hLow7
  rw [hIndex6] at hHigh6
  have hEmit6 := growing_successor_emission s S 5 hs (by omega) hG
  change nextColumns s S 6 =
    (s 6 + carry s 6) % 10 + (s 5 + carry s (S-6)) % 10 at hEmit6
  rw [h6] at hEmit6
  have hCell6 : s 6 = 8 + 9 * carry s 7 ∧
      carry s (S-6) = carry s 7 := by omega
  obtain ⟨hS6, hPort6⟩ := hCell6
  refine ⟨carry s 2,carry s 3,carry s 4,carry s 5,carry s 6,carry s 7,
    carry s (S-7),bLow2,bLow3,bLow4,bLow5,bLow6,bLow7,bHigh7,?_,?_,?_⟩
  · simp only [hS0,hS1,hS2,hS3,hS4,hS5,hS6]
  · simp only [hLow0,hLow1]
  · simp only [hG,hPort1,hPort2,hPort3,hPort4,hPort5,hPort6]

#print axioms growing_one_five_ten_twelve_ten_eleven_fifteen_profile

end P196.Actual196NongrowthAdjacency.ZeroGapGrowingOneFiveTenTwelveTenElevenFifteenIncoming
