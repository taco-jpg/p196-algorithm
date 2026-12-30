import P196.W20ScalarT240.Terminal16EleventhThreeTwelveBound
import P196.W20ScalarT240.Terminal18FourteenEleventhSources
import P196.W20ScalarT240.Terminal17FourteenEleventhAffine
import P196.W20ScalarT240.Terminal20ThreeThreeLowFourteenEleventh

namespace W20ScalarT240.Terminal20FourteenSixNextCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase16_to19_six_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw12 : 12≤width)
    (P X R S T U V W A C : Nat) (hC : C=3 ∨ C=12)
    (h16 : (rows.getD (b+16) []).take 11=[17,P,X,R,S,T,U,V,W,A,C])
    (h17 : (rows.getD (b+17) []).take 10=[10,7,6,4,6,6,8,9,13,12])
    (h1710 : highCarry (b+17) (rows.getD (b+17) []) 10=1)
    (h18 : (rows.getD (b+18) []).take 10=[1,15,12,8,12,12,17,9,7,6])
    (h19 : (rows.getD (b+19) []).take 11=[6,7,9,11,11,6,11,7,17,13,14]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let Y := (Q 18).getD 10 0
  let Z := (Q 17).getD 10 0
  let eta := highCarry (b+17) (Q 17) 11
  have hw11 : 11≤width := Nat.le_trans (by decide : 11≤12) hw12
  have hlen (s : Nat) (hs : s≤18) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
  have idx (s : Nat) (hs : s≤18) : 10<(Q s).length := by rw [hlen s hs]; omega
  have p17eleven : (Q 17).take 11=[10,7,6,4,6,6,8,9,13,12,Z] := by
    rw [take_succ_getD (Q 17) 10 (idx 17 (by decide)),h17] <;> rfl
  have p18eleven : (Q 18).take 11=[1,15,12,8,12,12,17,9,7,6,Y] := by
    rw [take_succ_getD (Q 18) 10 (idx 18 (by decide)),h18] <;> rfl
  have earlier := Terminal18FourteenEleventhSources.caps_phase18_fourteen_eleventh_sources
    width rows hc b hb hw11 6 14 (Or.inl rfl) (Or.inr (Or.inr rfl)) h18 h19
  have hY : Y=8 ∨ Y=17 := by
    rcases earlier with nine | ten | fourteen
    · exact False.elim ((by decide : (14 : Nat)≠9) nine.1)
    · exact False.elim ((by decide : (14 : Nat)≠10) ten.1)
    · exact fourteen.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have affine := Terminal17FourteenEleventhAffine.caps_phase17_fourteen_eleventh_affine
    width rows hc b hb hw11 9 12 6 Y
    (by rcases hY with h | h <;> omega) (by rcases hY with h | h <;> omega)
    h17 p18eleven (Or.inl ⟨rfl,rfl,h1710⟩)
  have heta : eta≤1 := affine.1
  have balance : Y+19=2*Z+eta := by
    rcases affine.2 with wanted | other | other
    · exact wanted.2.2.2
    · exact False.elim ((by decide : (12 : Nat)≠17) other.2.1)
    · exact False.elim ((by decide : (9 : Nat)≠14) other.1)
  have upper := Terminal16EleventhThreeTwelveBound.caps_phase16_eleventh_three_twelve_upper
    width rows hc b hb hw12 P X R S T U V W A C Z hC h16 p17eleven
  change Z≤13 ∧ (Z=13 → eta=0) at upper
  rcases hY with eight | seventeen
  · have z13 : Z=13 := by omega
    have eta0 := upper.2 z13
    omega
  · omega

theorem caps_phase20_low_fourteen_six_next_not_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw12 : 12≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15)
    (h21 : (rows.getD (b+21) []).getD 8 0=14)
    (h186 : (rows.getD (b+18) []).getD 9 0=6) :
    (rows.getD (b+19) []).getD 10 0≠14 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  have hw11 : 11≤width := Nat.le_trans (by decide : 11≤12) hw12
  rcases Terminal20ThreeThreeLowFourteenEleventh.caps_phase20_three_three_low_next_ninth_fourteen_eleventh
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 with
    ⟨a20eight,h209,a19thirteen,h1910,cases⟩
  change (Q 19).getD 9 0=13 at a19thirteen
  intro h14
  rcases cases with low | high
  · rcases low with ⟨p17nine,tdom,later⟩
    rcases later with six | fifteen
    · rcases six with ⟨_,_,a17twelve,h1710,domains⟩
      change (Q 17).getD 9 0=12 at a17twelve
      have hC16 : a 16 10=3 ∨ a 16 10=12 :=
        domains.elim (fun h => Or.inl h.2) (fun h => h.2)
      have hw9 : 9≤width := Nat.le_trans (by decide : 9≤12) hw12
      have oldprofile := Terminal20ThreeThreeLowNinthProfile.caps_phase20_three_three_low_ninth_fifteen_profile
        width rows hc b hb hw9 h20 hA hB hC hD h18 hN
      have p18nine := oldprofile.1
      have p19nine := oldprofile.2.1
      have p20three : (Q 20).take 3=[12,15,9] := by
        simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) h20
      have p19three : (Q 19).take 3=[6,7,9] := by
        simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) p19nine
      have p16five := (Terminal16To18LowProfiles.caps_phase16_to18_low_profiles
        width rows hc b hb 8 (Or.inl rfl) p20three p19three h18).1
      change (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] at p16five
      have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
        (caps_head_data width rows hc (b+s)
          (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
      have idx (s : Nat) (hs : s≤20) (k : Nat) (hk : k<12) : k<(Q s).length := by
        rw [hlen s hs]
        exact Nat.lt_of_lt_of_le hk hw12
      have p16eleven : (Q 16).take 11=
          [17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6,a 16 7,a 16 8,a 16 9,a 16 10] := by
        rw [take_succ_getD (Q 16) 10 (idx 16 (by decide) 10 (by decide)),
          take_succ_getD (Q 16) 9 (idx 16 (by decide) 9 (by decide)),
          take_succ_getD (Q 16) 8 (idx 16 (by decide) 8 (by decide)),
          take_succ_getD (Q 16) 7 (idx 16 (by decide) 7 (by decide)),
          take_succ_getD (Q 16) 6 (idx 16 (by decide) 6 (by decide)),
          take_succ_getD (Q 16) 5 (idx 16 (by decide) 5 (by decide)),p16five] <;> rfl
      have p17ten : (Q 17).take 10=[10,7,6,4,6,6,8,9,13,12] := by
        rw [take_succ_getD (Q 17) 9 (idx 17 (by decide) 9 (by decide)),p17nine,a17twelve]
        rfl
      have p18ten : (Q 18).take 10=[1,15,12,8,12,12,17,9,7,6] := by
        rw [take_succ_getD (Q 18) 9 (idx 18 (by decide) 9 (by decide)),p18nine,h186]
        rfl
      have p19eleven : (Q 19).take 11=[6,7,9,11,11,6,11,7,17,13,14] := by
        rw [take_succ_getD (Q 19) 10 (idx 19 (by decide) 10 (by decide)),
          take_succ_getD (Q 19) 9 (idx 19 (by decide) 9 (by decide)),p19nine,a19thirteen,h14]
        rfl
      exact caps_phase16_to19_six_fourteen_excluded width rows hc b hb hw12
        (a 16 1) (a 16 2) (a 16 3) (a 16 4) (a 16 5) (a 16 6)
        (a 16 7) (a 16 8) (a 16 9) (a 16 10) hC16
        p16eleven p17ten h1710 p18ten p19eleven
    · exact False.elim ((by decide : (6 : Nat)≠15) (h186.symm.trans fifteen.1))
  · exact False.elim ((by decide : (6 : Nat)≠15) (h186.symm.trans high.2.1))

#print axioms caps_phase16_to19_six_fourteen_excluded
#print axioms caps_phase20_low_fourteen_six_next_not_fourteen
end W20ScalarT240.Terminal20FourteenSixNextCut
