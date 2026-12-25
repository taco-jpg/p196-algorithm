import P196.W20ScalarT240.Terminal20ThreeThreeEarlierProfiles
import P196.W20ScalarT240.Terminal17LowFirstEight
import P196.W20ScalarT240.Terminal16LowNinthDomain
import P196.W20ScalarT240.Terminal17LowNinthFromTwenty

namespace W20ScalarT240.Terminal20ThreeThreeLowNinthProfile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase20_three_three_low_ninth_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw9 : 9≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    (Q 18).take 9=[1,15,12,8,12,12,17,9,7] ∧
    (Q 19).take 9=[6,7,9,11,11,6,11,7,17] ∧ c 19 9=1 ∧
    (a 16 7=5 ∨ a 16 7=14) ∧
    (((Q 17).take 9=[10,7,6,4,6,6,8,9,13] ∧ c 17 9=1 ∧
       (a 16 8=4 ∨ a 16 8=13)) ∨
     ((Q 17).take 9=[10,7,6,4,6,6,8,14,13] ∧ c 17 9=0 ∧
       ((a 16 8=9 ∧ c 16 9=0 ∧ a 16 7=5) ∨ a 16 8=18))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 18).take 4=[1,15,12,8] at h18
  change a 20 8=15 at hN
  have profiles := Terminal20ThreeThreeEarlierProfiles.caps_phase20_three_three_earlier_profiles
    width rows hc b hb h20 hA hB hC hD
  rcases profiles with ⟨hw8,p20eight,p19eight,h194,h195,h196,h197,h198,h188,l188,branches⟩
  rcases branches with low | high
  · rcases low with ⟨p18eight,p17six,h174,h175,h176,hT,hU⟩
    have p20three : (Q 20).take 3=[12,15,9] := by
      simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) p20eight
    have p19three : (Q 19).take 3=[6,7,9] := by
      simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) p19eight
    have earlier := Terminal16To18LowProfiles.caps_phase16_to18_low_profiles
      width rows hc b hb 8 (Or.inl rfl) p20three p19three h18
    rcases earlier with ⟨p16five,hP,hX,hR,earlier_branches⟩
    change (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] at p16five
    have hS : a 16 4=3 ∨ a 16 4=12 := by
      rcases earlier_branches with low | high
      · exact low.2.2.2
      · exact False.elim ((by decide : ¬(8 : Nat)=17) high.2.2.1)
    have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
      (caps_head_data width rows hc (b+s)
        (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
    have idx (s : Nat) (hs : s≤20) (k : Nat) (hk : k<9) : k<(Q s).length := by
      rw [hlen s hs]
      exact Nat.lt_of_lt_of_le hk hw9
    have p16six : (Q 16).take 6=[17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5] := by
      rw [take_succ_getD (Q 16) 5 (idx 16 (by decide) 5 (by decide)),p16five] <;> rfl
    have p16seven : (Q 16).take 7=[17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6] := by
      rw [take_succ_getD (Q 16) 6 (idx 16 (by decide) 6 (by decide)),p16six] <;> rfl
    rcases Terminal17LowFirstEight.caps_phase17_low_first_eight
      width rows hc b hb hw8 p17six h176 p18eight with ⟨p17cases,h177,h178⟩
    have p17seven : (Q 17).take 7=[10,7,6,4,6,6,8] := by
      rcases p17cases with nine | fourteen
      · simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 7) nine
      · simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 7) fourteen
    have p17eight : (Q 17).take 8=[10,7,6,4,6,6,8,a 17 7] := by
      rw [take_succ_getD (Q 17) 7 (idx 17 (by decide) 7 (by decide)),p17seven] <;> rfl
    have hZ : a 17 7=9 ∨ a 17 7=14 := by
      rcases p17cases with nine | fourteen
      · exact Or.inl (congrArg (fun K : List Nat => K.getD 7 0) (p17eight.symm.trans nine))
      · exact Or.inr (congrArg (fun K : List Nat => K.getD 7 0) (p17eight.symm.trans fourteen))
    have domains := Terminal16LowNinthDomain.caps_phase16_low_ninth_domain
      width rows hc b hb hw9
      (a 16 1) (a 16 2) (a 16 3) (a 16 4) (a 16 5) (a 16 6) (a 17 7)
      hP hX hR hS hT hU hZ p16seven p17eight
    have p20nine : (Q 20).take 9=[12,15,9,3,3,14,2,16,15] := by
      rw [take_succ_getD (Q 20) 8 (idx 20 (by decide) 8 (by decide)),p20eight]
      change [12,15,9,3,3,14,2,16]++[a 20 8]=[12,15,9,3,3,14,2,16,15]
      rw [hN]
      rfl
    rcases Terminal17LowNinthFromTwenty.caps_phase17_low_ninth_from_twenty
      width rows hc b hb hw9 (a 17 7) hZ p17eight h178 p18eight h188 p19eight h198 p20nine with
      ⟨p17nine,p18nine,p19nine,carry_cases,h199⟩
    refine ⟨p18nine,p19nine,h199,domains.1,?_⟩
    rcases carry_cases with nine | fourteen
    · refine Or.inl ⟨?_,nine.2,?_⟩
      · simpa only [nine.1] using p17nine
      · rcases domains.2 with d9 | d14
        · exact d9.2
        · have bad : (9 : Nat)=14 := nine.1.symm.trans d14.1
          exact False.elim ((by decide : ¬(9 : Nat)=14) bad)
    · refine Or.inr ⟨?_,fourteen.2,?_⟩
      · simpa only [fourteen.1] using p17nine
      · rcases domains.2 with d9 | d14
        · have bad : (14 : Nat)=9 := fourteen.1.symm.trans d9.1
          exact False.elim ((by decide : ¬(14 : Nat)=9) bad)
        · exact d14.2
  · have p18four : (Q 18).take 4=[1,15,12,17] := by
      simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 4) high.1
    have bad : (17 : Nat)=8 :=
      congrArg (fun K : List Nat => K.getD 3 0) (p18four.symm.trans h18)
    exact False.elim ((by decide : ¬(17 : Nat)=8) bad)

#print axioms caps_phase20_three_three_low_ninth_fifteen_profile
end W20ScalarT240.Terminal20ThreeThreeLowNinthProfile
