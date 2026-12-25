import P196.W20ScalarT240.Terminal20ThreeThreeEarlierProfiles
import P196.W20ScalarT240.Terminal17HighFirstEight
import P196.W20ScalarT240.Terminal16HighNinthDomain
import P196.W20ScalarT240.Terminal17HighNinthFromTwenty
import P196.W20ScalarT240.Terminal16NinthThreeTwelveCut

namespace W20ScalarT240.Terminal20ThreeThreeHighNinthCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase20_three_three_high_ninth_not_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,17]) :
    (rows.getD (b+20) []).getD 8 0≠15 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  change (Q 18).take 4=[1,15,12,17] at h18
  intro hN
  change a 20 8=15 at hN
  have profiles := Terminal20ThreeThreeEarlierProfiles.caps_phase20_three_three_earlier_profiles
    width rows hc b hb h20 hA hB hC hD
  rcases profiles with ⟨hw8,p20eight,p19eight,h194,h195,h196,h197,h198,h188,l188,branches⟩
  rcases branches with low | high
  · have p18four : (Q 18).take 4=[1,15,12,8] := by
      simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 4) low.1
    have bad : (8 : Nat)=17 :=
      congrArg (fun K : List Nat => K.getD 3 0) (p18four.symm.trans h18)
    exact (by decide : ¬(8 : Nat)=17) bad
  · rcases high with ⟨p18eight,p17six,h174,h175,h176,hT,hU⟩
    have p20three : (Q 20).take 3=[12,15,9] := by
      simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) p20eight
    have p19three : (Q 19).take 3=[6,7,9] := by
      simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) p19eight
    have earlier := Terminal16To18LowProfiles.caps_phase16_to18_low_profiles
      width rows hc b hb 17 (Or.inr rfl) p20three p19three h18
    rcases earlier with ⟨p16five,hP,hX,hR,earlier_branches⟩
    change (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] at p16five
    have hS : a 16 4=7 ∨ a 16 4=16 := by
      rcases earlier_branches with low | high
      · exact False.elim ((by decide : ¬(17 : Nat)=8) low.2.2.1)
      · exact high.2.2.2
    have hlen16 : (Q 16).length=width :=
      (caps_head_data width rows hc (b+16)
        (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
    have idx16 (k : Nat) (hk : k<10) : k<(Q 16).length := by
      rw [hlen16]
      exact Nat.lt_of_lt_of_le hk hw10
    have p16six : (Q 16).take 6=[17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5] := by
      rw [take_succ_getD (Q 16) 5 (idx16 5 (by decide)),p16five] <;> rfl
    have p16seven : (Q 16).take 7=[17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6] := by
      rw [take_succ_getD (Q 16) 6 (idx16 6 (by decide)),p16six] <;> rfl
    rcases Terminal17HighFirstEight.caps_phase17_high_first_eight
      width rows hc b hb hw8 p17six h176 p18eight with ⟨p17eight,h177,h178⟩
    have hw9 : 9≤width := Nat.le_trans (by decide : 9≤10) hw10
    have domains := Terminal16HighNinthDomain.caps_phase16_high_ninth_domain
      width rows hc b hb hw9
      (a 16 1) (a 16 2) (a 16 3) (a 16 4) (a 16 5) (a 16 6)
      hP hX hR hS hT hU p16seven p17eight
    have p16eight : (Q 16).take 8=[17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6,a 16 7] := by
      rw [take_succ_getD (Q 16) 7 (idx16 7 (by decide)),p16seven] <;> rfl
    have p16nine : (Q 16).take 9=[17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6,a 16 7,a 16 8] := by
      rw [take_succ_getD (Q 16) 8 (idx16 8 (by decide)),p16eight] <;> rfl
    have hlen20 : (Q 20).length=width :=
      (caps_head_data width rows hc (b+20)
        (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
    have idx20 : 8<(Q 20).length := by
      rw [hlen20]
      exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9
    have p20nine : (Q 20).take 9=[12,15,9,3,3,14,2,16,15] := by
      rw [take_succ_getD (Q 20) 8 idx20,p20eight]
      change [12,15,9,3,3,14,2,16]++[a 20 8]=[12,15,9,3,3,14,2,16,15]
      rw [hN]
      rfl
    rcases Terminal17HighNinthFromTwenty.caps_phase17_high_ninth_from_twenty
      width rows hc b hb hw9 p17eight h178 p18eight h188 p19eight h198 p20nine with
      ⟨p17nine,p18nine,p19nine,h179,h199⟩
    exact Terminal16NinthThreeTwelveCut.caps_phase16_ninth_three_twelve_thirteen_impossible
      width rows hc b hb hw10
      (a 16 1) (a 16 2) (a 16 3) (a 16 4) (a 16 5) (a 16 6) (a 16 7) (a 16 8)
      domains.2 p16nine p17nine h179

#print axioms caps_phase20_three_three_high_ninth_not_fifteen
end W20ScalarT240.Terminal20ThreeThreeHighNinthCut
