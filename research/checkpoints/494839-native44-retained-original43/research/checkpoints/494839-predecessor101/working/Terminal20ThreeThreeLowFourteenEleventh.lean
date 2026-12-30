import P196.W20ScalarT240.Terminal20ThreeThreeLowFourteenTenth
import P196.W20ScalarT240.Terminal16LowNineEleventhDomain

namespace W20ScalarT240.Terminal20ThreeThreeLowFourteenEleventh
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase20_three_three_low_next_ninth_fourteen_eleventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)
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
    (h21 : (rows.getD (b+21) []).getD 8 0=14) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    a 20 9=8 ∧ c 20 9=0 ∧ a 19 9=13 ∧ c 19 10=1 ∧
    (((Q 17).take 9=[10,7,6,4,6,6,8,9,13] ∧
      ((a 16 8=4 ∧ a 16 9=9 ∧ c 16 10=0 ∧ lowCarry (b+16) (Q 16) 10=0) ∨ a 16 9=18) ∧
      ((a 18 9=6 ∧ c 18 9=0 ∧ a 17 9=12 ∧ c 17 10=1 ∧
        ((a 16 9=9 ∧ a 16 10=3) ∨ (a 16 9=18 ∧ (a 16 10=3 ∨ a 16 10=12)))) ∨
       (a 18 9=15 ∧ c 18 9=1 ∧ a 17 9=17 ∧ c 17 10=0 ∧
        ((a 16 9=9 ∧ a 16 10=8) ∨ (a 16 9=18 ∧ (a 16 10=8 ∨ a 16 10=17)))))) ∨
     ((Q 17).take 9=[10,7,6,4,6,6,8,14,13] ∧
      a 18 9=15 ∧ c 18 9=1 ∧ a 17 9=7 ∧ c 17 10=0 ∧
      (a 16 9=4 ∨ a 16 9=13) ∧ (a 16 10=3 ∨ a 16 10=12))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  rcases Terminal20ThreeThreeLowFourteenTenth.caps_phase20_three_three_low_next_ninth_fourteen
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 with
    ⟨a20eight,h209,a19thirteen,h1910,cases⟩
  refine ⟨a20eight,h209,a19thirteen,h1910,?_⟩
  rcases cases with low | high
  · rcases low with ⟨p17,tdom,later⟩
    have hw9 : 9≤width := Nat.le_trans (by decide : 9≤11) hw11
    have oldprofile := Terminal20ThreeThreeLowNinthProfile.caps_phase20_three_three_low_ninth_fifteen_profile
      width rows hc b hb hw9 h20 hA hB hC hD h18 hN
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
    have idx (s : Nat) (hs : s≤20) (k : Nat) (hk : k<11) : k<(Q s).length := by
      rw [hlen s hs]
      exact Nat.lt_of_lt_of_le hk hw11
    have p16ten : (Q 16).take 10=
        [17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6,a 16 7,a 16 8,a 16 9] := by
      rw [take_succ_getD (Q 16) 9 (idx 16 (by decide) 9 (by decide)),
        take_succ_getD (Q 16) 8 (idx 16 (by decide) 8 (by decide)),
        take_succ_getD (Q 16) 7 (idx 16 (by decide) 7 (by decide)),
        take_succ_getD (Q 16) 6 (idx 16 (by decide) 6 (by decide)),
        take_succ_getD (Q 16) 5 (idx 16 (by decide) 5 (by decide)),p16five] <;> rfl
    have p17ten : (Q 17).take 10=[10,7,6,4,6,6,8,9,13,a 17 9] := by
      rw [take_succ_getD (Q 17) 9 (idx 17 (by decide) 9 (by decide)),p17] <;> rfl
    have hB17 : a 17 9=12 ∨ a 17 9=17 :=
      later.elim (fun x => Or.inl x.2.2.1) (fun x => Or.inr x.2.2.1)
    have source_cases : a 16 9=18 ∨
        (a 16 9=9 ∧ c 16 10=0 ∧ lowCarry (b+16) (Q 16) 10=0) :=
      tdom.elim (fun x => Or.inr ⟨x.2.1,x.2.2.1,x.2.2.2⟩) Or.inl
    have domains := Terminal16LowNineEleventhDomain.caps_phase16_low_nine_eleventh_domain
      width rows hc b hb hw11 (a 16 1) (a 16 2) (a 16 3) (a 16 4)
      (a 16 5) (a 16 6) (a 16 7) (a 16 8) (a 16 9) (a 17 9)
      hB17 p16ten p17ten source_cases
    have for12 (h : a 17 9=12) :
        (a 16 9=9 ∧ a 16 10=3) ∨ (a 16 9=18 ∧ (a 16 10=3 ∨ a 16 10=12)) := by
      rcases domains with twelve | seventeen
      · exact twelve.2
      · exact False.elim ((by decide : ¬(12 : Nat)=17) (h.symm.trans seventeen.1))
    have for17 (h : a 17 9=17) :
        (a 16 9=9 ∧ a 16 10=8) ∨ (a 16 9=18 ∧ (a 16 10=8 ∨ a 16 10=17)) := by
      rcases domains with twelve | seventeen
      · exact False.elim ((by decide : ¬(12 : Nat)=17) (twelve.1.symm.trans h))
      · exact seventeen.2
    refine Or.inl ⟨p17,tdom,?_⟩
    rcases later with six | fifteen
    · exact Or.inl ⟨six.1,six.2.1,six.2.2.1,six.2.2.2,for12 six.2.2.1⟩
    · exact Or.inr ⟨fifteen.1,fifteen.2.1,fifteen.2.2.1,fifteen.2.2.2,for17 fifteen.2.2.1⟩
  · exact Or.inr high

#print axioms caps_phase20_three_three_low_next_ninth_fourteen_eleventh
end W20ScalarT240.Terminal20ThreeThreeLowFourteenEleventh
