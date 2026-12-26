import P196.W20ScalarT240.Terminal20ThreeThreeLowTwelveTenth
import P196.W20ScalarT240.Terminal16LowNineEleventhRefinement
import P196.W20ScalarT240.Terminal16LowFourNineEleventhDomain

namespace W20ScalarT240.Terminal20ThreeThreeLowTwelveEleventh
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase20_three_three_low_next_ninth_twelve_eleventh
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
    (h21 : (rows.getD (b+21) []).getD 8 0=12) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    ((a 20 9=6 ∧ c 20 9=0 ∧ a 19 9=12 ∧ c 19 10=1 ∧
      ((a 18 9=5 ∧ c 18 9=0) ∨ (a 18 9=14 ∧ c 18 9=1))) ∨
     (a 20 9=15 ∧ c 20 9=1 ∧ a 19 9=17 ∧ c 19 10=0 ∧
      a 18 9=9 ∧ c 18 9=1 ∧ c 18 10=1 ∧ lowCarry (b+18) (Q 18) 10=0)) ∧
    (((Q 17).take 9=[10,7,6,4,6,6,8,9,13] ∧
      ((a 16 8=4 ∧ a 16 9=9 ∧ c 16 10=0 ∧ lowCarry (b+16) (Q 16) 10=0) ∨ a 16 9=18) ∧
      ((a 18 9=5 ∧ a 17 9=12 ∧ c 17 10=0 ∧
        ((a 16 9=9 ∧ a 16 10=3) ∨ (a 16 9=18 ∧ (a 16 10=3 ∨ a 16 10=12)))) ∨
       (a 18 9=14 ∧ a 17 9=16 ∧ c 17 10=1 ∧
        ((a 16 9=9 ∧ a 16 10=7) ∨ (a 16 9=18 ∧ (a 16 10=7 ∨ a 16 10=16)))) ∨
       (a 18 9=9 ∧ a 17 9=14 ∧ c 17 10=0 ∧
        ((a 16 9=9 ∧ a 16 10=5) ∨ (a 16 9=18 ∧ (a 16 10=5 ∨ a 16 10=14)))))) ∨
     ((Q 17).take 9=[10,7,6,4,6,6,8,14,13] ∧ (a 16 9=4 ∨ a 16 9=13) ∧
      ((a 18 9=14 ∧ a 17 9=6 ∧ c 17 10=1 ∧ (a 16 10=2 ∨ a 16 10=11)) ∨
       (a 18 9=9 ∧ c 17 10=0 ∧
         ((a 17 9=4 ∧ (a 16 10=0 ∨ (a 16 9=13 ∧ a 16 10=9 ∧ c 16 11=1))) ∨
          (a 17 9=9 ∧ (a 16 10=5 ∨ a 16 10=14))))))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  rcases Terminal20ThreeThreeLowTwelveTenth.caps_phase20_three_three_low_next_ninth_twelve
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 with ⟨sources,cases⟩
  refine ⟨sources,?_⟩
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
  rcases cases with low | high
  · rcases low with ⟨p17,tdom,later⟩
    have p17ten : (Q 17).take 10=[10,7,6,4,6,6,8,9,13,a 17 9] := by
      rw [take_succ_getD (Q 17) 9 (idx 17 (by decide) 9 (by decide)),p17] <;> rfl
    have hB17 : a 17 9=12 ∨ a 17 9=16 ∨ a 17 9=14 := by
      rcases later with five | fourteen | nine
      · exact Or.inl five.2.1
      · exact Or.inr (Or.inl fourteen.2.1)
      · exact Or.inr (Or.inr nine.2.1)
    have source_cases : a 16 9=18 ∨
        (a 16 9=9 ∧ c 16 10=0 ∧ lowCarry (b+16) (Q 16) 10=0) :=
      tdom.elim (fun x => Or.inr ⟨x.2.1,x.2.2.1,x.2.2.2⟩) Or.inl
    have domains := Terminal16LowNineEleventhRefinement.caps_phase16_low_nine_eleventh_refinement
      width rows hc b hb hw11 (a 16 1) (a 16 2) (a 16 3) (a 16 4)
      (a 16 5) (a 16 6) (a 16 7) (a 16 8) (a 16 9) (a 17 9)
      hB17 p16ten p17ten source_cases
    have for12 (h : a 17 9=12) :
        (a 16 9=9 ∧ a 16 10=3) ∨ (a 16 9=18 ∧ (a 16 10=3 ∨ a 16 10=12)) := by
      rcases domains with twelve | sixteen | fourteen
      · exact twelve.2
      · exact False.elim ((by decide : (12 : Nat)≠16) (h.symm.trans sixteen.1))
      · exact False.elim ((by decide : (12 : Nat)≠14) (h.symm.trans fourteen.1))
    have for16 (h : a 17 9=16) :
        (a 16 9=9 ∧ a 16 10=7) ∨ (a 16 9=18 ∧ (a 16 10=7 ∨ a 16 10=16)) := by
      rcases domains with twelve | sixteen | fourteen
      · exact False.elim ((by decide : (16 : Nat)≠12) (h.symm.trans twelve.1))
      · exact sixteen.2
      · exact False.elim ((by decide : (16 : Nat)≠14) (h.symm.trans fourteen.1))
    have for14 (h : a 17 9=14) :
        (a 16 9=9 ∧ a 16 10=5) ∨ (a 16 9=18 ∧ (a 16 10=5 ∨ a 16 10=14)) := by
      rcases domains with twelve | sixteen | fourteen
      · exact False.elim ((by decide : (14 : Nat)≠12) (h.symm.trans twelve.1))
      · exact False.elim ((by decide : (14 : Nat)≠16) (h.symm.trans sixteen.1))
      · exact fourteen.2
    refine Or.inl ⟨p17,tdom,?_⟩
    rcases later with five | fourteen | nine
    · exact Or.inl ⟨five.1,five.2.1,five.2.2,for12 five.2.1⟩
    · exact Or.inr (Or.inl ⟨fourteen.1,fourteen.2.1,fourteen.2.2,for16 fourteen.2.1⟩)
    · exact Or.inr (Or.inr ⟨nine.1,nine.2.1,nine.2.2,for14 nine.2.1⟩)
  · rcases high with ⟨p17,hA16,later⟩
    refine Or.inr ⟨p17,hA16,?_⟩
    rcases later with fourteen | nine
    · exact Or.inl fourteen
    · have p17ten : (Q 17).take 10=[10,7,6,4,6,6,8,14,13,a 17 9] := by
        rw [take_succ_getD (Q 17) 9 (idx 17 (by decide) 9 (by decide)),p17] <;> rfl
      have domains := Terminal16LowFourNineEleventhDomain.caps_phase16_low_four_nine_eleventh_domain
        width rows hc b hb hw11 (a 16 1) (a 16 2) (a 16 3) (a 16 4)
        (a 16 5) (a 16 6) (a 16 7) (a 16 8) (a 16 9) (a 17 9)
        hA16 nine.2.1 p16ten p17ten
      exact Or.inr ⟨nine.1,nine.2.2,domains⟩

#print axioms caps_phase20_three_three_low_next_ninth_twelve_eleventh
end W20ScalarT240.Terminal20ThreeThreeLowTwelveEleventh
