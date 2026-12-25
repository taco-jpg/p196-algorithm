import P196.W20ScalarT240.Terminal20ThreeThreeLowTenthProfile
import P196.W20ScalarT240.Terminal20LowTwelveSources
import P196.W20ScalarT240.Terminal17LowTwelveBackward
import P196.W20ScalarT240.Terminal16LowSixEleventhDomain

namespace W20ScalarT240.Terminal20ThreeThreeLowTwelveTenth
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase20_three_three_low_next_ninth_twelve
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
      ((a 18 9=5 ∧ a 17 9=12 ∧ c 17 10=0) ∨
       (a 18 9=14 ∧ a 17 9=16 ∧ c 17 10=1) ∨
       (a 18 9=9 ∧ a 17 9=14 ∧ c 17 10=0))) ∨
     ((Q 17).take 9=[10,7,6,4,6,6,8,14,13] ∧ (a 16 9=4 ∨ a 16 9=13) ∧
      ((a 18 9=14 ∧ a 17 9=6 ∧ c 17 10=1 ∧ (a 16 10=2 ∨ a 16 10=11)) ∨
       (a 18 9=9 ∧ (a 17 9=4 ∨ a 17 9=9) ∧ c 17 10=0)))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤11) hw11
  change a 20 8=15 at hN
  change a 21 8=12 at h21
  rcases Terminal20ThreeThreeLowTenthProfile.caps_phase20_three_three_low_ninth_fifteen_tenth
    width rows hc b hb hw10 h20 hA hB hC hD h18 hN with
    ⟨p18nine,p19nine,h199,hV,sides⟩
  have hlen (s : Nat) (hs : s≤21) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
  have idx (s : Nat) (hs : s≤21) (k : Nat) (hk : k<11) : k<(Q s).length := by
    rw [hlen s hs]
    exact Nat.lt_of_lt_of_le hk hw11
  have p20eight := (Terminal20ThreeThreeFourteenTail.caps_phase20_three_three_five_fourteen_tail
    width rows hc b hb h20 hA hB hC hD).2.1
  have p20nine : (Q 20).take 9=[12,15,9,3,3,14,2,16,15] := by
    rw [take_succ_getD (Q 20) 8 (idx 20 (by decide) 8 (by decide)),p20eight]
    change [12,15,9,3,3,14,2,16]++[a 20 8]=[12,15,9,3,3,14,2,16,15]
    rw [hN]
    rfl
  have sources := Terminal20LowTwelveSources.caps_low_ninth_twelve_sources
    width rows hc b hb hw10 p18nine p19nine h199 p20nine h21
  have hE : a 18 9=5 ∨ a 18 9=14 ∨ a 18 9=9 := by
    rcases sources with ⟨_,_,_,_,earlier⟩ | ⟨_,_,_,_,e9,_,_,_⟩
    · exact earlier.elim (fun h => Or.inl h.1) (fun h => Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr e9)
  have p18ten : (Q 18).take 10=[1,15,12,8,12,12,17,9,7,a 18 9] := by
    rw [take_succ_getD (Q 18) 9 (idx 18 (by decide) 9 (by decide)),p18nine] <;> rfl
  refine ⟨sources,?_⟩
  rcases sides with nine | fourteen
  · rcases nine with ⟨p17,h179,hW,tdom⟩
    have back := Terminal17LowTwelveBackward.caps_phase17_low_twelve_backward
      width rows hc b hb hw10 9 (a 18 9) hE p17 p18ten (Or.inl ⟨rfl,h179⟩)
    rcases back with low | high
    · exact Or.inl ⟨p17,tdom,low.2⟩
    · exact False.elim ((by decide : ¬(9 : Nat)=14) high.1)
  · rcases fourteen with ⟨p17,h179,hW,tdom⟩
    have back := Terminal17LowTwelveBackward.caps_phase17_low_twelve_backward
      width rows hc b hb hw10 14 (a 18 9) hE p17 p18ten (Or.inr ⟨rfl,h179⟩)
    rcases back with low | high
    · exact False.elim ((by decide : ¬(14 : Nat)=9) low.1)
    · have hA16 : a 16 9=4 ∨ a 16 9=13 :=
        tdom.elim (fun x => Or.inl x.2) (fun x => x.2)
      have p20three : (Q 20).take 3=[12,15,9] := by
        simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) h20
      have p19three : (Q 19).take 3=[6,7,9] := by
        simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) p19nine
      have p16five := (Terminal16To18LowProfiles.caps_phase16_to18_low_profiles
        width rows hc b hb 8 (Or.inl rfl) p20three p19three h18).1
      change (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] at p16five
      have p16ten : (Q 16).take 10=
          [17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6,a 16 7,a 16 8,a 16 9] := by
        rw [take_succ_getD (Q 16) 9 (idx 16 (by decide) 9 (by decide)),
          take_succ_getD (Q 16) 8 (idx 16 (by decide) 8 (by decide)),
          take_succ_getD (Q 16) 7 (idx 16 (by decide) 7 (by decide)),
          take_succ_getD (Q 16) 6 (idx 16 (by decide) 6 (by decide)),
          take_succ_getD (Q 16) 5 (idx 16 (by decide) 5 (by decide)),p16five] <;> rfl
      have p17ten : (Q 17).take 10=[10,7,6,4,6,6,8,14,13,a 17 9] := by
        rw [take_succ_getD (Q 17) 9 (idx 17 (by decide) 9 (by decide)),p17] <;> rfl
      have six_domain (hB17 : a 17 9=2 ∨ a 17 9=6) :
          a 17 9=6 ∧ (a 16 10=2 ∨ a 16 10=11) :=
        Terminal16LowSixEleventhDomain.caps_phase16_low_six_eleventh_domain
          width rows hc b hb hw11 (a 16 1) (a 16 2) (a 16 3) (a 16 4)
          (a 16 5) (a 16 6) (a 16 7) (a 16 8) (a 16 9) (a 17 9)
          hA16 hB17 p16ten p17ten
      refine Or.inr ⟨p17,hA16,?_⟩
      rcases high.2 with five | fourteen | nine
      · have bsix := (six_domain (Or.inl five.2.1)).1
        exact False.elim ((by decide : (2 : Nat)≠6) (five.2.1.symm.trans bsix))
      · exact Or.inl ⟨fourteen.1,fourteen.2.1,fourteen.2.2,(six_domain (Or.inr fourteen.2.1)).2⟩
      · exact Or.inr nine

#print axioms caps_phase20_three_three_low_next_ninth_twelve
end W20ScalarT240.Terminal20ThreeThreeLowTwelveTenth
