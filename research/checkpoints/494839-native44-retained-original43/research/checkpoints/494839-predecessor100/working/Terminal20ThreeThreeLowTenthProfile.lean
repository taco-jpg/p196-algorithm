import P196.W20ScalarT240.Terminal20ThreeThreeLowNinthProfile
import P196.W20ScalarT240.Terminal16LowTenthProfile

namespace W20ScalarT240.Terminal20ThreeThreeLowTenthProfile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase20_three_three_low_ninth_fifteen_tenth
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
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    (Q 18).take 9=[1,15,12,8,12,12,17,9,7] ∧
    (Q 19).take 9=[6,7,9,11,11,6,11,7,17] ∧ c 19 9=1 ∧
    (a 16 7=5 ∨ a 16 7=14) ∧
    (((Q 17).take 9=[10,7,6,4,6,6,8,9,13] ∧ c 17 9=1 ∧
       (a 16 8=4 ∨ a 16 8=13) ∧
       ((a 16 8=4 ∧ a 16 9=9 ∧ c 16 10=0 ∧ lowCarry (b+16) (Q 16) 10=0) ∨ a 16 9=18)) ∨
     ((Q 17).take 9=[10,7,6,4,6,6,8,14,13] ∧ c 17 9=0 ∧
       ((a 16 8=9 ∧ c 16 9=0 ∧ a 16 7=5) ∨ a 16 8=18) ∧
       ((a 16 8=9 ∧ a 16 9=4) ∨ (a 16 8=18 ∧ (a 16 9=4 ∨ a 16 9=13))))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤10) hw10
  rcases Terminal20ThreeThreeLowNinthProfile.caps_phase20_three_three_low_ninth_fifteen_profile
    width rows hc b hb hw9 h20 hA hB hC hD h18 hN with ⟨p18nine,p19nine,h199,hV,cases⟩
  have p20three : (Q 20).take 3=[12,15,9] := by
    simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) h20
  have p19three : (Q 19).take 3=[6,7,9] := by
    simpa only [List.take_take] using congrArg (fun K : List Nat => K.take 3) p19nine
  have earlier := Terminal16To18LowProfiles.caps_phase16_to18_low_profiles
    width rows hc b hb 8 (Or.inl rfl) p20three p19three h18
  have p16five := earlier.1
  change (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] at p16five
  have hlen : (Q 16).length=width :=
    (caps_head_data width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have idx (k : Nat) (hk : k<9) : k<(Q 16).length := by
    rw [hlen]
    exact Nat.lt_of_lt_of_le hk hw9
  have p16nine : (Q 16).take 9=
      [17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6,a 16 7,a 16 8] := by
    rw [take_succ_getD (Q 16) 8 (idx 8 (by decide)),
      take_succ_getD (Q 16) 7 (idx 7 (by decide)),
      take_succ_getD (Q 16) 6 (idx 6 (by decide)),
      take_succ_getD (Q 16) 5 (idx 5 (by decide)),p16five] <;> rfl
  refine ⟨p18nine,p19nine,h199,hV,?_⟩
  rcases cases with nine | fourteen
  · rcases nine with ⟨p17,h179,hW⟩
    have tenth := Terminal16LowTenthProfile.caps_phase16_low_tenth_profile
      width rows hc b hb hw10 (a 16 1) (a 16 2) (a 16 3) (a 16 4)
      (a 16 5) (a 16 6) (a 16 7) (a 16 8) 9 hV p16nine p17 (Or.inl ⟨rfl,hW⟩)
    rcases tenth with low | high
    · exact Or.inl ⟨p17,h179,hW,low.2⟩
    · exact False.elim ((by decide : ¬(9 : Nat)=14) high.1)
  · rcases fourteen with ⟨p17,h179,hW⟩
    have tenth := Terminal16LowTenthProfile.caps_phase16_low_tenth_profile
      width rows hc b hb hw10 (a 16 1) (a 16 2) (a 16 3) (a 16 4)
      (a 16 5) (a 16 6) (a 16 7) (a 16 8) 14 hV p16nine p17 (Or.inr ⟨rfl,hW⟩)
    rcases tenth with low | high
    · exact False.elim ((by decide : ¬(14 : Nat)=9) low.1)
    · exact Or.inr ⟨p17,h179,hW,high.2⟩

#print axioms caps_phase20_three_three_low_ninth_fifteen_tenth
end W20ScalarT240.Terminal20ThreeThreeLowTenthProfile
