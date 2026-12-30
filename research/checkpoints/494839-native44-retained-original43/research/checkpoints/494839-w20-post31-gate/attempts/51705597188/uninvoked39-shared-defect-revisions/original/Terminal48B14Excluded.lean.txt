import P196.W20ScalarT240.Terminal48B14ThreeProfile
import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.Terminal43FourteenFifteenCut
import P196.W20ScalarT240.Terminal43BTenCut

/-! Minimal B14 exclusion. SOURCE ONLY: compilation, official replay and axiom audit pending. No full cap contradiction or P196 decision is claimed. -/
namespace W20ScalarT240.Terminal48B14Excluded
open ExceptionalPrefix JointChargeSupport
open Terminal48B14FiveProfile Terminal48B14ThreeProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn


/-- Original capsB excludes the complete actual48 B14 prefix. -/
theorem caps_phase48_b_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+48) []).take 5≠[7,12,5,1,14] := by
  intro h48
  let Q := rows.getD (b+43) []
  let a := Q.getD 2 0
  let x := Q.getD 3 0
  let t := (rows.getD (b+45) []).getD 3 0
  let y := Q.getD 4 0
  let c := highCarry (b+43) Q 5
  have hw6 : 6≤width :=
    (Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48).1
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+43) (by omega)).source_length
  have header : Q.take 2=[11,12] := by
    have profile := caps_phase48_b_fourteen_five_profile width rows hc b hb h48
    rcases profile with h | h | h | h | h
    all_goals
      have hh := congrArg (fun P : List Nat => P.take 2) h.1
      simpa only [List.take_take] using hh
  have hprefix (A X : Nat) (ha : a=A) (hx : x=X) :
      Q.take 4=[11,12,A,X] := by
    rw [take_succ_getD Q 3 (by omega),take_succ_getD Q 2 (by omega),header]
    change [11,12,a,x]=[11,12,A,X]
    rw [ha,hx]
  have cases43 := caps_phase48_b_fourteen_three_fifth_choices width rows hc b hb h48
  change ThreeFifthChoices a x t y c at cases43
  unfold ThreeFifthChoices at cases43
  rcases cases43 with ⟨ha,hx,hB⟩ | ⟨ha,hx,_,_,_⟩
  · have excluded := Terminal43BTenCut.caps_phase43_fourteen_ten_fifth_excluded
      width rows hc hw6 b hb (hprefix 14 10 ha hx)
    change y≠9 ∧ y≠11 at excluded
    rcases hB with ⟨_,hy,_⟩ | ⟨_,hy,_⟩
    · exact excluded.1 hy
    · exact excluded.2 hy
  · exact Terminal43FourteenFifteenCut.caps_phase43_fourteen_fifteen_excluded
      width rows hc b hb (hprefix 14 15 ha hx)

#print axioms caps_phase48_b_fourteen_excluded
end W20ScalarT240.Terminal48B14Excluded
