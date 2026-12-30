import P196.W20ScalarT240.Terminal73ElevenEightTenIncoming
import P196.W20ScalarT240.Terminal73ElevenEightHighSeventh
import P196.W20ScalarT240.Terminal73ElevenEightHighActual
import P196.W20ScalarT240.Terminal76FifthThirteenNineActual

/-! Same actual incoming, outgoing, and late-return rows select the seventh tuple. -/
namespace W20ScalarT240.Terminal73ElevenEightHighSeventh
open ColumnNormalization Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n++[q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x q ih =>
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n<q.length := by
            simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn
          change x :: q.take (n+1)=x :: (q.take n++[q.getD n 0])
          exact congrArg (List.cons x) (ih n hn')

theorem caps_third11_eight_high_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (eight : (rows.getD (base+73) []).getD 4 0=8)
    (high : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5=1) :
    (rows.getD (base+73) []).getD 6 0=13 ∧
    highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 7=0 ∧
    (rows.getD (base+74) []).getD 6 0=7 ∧
    highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 6=0 ∧
    (rows.getD (base+75) []).getD 6 0=8 ∧
    highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 7=1 ∧
    (rows.getD (base+76) []).getD 6 0=18 ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6=1 := by
  let U := rows.getD (base+71) []
  let V := rows.getD (base+72) []
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let si := Terminal73WholeIncoming.actualState base U V A
  let s := actualState base A B C D
  have incoming : Terminal73WholeIncoming.Run base width U V A si :=
    Terminal73WholeIncoming.caps_run width rows hc base hb (by omega)
  have outgoing : Run base width A B C D s := caps_run width rows hc base hb (by omega)
  have old := Terminal73ElevenEightHighSixth.caps_third11_eight_high_sixth_profile
    width rows hc base hb (by omega) hz four eight high
  rcases old with ⟨a10,ha1,b1,_hb5,c9,hc0,d9,_hd6,_h77⟩
  have middle := Terminal73MiddleThird.incoming_run_middle_adjacent
    base width U V A si incoming (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have h := middle.1
    have z : A.getD 2 0=11 := hz
    omega
  have tight : A.getD 6 0+(s 7).hiA≤17 :=
    Terminal73ElevenEightTenIncoming.incoming_run_eight_ten_seventh_tight
      base width U V A si incoming hw predecessor four eight a10
  have sharp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have fifth := Terminal73ElevenEightHighSixth.fifth_eight_high_selection
    _ _ _ _ _ _ _ sharp eight high
  have d5 : D.getD 4 0=13 := fifth.2.2.2
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := outgoing.2.2.2.2.1
  have entry5 : D.take 5=[1,2,0,4,13] := by
    have h := take_succ_getD D 4 (by omega)
    rw [entry4,d5] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,13,9] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5,d9] at h
    exact h
  have late := Terminal76FifthThirteenNine.caps_phase76_1204139_next
    width rows hc base hb (by omega) entry6
  have selected : A.getD 5 0=10 ∧ (s 6).hiA=1 ∧ B.getD 5 0=1 ∧
      C.getD 5 0=9 ∧ (s 6).hiC=0 := ⟨a10,ha1,b1,c9,hc0⟩
  have profile := run_eight_high_seventh_profile base width A B C D s outgoing
    (by omega) eight high sharp selected tight late.1
  rcases profile with ⟨pa,ph,pb,pv,pc,pw⟩
  exact ⟨pa,ph,pb,pv,pc,pw,late.1,late.2⟩

#print axioms caps_third11_eight_high_seventh_profile
end W20ScalarT240.Terminal73ElevenEightHighSeventh
