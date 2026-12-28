import P196.W20ScalarT240.Terminal73ElevenFiveSixth
import P196.W20ScalarT240.Terminal73ElevenEightSmallIncoming
import P196.W20ScalarT240.Terminal73ElevenEightFifthActual
import P196.W20ScalarT240.Terminal76FifthOneSixth
import P196.W20ScalarT240.Terminal73MiddleThird

/-! Actual two-case sixth profile after phase73 third11/fourth8/fifth5.
The incoming and outgoing Runs share the same full phase73 word. -/
namespace W20ScalarT240.Terminal73ElevenFiveSixth
open ColumnNormalization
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

theorem caps_third11_eight_five_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (five : (rows.getD (base+73) []).getD 4 0=5) :
    let A := rows.getD (base+73) []
    let B := rows.getD (base+74) []
    let C := rows.getD (base+75) []
    let D := rows.getD (base+76) []
    let s := Terminal73WholeSuffix.actualState base A B C D
    FiveSixthProfile (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
      (s 6).hiB (C.getD 5 0) (s 6).hiC (D.getD 5 0) := by
  let U := rows.getD (base+71) []
  let V := rows.getD (base+72) []
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let si := Terminal73WholeIncoming.actualState base U V A
  let so := Terminal73WholeSuffix.actualState base A B C D
  have hin : Terminal73WholeIncoming.Run base width U V A si :=
    Terminal73WholeIncoming.caps_run width rows hc base hb (by omega)
  have hout : Terminal73WholeSuffix.Run base width A B C D so :=
    Terminal73WholeSuffix.caps_run width rows hc base hb (by omega)
  have middle := Terminal73MiddleThird.incoming_run_middle_adjacent
    base width U V A si hin (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have h := middle.1
    have z : A.getD 2 0=11 := hz
    omega
  have upper : A.getD 5 0≤10 := by
    have u := Terminal73ElevenEightSmallIncoming.incoming_run_eight_small_sixth_upper
      base width U V A si hin hw predecessor four (by omega) (by omega)
    omega
  have fp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have selected := fifth_five_selection _ _ _ _ _ _ _ fp five
  have d4 : D.getD 4 0=1 := selected.2.2.2.2
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := hout.2.2.2.2.1
  have entry5 : D.take 5=[1,2,0,4,1] := by
    have h := take_succ_getD D 4 (by omega)
    rw [entry4,d4] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,1,D.getD 5 0] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5] at h
    exact h
  have excluded : ¬(D.getD 5 0=4 ∨ D.getD 5 0=5 ∨ D.getD 5 0=6) := by
    intro sixth
    exact Terminal76FifthOneSixth.caps_phase76_12041_sixth_excluded
      width rows hc base hb (by omega) (D.getD 5 0) sixth entry6
  have late : D.getD 5 0≠4 ∧ D.getD 5 0≠5 ∧ D.getD 5 0≠6 := by omega
  exact run_five_sixth_profile base width A B C D so hout
    (by omega) five fp upper late

#print axioms caps_third11_eight_five_sixth_profile
end W20ScalarT240.Terminal73ElevenFiveSixth
