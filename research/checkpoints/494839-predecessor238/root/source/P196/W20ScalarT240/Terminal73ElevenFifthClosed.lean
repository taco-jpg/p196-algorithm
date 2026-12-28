import P196.W20ScalarT240.Terminal73ElevenThreeClosed
import P196.W20ScalarT240.Terminal73ElevenFifthActual
import P196.W20ScalarT240.Terminal73ElevenOneCutFifthActual
import P196.W20ScalarT240.Terminal73ElevenNineIncoming

/-! The surviving actual third11 frontier retains its correlated fourth/fifth pair.
All incoming and outgoing suppliers use the SAME cap rows and allowed base. -/
namespace W20ScalarT240.Terminal73ElevenFifthClosed
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def SurvivingFifthProfile (y a : Nat) : Prop :=
  (y=4 ∧ 5≤a ∧ a≤9) ∨
  (y=8 ∧ 4≤a ∧ a≤8) ∨
  (y=9 ∧ 5≤a ∧ a≤8)

theorem caps_third11_nine_fifth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 6≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11)
    (four : (rows.getD (b+73) []).getD 3 0=9) :
    5≤(rows.getD (b+73) []).getD 4 0 := by
  have middle := Terminal73MiddleThird.caps_middle_adjacent
    width rows hc b hb (by omega) (by omega) (by omega)
  have predecessor : (rows.getD (b+72) []).getD 3 0=3 ∨
      (rows.getD (b+72) []).getD 3 0=12 := by
    have adjacent := middle.1
    omega
  have incoming := Terminal73WholeIncoming.caps_run
    width rows hc b hb (by omega)
  exact Terminal73ElevenNineIncoming.incoming_run_nine_fifth_lower
    b width _ _ _ _ incoming hw predecessor four

theorem caps_third11_fifth_reduced
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 6≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11) :
    let A := rows.getD (b+73) []
    let B := rows.getD (b+74) []
    let C := rows.getD (b+75) []
    let D := rows.getD (b+76) []
    let s := actualState b A B C D
    SurvivingFifthProfile (A.getD 3 0) (A.getD 4 0) ∧
    (s 5).loA=0 ∧ (s 4).hiA=0 := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := actualState b A B C D
  have four := Terminal73ElevenThreeClosed.caps_third11_fourth_reduced
    width rows hc b hb hw hz
  have fp := Terminal73ElevenBoundary.caps_third11_fourth_profile
    width rows hc b hb (by omega) hz
  change Terminal73ElevenBoundary.FourthProfile (A.getD 3 0)
    (s 4).hiA (B.getD 3 0) (s 3).hiB (s 4).hiB
    (C.getD 3 0) (s 4).hiC (D.getD 3 0) at fp
  have high : (s 4).hiA=0 := by
    unfold Terminal73ElevenBoundary.FourthProfile at fp
    rcases fp with p3 | p8 | p49
    · have y3 : (rows.getD (b+73) []).getD 3 0=3 := p3.1
      omega
    · exact p8.2.1
    · exact p49.2.1
  rcases four with y4 | y8 | y9
  · have r := Terminal73ElevenFifth.caps_third11_four_nine_fifth
      width rows hc b hb (by omega) hz (Or.inl y4)
    have ab := r.2.2.2.2.2.2.1 y4
    exact ⟨Or.inl ⟨y4,ab.1,ab.2⟩,r.2.2.2.1,high⟩
  · have r := Terminal73ElevenOneCutFifth.caps_third11_three_eight_fifth
      width rows hc b hb (by omega) hz (Or.inr y8)
    have ab := r.2.2.2.2 y8
    exact ⟨Or.inr (Or.inl ⟨y8,ab.1,ab.2.1⟩),ab.2.2,high⟩
  · have r := Terminal73ElevenFifth.caps_third11_four_nine_fifth
      width rows hc b hb (by omega) hz (Or.inr y9)
    have ab := r.2.2.2.2.2.2.2 y9
    have lo := caps_third11_nine_fifth_lower width rows hc b hb hw hz y9
    exact ⟨Or.inr (Or.inr ⟨y9,lo,ab.2⟩),r.2.2.2.1,high⟩

theorem caps_third11_fifth_small
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 6≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11) :
    4≤(rows.getD (b+73) []).getD 4 0 ∧
    (rows.getD (b+73) []).getD 4 0≤9 ∧
    (actualState b (rows.getD (b+73) []) (rows.getD (b+74) [])
      (rows.getD (b+75) []) (rows.getD (b+76) []) 5).loA=0 := by
  have r := caps_third11_fifth_reduced width rows hc b hb hw hz
  have p := r.1
  have low : 4≤(rows.getD (b+73) []).getD 4 0 ∧
      (rows.getD (b+73) []).getD 4 0≤9 := by
    unfold SurvivingFifthProfile at p
    rcases p with p4 | p8 | p9 <;> omega
  exact ⟨low.1,low.2,r.2.1⟩

#print axioms caps_third11_nine_fifth_lower
#print axioms caps_third11_fifth_reduced
#print axioms caps_third11_fifth_small
end W20ScalarT240.Terminal73ElevenFifthClosed
