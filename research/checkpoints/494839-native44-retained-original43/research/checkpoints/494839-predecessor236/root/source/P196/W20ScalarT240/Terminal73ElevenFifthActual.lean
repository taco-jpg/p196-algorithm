import P196.W20ScalarT240.Terminal73ElevenFifthEquations
import P196.W20ScalarT240.Terminal73ElevenBoundary
import P196.W20ScalarT240.Terminal77SevenFourth

/-! Actual fifth-column refinement of the remaining third11 branch.
The late restriction and outgoing columns use the SAME caps and base. -/
namespace W20ScalarT240.Terminal73ElevenFifth
open ColumnNormalization Terminal73WholeSuffix Terminal73SixteenClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take4_of_pair (q : List Nat) (a b x t : Nat)
    (hlen : 4 ≤ q.length) (hp : q.take 2=[a,b])
    (hx : q.getD 2 0=x) (ht : q.getD 3 0=t) :
    q.take 4=[a,b,x,t] := by
  cases q with
  | nil => simp at hlen
  | cons u q =>
      cases q with
      | nil => simp at hlen
      | cons v q =>
          cases q with
          | nil => simp at hlen
          | cons w q =>
              cases q with
              | nil => simp at hlen
              | cons z q =>
                  have hu : u=a := congrArg (fun p : List Nat => p.getD 0 0) hp
                  have hv : v=b := congrArg (fun p : List Nat => p.getD 1 0) hp
                  have hw : w=x := hx
                  have hz : z=t := ht
                  change [u,v,w,z]=[a,b,x,t]
                  rw [hu,hv,hw,hz]

theorem caps_third11_four_nine_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11)
    (four : (rows.getD (b+73) []).getD 3 0=4 ∨
      (rows.getD (b+73) []).getD 3 0=9) :
    let A := rows.getD (b+73) []
    let B := rows.getD (b+74) []
    let C := rows.getD (b+75) []
    let D := rows.getD (b+76) []
    let s := actualState b A B C D
    10≤B.getD 4 0 ∧ C.getD 4 0≤8 ∧
    FifthProfile (B.getD 4 0) (C.getD 4 0) (s 5).hiC (D.getD 4 0) ∧
    (s 5).loA=0 ∧ (s 5).loB=1 ∧ (s 5).loC=0 ∧
    (A.getD 3 0=4 → 5≤A.getD 4 0 ∧ A.getD 4 0≤9) ∧
    (A.getD 3 0=9 → 4≤A.getD 4 0 ∧ A.getD 4 0≤8) := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := actualState b A B C D
  have run : Run b width A B C D s := caps_run width rows hc b hb (by omega)
  have third := caps_third11_profile_refined width rows hc b hb (by omega) hz
  have ha3 : (s 3).hiA=0 := third.1
  have d2 : D.getD 2 0=0 := third.2.2
  have f := Terminal73ElevenBoundary.caps_third11_fourth_profile
    width rows hc b hb hw hz
  change Terminal73ElevenBoundary.FourthProfile (A.getD 3 0)
    (s 4).hiA (B.getD 3 0) (s 3).hiB (s 4).hiB
    (C.getD 3 0) (s 4).hiC (D.getD 3 0) at f
  have selected : (s 4).hiA=0 ∧ B.getD 3 0=9 ∧ (s 4).hiB=1 ∧
      C.getD 3 0=13 ∧ (s 4).hiC=0 ∧ D.getD 3 0=7 := by
    unfold Terminal73ElevenBoundary.FourthProfile at f
    rcases f with p3 | p8 | p49
    · have y3 : A.getD 3 0=3 := p3.1
      have yf : A.getD 3 0=4 ∨ A.getD 3 0=9 := four
      omega
    · have y8 : A.getD 3 0=8 := p8.1
      have yf : A.getD 3 0=4 ∨ A.getD 3 0=9 := four
      omega
    · rcases p49 with ⟨_yf,ha,b9,_v,hb',c13,w0,t7⟩
      exact ⟨ha,b9,hb',c13,w0,t7⟩
  rcases selected with ⟨ha4,b3,hb4,c3,hc4,d3⟩
  have prefixes : Prefixes A B C D := run.2.2.2.2.2.1
  rcases prefixes with ⟨_pa,_lo,_hi,_pb,_pc,pd⟩
  have dlen : D.length=width := run.2.2.2.2.1
  have entry : D.take 4=[1,2,0,7] :=
    take4_of_pair D 1 2 0 7 (by omega) pd d2 d3
  have late := Terminal77SevenFourth.caps_phase76_zero_seven_fifth_cover
    width rows hc b hb hw entry
  exact run_eleven_seven_fifth b width A B C D s run hw hz ha3
    four ha4 b3 hb4 c3 hc4 late

#print axioms caps_third11_four_nine_fifth
end W20ScalarT240.Terminal73ElevenFifth
