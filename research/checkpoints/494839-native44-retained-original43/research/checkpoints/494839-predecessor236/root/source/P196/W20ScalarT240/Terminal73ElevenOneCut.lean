import P196.W20ScalarT240.Terminal73ElevenZeroCutEquations
import P196.W20ScalarT240.Terminal73ElevenBoundary
import P196.W20ScalarT240.Terminal73FifteenOneCut

/-! The two small fourth profiles of third11 have reverse cut1.
All outgoing and late-return restrictions use the SAME actual cap rows. -/
namespace W20ScalarT240.Terminal73ElevenOneCut
open ColumnNormalization Terminal73WholeSuffix Terminal73SixteenClosed
open Terminal73ElevenBoundary Terminal73ElevenZeroCut Terminal73FifteenOneCut
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take4_of_pair (q : List Nat) (a b x t : Nat)
    (hlen : 4≤q.length) (hp : q.take 2=[a,b])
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

theorem caps_third11_three_eight_one_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11)
    (four : (rows.getD (b+73) []).getD 3 0=3 ∨
      (rows.getD (b+73) []).getD 3 0=8) :
    highCarryAt (rows.getD (b+75) []) (scalarCarry (b+75)) 4=1 ∧
    (rows.getD (b+76) []).take 4=[1,2,0,4] := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := actualState b A B C D
  have run : Run b width A B C D s := caps_run width rows hc b hb (by omega)
  have third := caps_third11_profile_refined width rows hc b hb (by omega) hz
  have d2 : D.getD 2 0=0 := third.2.2
  have f := caps_third11_fourth_profile width rows hc b hb hw hz
  change FourthProfile (A.getD 3 0) (s 4).hiA
    (B.getD 3 0) (s 3).hiB (s 4).hiB
    (C.getD 3 0) (s 4).hiC (D.getD 3 0) at f
  have selected : (B.getD 3 0=8 ∨ B.getD 3 0=17) ∧
      C.getD 3 0=11 ∧ D.getD 3 0=3+(s 4).hiC := by
    unfold FourthProfile at f
    rcases f with p3 | p8 | p49
    · exact ⟨Or.inl p3.2.2.1,p3.2.2.2.2.1,p3.2.2.2.2.2⟩
    · exact ⟨Or.inr p8.2.2.1,p8.2.2.2.2.1,p8.2.2.2.2.2⟩
    · have yf : A.getD 3 0=3 ∨ A.getD 3 0=8 := four
      rcases p49 with ⟨y49,_⟩
      omega
  have prefixes : Prefixes A B C D := run.2.2.2.2.2.1
  rcases prefixes with ⟨_pa,_lo,_hi,_pb,_pc,pd⟩
  have dlen : D.length=width := run.2.2.2.2.1
  have bounded : Bounded (s 4) := run.2.2.2.2.2.2.2.2.2.1 4 (by omega)
  have wb : (s 4).hiC≤1 := bounded.2.2.2.2.2.1
  have w1 : (s 4).hiC=1 := by
    by_cases w0 : (s 4).hiC=0
    · have d3 : D.getD 3 0=3 := by omega
      have entry : D.take 4=[1,2,0,3] :=
        take4_of_pair D 1 2 0 3 (by omega) pd d2 d3
      have late := caps_phase76_1203_fifth_cover width rows hc b hb hw entry
      have restricted : D.getD 4 0≤6 ∨ (10≤D.getD 4 0 ∧ D.getD 4 0≤15) := late
      rcases selected.1 with b8 | b17
      · have large := run_one_zero_fifth_cover b width A B C D s run hw
          b8 selected.2.1 w0
        omega
      · have large := run_seventeen_eleven_zero_fifth b width A B C D s run hw
          b17 selected.2.1 w0
        omega
    · omega
  have d3 : D.getD 3 0=4 := by omega
  exact ⟨w1,take4_of_pair D 1 2 0 4 (by omega) pd d2 d3⟩

theorem caps_third11_fourth_four_or_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11) :
    (rows.getD (b+76) []).take 4=[1,2,0,4] ∨
    (rows.getD (b+76) []).take 4=[1,2,0,7] := by
  have f := caps_third11_fourth_profile width rows hc b hb hw hz
  unfold FourthProfile at f
  rcases f with p3 | p8 | p49
  · exact Or.inl (caps_third11_three_eight_one_cut width rows hc b hb hw hz
      (Or.inl p3.1)).2
  · exact Or.inl (caps_third11_three_eight_one_cut width rows hc b hb hw hz
      (Or.inr p8.1)).2
  · let A := rows.getD (b+73) []
    let B := rows.getD (b+74) []
    let C := rows.getD (b+75) []
    let D := rows.getD (b+76) []
    let s := actualState b A B C D
    have run : Run b width A B C D s := caps_run width rows hc b hb (by omega)
    have third := caps_third11_profile_refined width rows hc b hb (by omega) hz
    have d2 : D.getD 2 0=0 := third.2.2
    have prefixes : Prefixes A B C D := run.2.2.2.2.2.1
    rcases prefixes with ⟨_pa,_lo,_hi,_pb,_pc,pd⟩
    have dlen : D.length=width := run.2.2.2.2.1
    have d3 : D.getD 3 0=7 := p49.2.2.2.2.2.2.2
    exact Or.inr (take4_of_pair D 1 2 0 7 (by omega) pd d2 d3)

#print axioms caps_third11_three_eight_one_cut
#print axioms caps_third11_fourth_four_or_seven
end W20ScalarT240.Terminal73ElevenOneCut
