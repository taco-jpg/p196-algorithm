import P196.W20ScalarT240.Terminal73ElevenIncomingFifth

/-! Incoming sixth upper bound for fourth8 and fifth coefficient5 through8. -/
namespace W20ScalarT240.Terminal73ElevenEightSmallIncoming
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem eight_small_delayed_arithmetic (a d l k f j : Nat)
    (hd : d=5 ∨ d=14) (alo : 5≤a) (ahi : a≤8)
    (lb : l≤1) (kb : k≤1) (fb : f≤18) (jb : j≤1)
    (hk : k=(f+j)/10)
    (ec : a=(f+(d+l)/10)%10+(d+k)%10) :
    (f+j)%10+4≤a := by
  rcases hd with d5 | d14
  · have low : (d+l)/10=0 := by omega
    have rem : (d+k)%10=5+k := by omega
    have qf : f/10=0 ∨ f/10=1 := by omega
    rw [low,rem,Nat.add_zero] at ec
    rcases qf with q0 | q1 <;> omega
  · have low : (d+l)/10=1 := by omega
    have rem : (d+k)%10=4+k := by omega
    have qf : (f+1)/10=0 ∨ (f+1)/10=1 := by omega
    rw [low,rem] at ec
    rcases qf with q0 | q1 <;> omega

private theorem shift_bound (x y : Nat) (h : x+4≤9+y) : x≤y+5 := by omega

theorem incoming_run_eight_small_sixth_upper
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 7≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (alo : 5≤C.getD 4 0) (ahi : C.getD 4 0≤8) :
    C.getD 5 0≤C.getD 4 0+5 := by
  rcases hr with ⟨_hw,_lenA,_lenB,_lenC,_prefixes,_initial,
    _terminal,_bounded,_first,columns⟩
  have col3 : Column (s 3) (s 4) (A.getD 3 0) (B.getD 3 0) (C.getD 2 0) :=
    columns 3 (by decide) (by omega)
  have col4 : Column (s 4) (s 5) (A.getD 4 0) (B.getD 4 0) (C.getD 3 0) :=
    columns 4 (by decide) (by omega)
  have col5 : Column (s 5) (s 6) (A.getD 5 0) (B.getD 5 0) (C.getD 4 0) :=
    columns 5 (by decide) (by omega)
  have col6 : Column (s 6) (s 7) (A.getD 6 0) (B.getD 6 0) (C.getD 5 0) :=
    columns 6 (by decide) (by omega)
  rcases col3 with ⟨bd3,bd4,_a3,_b3,_c2,_la3,_ha3,_ab3,
    lb3,_hb3,_bc3,_lc3,_hc3,prev4⟩
  rcases col4 with ⟨_bd4,bd5,_a4,b4b,_c3,_la4,_ha4,_ab4,
    lb4,hb4,bc4,_lc4,_hc4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,b5b,_c4,_la5,_ha5,_ab5,
    _lb5,hb5,bc5,_lc5,_hc5,prev6⟩
  rcases col6 with ⟨_bd6,_bd7,_a6,_b6,_c5,_la6,_ha6,_ab6,
    _lb6,_hb6,bc6,_lc6,_hc6,_prev7⟩
  have equation4 : 8=(B.getD 4 0+(B.getD 3 0+(s 3).loB)/10)%10+
      (B.getD 3 0+(s 4).hiB)%10 := by
    rw [lb3,prev4] at bc4
    simpa only [four] using bc4
  have predecessor5 := Terminal73ElevenIncomingFifth.eight_predecessor_arithmetic
    (B.getD 3 0) (s 3).loB (s 4).hiB (s 5).hiB (B.getD 4 0)
    predecessor bd3.2.2.1 bd4.2.2.2.1 bd5.2.2.2.1 b4b hb4 equation4
  have equation5 : C.getD 4 0=(B.getD 5 0+(B.getD 4 0+(s 4).loB)/10)%10+
      (B.getD 4 0+(s 5).hiB)%10 := by
    rw [lb4,prev5] at bc5
    exact bc5
  have value := eight_small_delayed_arithmetic (C.getD 4 0)
    (B.getD 4 0) (s 4).loB (s 5).hiB (B.getD 5 0) (s 6).hiB
    predecessor5 alo ahi bd4.2.2.1 bd5.2.2.2.1 b5b bd6.2.2.2.1 hb5 equation5
  have previous : (s 6).prevB+4≤C.getD 4 0 := by
    rw [prev6]
    exact value
  have digit : (B.getD 6 0+(s 6).loB)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have total : C.getD 5 0+4≤9+C.getD 4 0 := by
    calc
      C.getD 5 0+4=((B.getD 6 0+(s 6).loB)%10+(s 6).prevB)+4 :=
        congrArg (fun x : Nat => x+4) bc6
      _ = (B.getD 6 0+(s 6).loB)%10+((s 6).prevB+4) := Nat.add_assoc _ _ _
      _ ≤ 9+C.getD 4 0 := Nat.add_le_add digit previous
  exact shift_bound (C.getD 5 0) (C.getD 4 0) total

#print axioms eight_small_delayed_arithmetic
#print axioms incoming_run_eight_small_sixth_upper
end W20ScalarT240.Terminal73ElevenEightSmallIncoming
