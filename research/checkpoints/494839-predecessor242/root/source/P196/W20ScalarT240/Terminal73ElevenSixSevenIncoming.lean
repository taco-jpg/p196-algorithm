import P196.W20ScalarT240.Terminal73ElevenSixIncoming

/-! Same incoming fifth6/sixth7 gives the seventh upper bound used by the zero-return branch. -/
namespace W20ScalarT240.Terminal73ElevenSixSevenIncoming
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem six_seven_arithmetic (f l j g k : Nat)
    (hf : f=1 ∨ f=10) (lb : l≤1) (jb : j≤1) (gb : g≤18) (kb : k≤1)
    (hj : j=(g+k)/10)
    (ec : 7=(g+(f+l)/10)%10+(f+j)%10) :
    (g=6 ∨ g=15) ∧ (g+k)%10≤7 := by
  have jc : j=0 ∨ j=1 := by omega
  rcases hf with f1 | f10 <;> rcases jc with j0 | j1 <;> omega

theorem incoming_run_six_seven_seventh_upper
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 8≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (six : C.getD 4 0=6) (seven : C.getD 5 0=7) :
    C.getD 6 0≤16 := by
  have pred := Terminal73ElevenSixIncoming.incoming_run_six_predecessor
    base width A B C s hr (by omega) predecessor four six
  rcases hr with ⟨_hw,_lenA,_lenB,_lenC,_prefixes,_initial,
    _terminal,_bounded,_first,columns⟩
  have col5 : Column (s 5) (s 6) (A.getD 5 0) (B.getD 5 0) (C.getD 4 0) :=
    columns 5 (by decide) (by omega)
  have col6 : Column (s 6) (s 7) (A.getD 6 0) (B.getD 6 0) (C.getD 5 0) :=
    columns 6 (by decide) (by omega)
  have col7 : Column (s 7) (s 8) (A.getD 7 0) (B.getD 7 0) (C.getD 6 0) :=
    columns 7 (by decide) (by omega)
  rcases col5 with ⟨bd5,bd6,_a5,_b5,_c4,_la5,_ha5,_ab5,
    lb5,_hb5,_bc5,_lc5,_hc5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,b6b,_c5,_la6,_ha6,_ab6,
    _lb6,hb6,bc6,_lc6,_hc6,prev7⟩
  rcases col7 with ⟨_bd7,_bd8,_a7,_b7,_c6,_la7,_ha7,_ab7,
    _lb7,_hb7,bc7,_lc7,_hc7,_prev8⟩
  have equation6 : 7=(B.getD 6 0+(B.getD 5 0+(s 5).loB)/10)%10+
      (B.getD 5 0+(s 6).hiB)%10 := by
    rw [lb5,prev6] at bc6
    simpa only [seven] using bc6
  have bound := six_seven_arithmetic (B.getD 5 0) (s 5).loB (s 6).hiB
    (B.getD 6 0) (s 7).hiB pred bd5.2.2.1 bd6.2.2.2.1 b6b
    bd7.2.2.2.1 hb6 equation6
  have previous : (s 7).prevB≤7 := by
    rw [prev7]
    exact bound.2
  have digit : (B.getD 7 0+(s 7).loB)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  calc
    C.getD 6 0=(B.getD 7 0+(s 7).loB)%10+(s 7).prevB := bc7
    _ ≤ 9+7 := Nat.add_le_add digit previous
    _ = 16 := rfl

#print axioms six_seven_arithmetic
#print axioms incoming_run_six_seven_seventh_upper
end W20ScalarT240.Terminal73ElevenSixSevenIncoming
