import P196.W20ScalarT240.Terminal73ElevenEightSmallIncoming
import P196.W20ScalarT240.Terminal73IncomingDualTrap

/-! The SAME incoming fourth8/fifth6 prefix: a zero-sixth dual entry and a fourth-sixth upper bound. -/
namespace W20ScalarT240.Terminal73ElevenSixIncoming
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem six_predecessor_arithmetic (d l k f j : Nat)
    (hd : d=5 ∨ d=14) (lb : l≤1) (kb : k≤1) (fb : f≤18) (jb : j≤1)
    (hk : k=(f+j)/10)
    (ec : 6=(f+(d+l)/10)%10+(d+k)%10) : f=1 ∨ f=10 := by
  have kc : k=0 ∨ k=1 := by omega
  rcases hd with d5 | d14 <;> rcases kc with k0 | k1 <;> omega

theorem incoming_run_six_predecessor
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 6≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (six : C.getD 4 0=6) :
    B.getD 5 0=1 ∨ B.getD 5 0=10 := by
  rcases hr with ⟨_hw,_lenA,_lenB,_lenC,_prefixes,_initial,
    _terminal,_bounded,_first,columns⟩
  have col3 : Column (s 3) (s 4) (A.getD 3 0) (B.getD 3 0) (C.getD 2 0) :=
    columns 3 (by decide) (by omega)
  have col4 : Column (s 4) (s 5) (A.getD 4 0) (B.getD 4 0) (C.getD 3 0) :=
    columns 4 (by decide) (by omega)
  have col5 : Column (s 5) (s 6) (A.getD 5 0) (B.getD 5 0) (C.getD 4 0) :=
    columns 5 (by decide) (by omega)
  rcases col3 with ⟨bd3,bd4,_a3,_b3,_c2,_la3,_ha3,_ab3,
    lb3,_hb3,_bc3,_lc3,_hc3,prev4⟩
  rcases col4 with ⟨_bd4,bd5,_a4,b4b,_c3,_la4,_ha4,_ab4,
    lb4,hb4,bc4,_lc4,_hc4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,b5b,_c4,_la5,_ha5,_ab5,
    _lb5,hb5,bc5,_lc5,_hc5,_prev6⟩
  have equation4 : 8=(B.getD 4 0+(B.getD 3 0+(s 3).loB)/10)%10+
      (B.getD 3 0+(s 4).hiB)%10 := by
    rw [lb3,prev4] at bc4
    simpa only [four] using bc4
  have predecessor5 := Terminal73ElevenIncomingFifth.eight_predecessor_arithmetic
    (B.getD 3 0) (s 3).loB (s 4).hiB (s 5).hiB (B.getD 4 0)
    predecessor bd3.2.2.1 bd4.2.2.2.1 bd5.2.2.2.1 b4b hb4 equation4
  have equation5 : 6=(B.getD 5 0+(B.getD 4 0+(s 4).loB)/10)%10+
      (B.getD 4 0+(s 5).hiB)%10 := by
    rw [lb4,prev5] at bc5
    simpa only [six] using bc5
  exact six_predecessor_arithmetic (B.getD 4 0) (s 4).loB (s 5).hiB
    (B.getD 5 0) (s 6).hiB predecessor5 bd4.2.2.1 bd5.2.2.2.1 b5b
    bd6.2.2.2.1 hb5 equation5

theorem six_zero_arithmetic (f l j g k : Nat)
    (hf : f=1 ∨ f=10) (lb : l≤1) (jb : j≤1) (gb : g≤18) (kb : k≤1)
    (hj : j=(g+k)/10)
    (ec : 0=(g+(f+l)/10)%10+(f+j)%10) :
    f=10 ∧ g=9 ∧ j=0 ∧ k=0 := by
  rcases hf with f1 | f10
  · have low : (f+l)/10=0 := by omega
    have rem : (f+j)%10=1+j := by omega
    omega
  · have low : (f+l)/10=1 := by omega
    have rem : (f+j)%10=j := by omega
    have j0 : j=0 := by omega
    have g9 : g=9 := by omega
    exact ⟨f10,g9,j0,by omega⟩

theorem six_four_arithmetic (f l j g k : Nat)
    (hf : f=1 ∨ f=10) (lb : l≤1) (jb : j≤1) (gb : g≤18) (kb : k≤1)
    (hj : j=(g+k)/10)
    (ec : 4=(g+(f+l)/10)%10+(f+j)%10) :
    (g=3 ∨ g=12) ∧ (g+k)%10≤4 := by
  have jc : j=0 ∨ j=1 := by omega
  rcases hf with f1 | f10 <;> rcases jc with j0 | j1 <;> omega

theorem incoming_run_six_zero_high
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 7≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (six : C.getD 4 0=6) (zero : C.getD 5 0=0) :
    (s 7).hiC=1 := by
  have pred := incoming_run_six_predecessor base width A B C s hr (by omega)
    predecessor four six
  have whole := hr
  rcases hr with ⟨_hw,_lenA,_lenB,_lenC,_prefixes,_initial,
    _terminal,_bounded,_first,columns⟩
  have col5 : Column (s 5) (s 6) (A.getD 5 0) (B.getD 5 0) (C.getD 4 0) :=
    columns 5 (by decide) (by omega)
  have col6 : Column (s 6) (s 7) (A.getD 6 0) (B.getD 6 0) (C.getD 5 0) :=
    columns 6 (by decide) (by omega)
  rcases col5 with ⟨bd5,bd6,_a5,_b5,_c4,_la5,_ha5,_ab5,
    lb5,_hb5,_bc5,_lc5,_hc5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,b6b,_c5,_la6,_ha6,_ab6,
    lb6,hb6,bc6,_lc6,_hc6,prev7⟩
  have equation6 : 0=(B.getD 6 0+(B.getD 5 0+(s 5).loB)/10)%10+
      (B.getD 5 0+(s 6).hiB)%10 := by
    rw [lb5,prev6] at bc6
    simpa only [zero] using bc6
  have entry := six_zero_arithmetic (B.getD 5 0) (s 5).loB (s 6).hiB
    (B.getD 6 0) (s 7).hiB pred bd5.2.2.1 bd6.2.2.2.1 b6b
    bd7.2.2.2.1 hb6 equation6
  have low6 : (s 6).loB=1 := by
    have lb := bd5.2.2.1
    have f10 := entry.1
    omega
  have low7 : (s 7).loB=1 := by
    have g9 := entry.2.1
    omega
  have prev : (s 7).prevB=9 := by
    have g9 := entry.2.1
    have k0 := entry.2.2.2
    omega
  by_cases high : (s 7).hiC=1
  · exact high
  · have bound := bd7.2.2.2.2.2.1
    have zeroH : (s 7).hiC=0 := by omega
    have trap : Terminal73IncomingDualTrap.DualTrap (s 7) :=
      ⟨low7,entry.2.2.2,zeroH,prev⟩
    exact False.elim (Terminal73IncomingDualTrap.run_no_dual_trap
      base width A B C s whole 7 (by decide) hw trap)

theorem incoming_run_six_four_seventh_upper
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 8≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (six : C.getD 4 0=6) (nextFour : C.getD 5 0=4) :
    C.getD 6 0≤13 := by
  have pred := incoming_run_six_predecessor base width A B C s hr (by omega)
    predecessor four six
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
  have equation6 : 4=(B.getD 6 0+(B.getD 5 0+(s 5).loB)/10)%10+
      (B.getD 5 0+(s 6).hiB)%10 := by
    rw [lb5,prev6] at bc6
    simpa only [nextFour] using bc6
  have bound := six_four_arithmetic (B.getD 5 0) (s 5).loB (s 6).hiB
    (B.getD 6 0) (s 7).hiB pred bd5.2.2.1 bd6.2.2.2.1 b6b
    bd7.2.2.2.1 hb6 equation6
  have previous : (s 7).prevB≤4 := by
    rw [prev7]
    exact bound.2
  have digit : (B.getD 7 0+(s 7).loB)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  calc
    C.getD 6 0=(B.getD 7 0+(s 7).loB)%10+(s 7).prevB := bc7
    _ ≤ 9+4 := Nat.add_le_add digit previous
    _ = 13 := rfl

#print axioms six_predecessor_arithmetic
#print axioms incoming_run_six_predecessor
#print axioms six_zero_arithmetic
#print axioms six_four_arithmetic
#print axioms incoming_run_six_zero_high
#print axioms incoming_run_six_four_seventh_upper
end W20ScalarT240.Terminal73ElevenSixIncoming
