import P196.W20ScalarT240.Terminal73ElevenEightSmallIncoming
import P196.W20ScalarT240.Terminal73IncomingTrap

/-! A maximal sixth coefficient enters the previously verified incoming trap
unless its actual reverse carry is zero. The old trap induction is reused. -/
namespace W20ScalarT240.Terminal73ElevenEightTightIncoming
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem maximal_remainder_arithmetic (p d l k f j : Nat)
    (plo : 5≤p) (phi : p≤8) (hd : d=5 ∨ d=14)
    (lb : l≤1) (kb : k≤1) (fb : f≤18) (jb : j≤1)
    (ek : k=(f+j)/10)
    (ec : p=(f+(d+l)/10)%10+(d+k)%10)
    (er : (f+j)%10+4=p) : f+5=p ∧ j=1 := by
  rcases hd with d5 | d14
  · have low : (d+l)/10=0 := by omega
    have rem : (d+k)%10=5+k := by omega
    rw [low,rem,Nat.add_zero] at ec
    have qf : f/10=0 ∨ f/10=1 := by omega
    rcases qf with q0 | q1 <;> omega
  · have low : (d+l)/10=1 := by omega
    have rem : (d+k)%10=4+k := by omega
    rw [low,rem] at ec
    have qf : (f+1)/10=0 ∨ (f+1)/10=1 := by omega
    rcases qf with q0 | q1 <;> omega

private theorem maximum_digit (g l j p r : Nat)
    (gb : g≤18) (jb : j≤1) (el : l=0)
    (ec : p+5=(g+l)%10+r) (er : r+4=p)
    (ej : 1=(g+j)/10) : g=9 ∧ j=1 := by omega

theorem incoming_run_eight_maximal_entry
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 7≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (plo : 5≤C.getD 4 0) (phi : C.getD 4 0≤8)
    (maximal : C.getD 5 0=C.getD 4 0+5) :
    B.getD 5 0+5=C.getD 4 0 ∧ B.getD 6 0=9 ∧
    (s 7).loB=0 ∧ (s 7).hiB=1 ∧ (s 7).prevB=0 := by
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
    lb5,hb5,bc5,_lc5,_hc5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,b6b,_c5,_la6,_ha6,_ab6,
    lb6,hb6,bc6,_lc6,_hc6,prev7⟩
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
  have small := Terminal73ElevenEightSmallIncoming.eight_small_delayed_arithmetic
    (C.getD 4 0) (B.getD 4 0) (s 4).loB (s 5).hiB (B.getD 5 0) (s 6).hiB
    predecessor5 plo phi bd4.2.2.1 bd5.2.2.2.1 b5b bd6.2.2.2.1 hb5 equation5
  have digit6 : (B.getD 6 0+(s 6).loB)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have previous : (s 6).prevB+4=C.getD 4 0 := by
    rw [←prev6] at small
    rw [maximal] at bc6
    omega
  have remainder6 : (B.getD 5 0+(s 6).hiB)%10+4=C.getD 4 0 := by
    simpa only [prev6] using previous
  have selected := maximal_remainder_arithmetic
    (C.getD 4 0) (B.getD 4 0) (s 4).loB (s 5).hiB (B.getD 5 0) (s 6).hiB
    plo phi predecessor5 bd4.2.2.1 bd5.2.2.2.1 b5b bd6.2.2.2.1 hb5 equation5 remainder6
  have low6 : (s 6).loB=0 := by
    have bb := bd5.2.2.1
    have smallf := selected.1
    omega
  have sixeq : C.getD 4 0+5=(B.getD 6 0+(s 6).loB)%10+(s 6).prevB := by
    simpa only [maximal] using bc6
  have high6eq : 1=(B.getD 6 0+(s 7).hiB)/10 := by
    simpa only [selected.2] using hb6
  have next := maximum_digit (B.getD 6 0) (s 6).loB (s 7).hiB
    (C.getD 4 0) (s 6).prevB b6b bd7.2.2.2.1 low6 sixeq previous high6eq
  have low7 : (s 7).loB=0 := by
    rw [next.1,low6] at lb6
    exact lb6
  have prev7zero : (s 7).prevB=0 := by
    rw [next.1,next.2] at prev7
    exact prev7
  exact ⟨selected.1,next.1,low7,next.2,prev7zero⟩

theorem incoming_run_eight_small_sixth_tight
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 7≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (plo : 5≤C.getD 4 0) (phi : C.getD 4 0≤8) :
    C.getD 5 0+(s 7).hiC≤C.getD 4 0+5 := by
  have upper := Terminal73ElevenEightSmallIncoming.incoming_run_eight_small_sixth_upper
    base width A B C s hr hw predecessor four plo phi
  have bound7 : Bounded (s 7) := by
    rcases hr with ⟨_,_,_,_,_,_,_,bounded,_,_⟩
    exact bounded 7 hw
  have hb := bound7.2.2.2.2.2.1
  by_cases heq : C.getD 5 0=C.getD 4 0+5
  · have entry := incoming_run_eight_maximal_entry
      base width A B C s hr hw predecessor four plo phi heq
    have zero : (s 7).hiC=0 := by
      by_cases hz : (s 7).hiC=0
      · exact hz
      · have one : (s 7).hiC=1 := by omega
        have trap : Terminal73IncomingTrap.Trap (s 7) :=
          ⟨entry.2.2.1,entry.2.2.2.1,one,entry.2.2.2.2⟩
        exact False.elim
          (Terminal73IncomingTrap.run_no_trap base width A B C s hr 7 (by decide) hw trap)
    omega
  · omega

#print axioms maximal_remainder_arithmetic
#print axioms incoming_run_eight_maximal_entry
#print axioms incoming_run_eight_small_sixth_tight
end W20ScalarT240.Terminal73ElevenEightTightIncoming
