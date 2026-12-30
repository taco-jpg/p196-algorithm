import P196.W20ScalarT240.Terminal73ElevenEightSmallIncoming

/-! Shared incoming-column propagation on the fourth8/fifth5/sixth10 branch. -/
namespace W20ScalarT240.Terminal73ElevenFiveTenIncoming
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem five_ten_predecessor_arithmetic (d l k f j : Nat)
    (hd : d=5 ∨ d=14) (hl : l≤1) (hk : k≤1) (hf : f≤18) (hj : j≤1)
    (ek : k=(f+j)/10)
    (e5 : 5=(f+(d+l)/10)%10+(d+k)%10)
    (er : (f+j)%10=1) : f=0 ∧ j=1 := by
  rcases hd with d5 | d14
  · have low : (d+l)/10=0 := by omega
    have rem : (d+k)%10=5+k := by omega
    rw [low,rem,Nat.add_zero] at e5
    have qf : f/10=0 ∨ f/10=1 := by omega
    rcases qf with q0 | q1 <;> omega
  · have low : (d+l)/10=1 := by omega
    have rem : (d+k)%10=4+k := by omega
    rw [low,rem] at e5
    have qf : (f+1)/10=0 ∨ (f+1)/10=1 := by omega
    rcases qf with q0 | q1 <;> omega

private theorem ten_digit (g l j : Nat)
    (gb : g≤18) (jb : j≤1) (el : l=0)
    (ec : 10=(g+l)%10+1) (ej : 1=(g+j)/10) :
    g=9 ∧ j=1 := by omega

private theorem nine_digit (g l j : Nat)
    (gb : g≤18) (jb : j≤1) (el : l=0)
    (ec : 9=(g+l)%10+0) (ej : 1=(g+j)/10) :
    g=9 ∧ j=1 := by omega

theorem incoming_run_five_ten_later_upper
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 9≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (five : C.getD 4 0=5) (six : C.getD 5 0=10) :
    C.getD 6 0≤9 ∧ (C.getD 6 0=9 → C.getD 7 0≤9) := by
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
  have col7 : Column (s 7) (s 8) (A.getD 7 0) (B.getD 7 0) (C.getD 6 0) :=
    columns 7 (by decide) (by omega)
  have col8 : Column (s 8) (s 9) (A.getD 8 0) (B.getD 8 0) (C.getD 7 0) :=
    columns 8 (by decide) (by omega)
  rcases col3 with ⟨bd3,bd4,_a3,_b3,_c2,_la3,_ha3,_ab3,
    lb3,_hb3,_bc3,_lc3,_hc3,prev4⟩
  rcases col4 with ⟨_bd4,bd5,_a4,b4b,_c3,_la4,_ha4,_ab4,
    lb4,hb4,bc4,_lc4,_hc4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,b5b,_c4,_la5,_ha5,_ab5,
    lb5,hb5,bc5,_lc5,_hc5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,b6b,_c5,_la6,_ha6,_ab6,
    lb6,hb6,bc6,_lc6,_hc6,prev7⟩
  rcases col7 with ⟨_bd7,bd8,_a7,b7b,_c6,_la7,_ha7,_ab7,
    lb7,hb7,bc7,_lc7,_hc7,prev8⟩
  rcases col8 with ⟨_bd8,_bd9,_a8,_b8,_c7,_la8,_ha8,_ab8,
    _lb8,_hb8,bc8,_lc8,_hc8,_prev9⟩
  have equation4 : 8=(B.getD 4 0+(B.getD 3 0+(s 3).loB)/10)%10+
      (B.getD 3 0+(s 4).hiB)%10 := by
    rw [lb3,prev4] at bc4
    simpa only [four] using bc4
  have predecessor5 := Terminal73ElevenIncomingFifth.eight_predecessor_arithmetic
    (B.getD 3 0) (s 3).loB (s 4).hiB (s 5).hiB (B.getD 4 0)
    predecessor bd3.2.2.1 bd4.2.2.2.1 bd5.2.2.2.1 b4b hb4 equation4
  have equation5 : 5=(B.getD 5 0+(B.getD 4 0+(s 4).loB)/10)%10+
      (B.getD 4 0+(s 5).hiB)%10 := by
    rw [lb4,prev5] at bc5
    simpa only [five] using bc5
  have small := Terminal73ElevenEightSmallIncoming.eight_small_delayed_arithmetic
    5 (B.getD 4 0) (s 4).loB (s 5).hiB (B.getD 5 0) (s 6).hiB
    predecessor5 (by decide) (by decide) bd4.2.2.1 bd5.2.2.2.1
    b5b bd6.2.2.2.1 hb5 equation5
  have digit6 : (B.getD 6 0+(s 6).loB)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have prev6one : (s 6).prevB=1 := by
    rw [six] at bc6
    rw [←prev6] at small
    omega
  have remainder6 : (B.getD 5 0+(s 6).hiB)%10=1 :=
    prev6.symm.trans prev6one
  have selected := five_ten_predecessor_arithmetic
    (B.getD 4 0) (s 4).loB (s 5).hiB (B.getD 5 0) (s 6).hiB
    predecessor5 bd4.2.2.1 bd5.2.2.2.1 b5b bd6.2.2.2.1
    hb5 equation5 remainder6
  have low6 : (s 6).loB=0 := by
    have bb := bd5.2.2.1
    rw [selected.1] at lb5
    omega
  have sixeq : 10=(B.getD 6 0+(s 6).loB)%10+1 := by
    simpa only [six,prev6one] using bc6
  have high6eq : 1=(B.getD 6 0+(s 7).hiB)/10 := by
    simpa only [selected.2] using hb6
  have next := ten_digit (B.getD 6 0) (s 6).loB (s 7).hiB
    b6b bd7.2.2.2.1 low6 sixeq high6eq
  have low7 : (s 7).loB=0 := by
    rw [next.1,low6] at lb6
    exact lb6
  have prev7zero : (s 7).prevB=0 := by
    rw [next.1,next.2] at prev7
    exact prev7
  constructor
  · rw [bc7,prev7zero,Nat.add_zero]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  · intro seven
    have seveneq : 9=(B.getD 7 0+(s 7).loB)%10+0 := by
      simpa only [seven,prev7zero] using bc7
    have high7eq : 1=(B.getD 7 0+(s 8).hiB)/10 := by
      simpa only [next.2] using hb7
    have next8 := nine_digit (B.getD 7 0) (s 7).loB (s 8).hiB
      b7b bd8.2.2.2.1 low7 seveneq high7eq
    have low8 : (s 8).loB=0 := by
      rw [next8.1,low7] at lb7
      exact lb7
    have prev8zero : (s 8).prevB=0 := by
      rw [next8.1,next8.2] at prev8
      exact prev8
    rw [bc8,prev8zero,Nat.add_zero]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))

#print axioms five_ten_predecessor_arithmetic
#print axioms incoming_run_five_ten_later_upper
end W20ScalarT240.Terminal73ElevenFiveTenIncoming
