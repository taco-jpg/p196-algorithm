import P196.W20ScalarT240.Terminal73ElevenEightSmallIncoming
import P196.W20ScalarT240.Terminal73IncomingTrap

/-! Incoming fourth8/fifth8/sixth10 has a reverse-carry-aware seventh upper bound. -/
namespace W20ScalarT240.Terminal73ElevenEightTenIncoming
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem eight_predecessor_arithmetic (d l k f j : Nat)
    (hd : d=5 ∨ d=14) (lb : l≤1) (kb : k≤1) (fb : f≤18) (jb : j≤1)
    (hk : k=(f+j)/10)
    (ec : 8=(f+(d+l)/10)%10+(d+k)%10) : f=3 ∨ f=12 := by
  have kc : k=0 ∨ k=1 := by omega
  rcases hd with d5 | d14 <;> rcases kc with k0 | k1 <;> omega

theorem incoming_run_eight_predecessor
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 6≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (eight : C.getD 4 0=8) :
    B.getD 5 0=3 ∨ B.getD 5 0=12 := by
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
  have equation5 : 8=(B.getD 5 0+(B.getD 4 0+(s 4).loB)/10)%10+
      (B.getD 4 0+(s 5).hiB)%10 := by
    rw [lb4,prev5] at bc5
    simpa only [eight] using bc5
  exact eight_predecessor_arithmetic (B.getD 4 0) (s 4).loB (s 5).hiB
    (B.getD 5 0) (s 6).hiB predecessor5 bd4.2.2.1 bd5.2.2.2.1 b5b
    bd6.2.2.2.1 hb5 equation5

theorem ten_predecessor_arithmetic (f l j g k : Nat)
    (hf : f=3 ∨ f=12) (lb : l≤1) (jb : j≤1) (gb : g≤18) (kb : k≤1)
    (hj : j=(g+k)/10)
    (ec : 10=(g+(f+l)/10)%10+(f+j)%10) :
    (g=7 ∨ g=16) ∧ (g+k)%10≤8 := by
  have jc : j=0 ∨ j=1 := by omega
  rcases hf with f3 | f12 <;> rcases jc with j0 | j1 <;> omega

theorem eight_ten_maximal_arithmetic (g l k f j : Nat)
    (hg : g=7 ∨ g=16) (lb : l≤1) (kb : k≤1) (fb : f≤18) (jb : j≤1)
    (hk : k=(f+j)/10)
    (ec : 17=(f+(g+l)/10)%10+(g+k)%10) :
    g=7 ∧ f=9 ∧ k=1 ∧ j=1 := by
  rcases hg with g7 | g16
  · have low : (g+l)/10=0 := by omega
    have rem : (g+k)%10=7+k := by omega
    have k1 : k=1 := by omega
    have f9 : f=9 := by omega
    exact ⟨g7,f9,k1,by omega⟩
  · have low : (g+l)/10=1 := by omega
    have rem : (g+k)%10=6+k := by omega
    omega

private theorem tight_finish (n h : Nat) (hn : n≤17) (hh : h≤1)
    (hmax : n=17 → h=0) : n+h≤17 := by
  by_cases he : n=17
  · have hz := hmax he
    omega
  · omega

theorem incoming_run_eight_ten_seventh_tight
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 8≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=8) (eight : C.getD 4 0=8) (ten : C.getD 5 0=10) :
    C.getD 6 0+(s 8).hiC≤17 := by
  have pred := incoming_run_eight_predecessor base width A B C s hr (by omega)
    predecessor four eight
  have whole := hr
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
    lb6,hb6,bc6,_lc6,_hc6,prev7⟩
  rcases col7 with ⟨_bd7,bd8,_a7,b7b,_c6,_la7,_ha7,_ab7,
    lb7,hb7,bc7,_lc7,_hc7,prev8⟩
  have equation6 : 10=(B.getD 6 0+(B.getD 5 0+(s 5).loB)/10)%10+
      (B.getD 5 0+(s 6).hiB)%10 := by
    rw [lb5,prev6] at bc6
    simpa only [ten] using bc6
  have next := ten_predecessor_arithmetic (B.getD 5 0) (s 5).loB (s 6).hiB
    (B.getD 6 0) (s 7).hiB pred bd5.2.2.1 bd6.2.2.2.1 b6b
    bd7.2.2.2.1 hb6 equation6
  have previous : (s 7).prevB≤8 := by
    rw [prev7]
    exact next.2
  have digit : (B.getD 7 0+(s 7).loB)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have upper : C.getD 6 0≤17 := by
    calc
      C.getD 6 0=(B.getD 7 0+(s 7).loB)%10+(s 7).prevB := bc7
      _ ≤ 9+8 := Nat.add_le_add digit previous
      _ = 17 := rfl
  have maxZero : C.getD 6 0=17 → (s 8).hiC=0 := by
    intro maximal
    have equation7 : 17=(B.getD 7 0+(B.getD 6 0+(s 6).loB)/10)%10+
        (B.getD 6 0+(s 7).hiB)%10 := by
      rw [lb6,prev7] at bc7
      simpa only [maximal] using bc7
    have entry := eight_ten_maximal_arithmetic (B.getD 6 0) (s 6).loB (s 7).hiB
      (B.getD 7 0) (s 8).hiB next.1 bd6.2.2.1 bd7.2.2.2.1 b7b
      bd8.2.2.2.1 hb7 equation7
    have low7 : (s 7).loB=0 := by
      have g7 := entry.1
      have lb := bd6.2.2.1
      omega
    have low8 : (s 8).loB=0 := by
      have f9 := entry.2.1
      omega
    have previous8 : (s 8).prevB=0 := by
      have f9 := entry.2.1
      have j1 := entry.2.2.2
      omega
    by_cases highZero : (s 8).hiC=0
    · exact highZero
    · have bound := bd8.2.2.2.2.2.1
      have highOne : (s 8).hiC=1 := by omega
      have trap : Terminal73IncomingTrap.Trap (s 8) :=
        ⟨low8,entry.2.2.2,highOne,previous8⟩
      exact False.elim (Terminal73IncomingTrap.run_no_trap
        base width A B C s whole 8 (by decide) hw trap)
  exact tight_finish (C.getD 6 0) (s 8).hiC upper bd8.2.2.2.2.2.1 maxZero

#print axioms eight_predecessor_arithmetic
#print axioms incoming_run_eight_predecessor
#print axioms ten_predecessor_arithmetic
#print axioms eight_ten_maximal_arithmetic
#print axioms incoming_run_eight_ten_seventh_tight
end W20ScalarT240.Terminal73ElevenEightTenIncoming
