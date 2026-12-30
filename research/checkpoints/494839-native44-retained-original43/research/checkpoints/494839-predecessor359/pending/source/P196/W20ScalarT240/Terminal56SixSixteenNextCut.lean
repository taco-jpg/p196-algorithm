import P196.W20ScalarT240.Terminal57EightFifthActual
import P196.W20ScalarT240.Terminal58SeventeenNineZero

namespace W20ScalarT240.Terminal56SixSixteenNextCut
open ColumnNormalization Terminal57EightFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- A structural projection of the accepted source-sixth relation. -/
theorem source_eleven_sixteen (u D y a : Nat)
    (p : SixthPort u D y a) (hu : u=11 ∨ u=16) :
    (y=9 ∨ y=14) ∧ a=1 := by
  simp only [SixthPort,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp_all

private theorem image58 (y : Fin 19) (a : Fin 2)
    (hy : y.val=9 ∨ y.val=14) (ha : a.val=1) :
    row58 y a=[16,18,14,17,9] := by
  have ea : a=(1 : Fin 2) := Fin.ext ha
  subst a
  rcases hy with hy | hy
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    subst y
    decide +kernel
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    subst y
    decide +kernel

/-- The same actual58 and59 cut5 cannot both be zero in these two
original16 source-sixth cases. The complete future profile is reused. -/
theorem caps_phase56_six_sixteen_eleven_sixteen_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hcase : (rows.getD (base+56) []).getD 5 0=11 ∨
      (rows.getD (base+56) []).getD 5 0=16) :
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 ∨
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_future_profile width rows hc base hb h56 h16
  have hu : u.val=11 ∨ u.val=16 := by
    simpa only [p.uval] using hcase
  have port := source_eleven_sixteen _ _ _ _ p.sixth_port hu
  have q58 : (rows.getD (base+58) []).take 5=[16,18,14,17,9] :=
    p.q58.trans (image58 y a port.1 port.2)
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) p.width_seven
  have bCases : b.val=0 ∨ b.val=1 := by omega
  rcases bCases with hb0 | hb1
  · have cCases : c.val=0 ∨ c.val=1 := by omega
    rcases cCases with hc0 | hc1
    · exact False.elim
        (Terminal58SeventeenNineZero.caps_phase58_seventeen_nine_zero_excluded
          width rows hc base hb hw5 q58
          (p.bcut.symm.trans hb0) (p.ccut.symm.trans hc0))
    · exact Or.inr (p.ccut.symm.trans hc1)
  · exact Or.inl (p.bcut.symm.trans hb1)

theorem caps_phase56_six_sixteen_eleven_sixteen_next_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hcase : (rows.getD (base+56) []).getD 5 0=11 ∨
      (rows.getD (base+56) []).getD 5 0=16)
    (h58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0) :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 := by
  have cuts := caps_phase56_six_sixteen_eleven_sixteen_cuts
    width rows hc base hb h56 h16 hcase
  rcases cuts with hbad | hgood
  · omega
  · exact hgood

#print axioms source_eleven_sixteen
#print axioms caps_phase56_six_sixteen_eleven_sixteen_cuts
#print axioms caps_phase56_six_sixteen_eleven_sixteen_next_cut
end W20ScalarT240.Terminal56SixSixteenNextCut
