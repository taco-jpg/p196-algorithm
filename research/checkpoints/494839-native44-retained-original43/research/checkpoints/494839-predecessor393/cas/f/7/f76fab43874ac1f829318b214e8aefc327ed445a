import P196.W20ScalarT240.Terminal17ElevenSixthAlgebra
import P196.W20ScalarT240.Terminal17SixteenSixthFutureActual

namespace W20ScalarT240.Terminal17ElevenSixth
open ColumnNormalization Terminal17HighSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem small_of_not_large (x : Nat) (h : ¬10≤x) : x≤9 := by omega

theorem caps_low11_high13_eleven_large_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (hlarge : 10≤(rows.getD (base+17) []).getD 5 0) : False := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j1 : j=1 := index_eleven j (p.jval.trans hv)
  subst j
  have large : 10≤x.val := by simpa only [p.xval] using hlarge
  have pairs := cover_eleven_large x.val a.val p.cover large
  have choice : ∃ i : Fin 2, x=elevenX i ∧ a=elevenA i := by
    rcases pairs with ⟨hx,ha⟩ | ⟨hx,ha⟩
    · refine ⟨0,?_,?_⟩
      · apply Fin.ext
        change x.val=10
        exact hx
      · apply Fin.ext
        change a.val=1
        exact ha
    · refine ⟨1,?_,?_⟩
      · apply Fin.ext
        change x.val=15
        exact hx
      · apply Fin.ext
        change a.val=0
        exact ha
  obtain ⟨i,hx,ha⟩ := choice
  rw [hx,ha] at p
  have profile := coalesced_profile i b c d e f p.gate21cover p.gate22
  have q22 : (rows.getD (base+22) []).take 5=[18,11,6,9,9] :=
    p.q22.trans profile.2.2.2.2.2.2
  have zero22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5=0 :=
    p.fcut.symm.trans profile.2.2.1
  obtain ⟨g,_gcut,q25⟩ := Terminal17SixteenSixthFuture.caps_phase22_1811699_zero_phase25
    width rows hc base hb (Nat.le_trans (by decide : 5≤6) hw6) q22 zero22
  exact Terminal25ElevenFourth.caps_phase25_81211_ten_add_excluded
    width rows hc base hb (Nat.le_trans (by decide : 4≤6) hw6) g q25

theorem caps_low11_high13_eleven_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+17) []).getD 5 0≤9 := by
  by_cases hlarge : 10≤(rows.getD (base+17) []).getD 5 0
  · exact (caps_low11_high13_eleven_large_excluded width rows hc base hb
      k11 hentry h13one hv hlarge).elim
  · exact small_of_not_large _ hlarge

theorem caps_low11_high13_eleven_cut5_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0 := by
  have upper := caps_low11_high13_eleven_sixth_upper width rows hc base hb
    k11 hentry h13one hv
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j1 : j=1 := index_eleven j (p.jval.trans hv)
  subst j
  have small : x.val≤9 := by simpa only [p.xval] using upper
  exact p.inner17.trans (cover_eleven_small_cut x.val a.val p.cover small)

#print axioms caps_low11_high13_eleven_large_excluded
#print axioms caps_low11_high13_eleven_sixth_upper
#print axioms caps_low11_high13_eleven_cut5_zero
end W20ScalarT240.Terminal17ElevenSixth
