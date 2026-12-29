import P196.W20ScalarT240.Terminal25ElevenFourthAlgebra
import P196.W20ScalarT240.Terminal25TripleFutureActual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal25ElevenFourth
open ColumnNormalization ActualPrefixForward ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem entry_eleven_ne_seventeen (a u : Nat)
    (h : Terminal25TripleFuture.Entry 11 a 17 u) : False := by
  rcases h with h | h | h | h | h | h <;> omega

theorem caps_phase25_81211_ten_add_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (j : Fin 2)
    (hentry : (rows.getD (base+25) []).take 4=[8,12,11,10+j.val]) : False := by
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) [])
      (scalarCarry (base+25)) 4 := aa
  have q26 : (rows.getD (base+26) []).take 4=row26 j a := by
    change (rows.getD (base+26) []).take 4=
      (step 25 ((rows.getD (base+25) []).take 4) a.val).take 4 at e25
    simpa only [hentry,row26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) [])
      (scalarCarry (base+26)) 4 := ba
  have q27 : (rows.getD (base+27) []).take 4=row27 j a b := by
    change (rows.getD (base+27) []).take 4=
      (step 26 ((rows.getD (base+26) []).take 4) b.val).take 4 at e26
    simpa only [q26,row27] using e26
  obtain ⟨c,ca,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) [])
      (scalarCarry (base+27)) 4 := ca
  have q28 : (rows.getD (base+28) []).take 4=row28 j a b c := by
    change (rows.getD (base+28) []).take 4=
      (step 27 ((rows.getD (base+27) []).take 4) c.val).take 4 at e27
    simpa only [q27,row28] using e27
  obtain ⟨d,da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) [])
      (scalarCarry (base+28)) 4 := da
  have q29 : (rows.getD (base+29) []).take 3=row29 j a b c d := by
    change (rows.getD (base+29) []).take 3=
      (step 28 ((rows.getD (base+28) []).take 4) d.val).take 3 at e28
    simpa only [q28,row29] using e28
  have v25 : (rows.getD (base+25) []).getD 2 0=11 :=
    take_value _ _ 4 2 (by decide) hentry
  have v29 : (rows.getD (base+29) []).getD 1 0=17 :=
    (take_value _ _ 3 1 (by decide) q29).trans (second_seventeen j a b c d)
  have entry := Terminal25TripleFuture.caps_phase25_third_cut29_profile
    width rows hc base hb
  rw [v25,v29] at entry
  exact entry_eleven_ne_seventeen _ _ entry

#print axioms caps_phase25_81211_ten_add_excluded
end W20ScalarT240.Terminal25ElevenFourth
