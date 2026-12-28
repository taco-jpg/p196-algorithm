import P196.W20ScalarT240.Terminal5ThirteenNineCarryAlgebra
import P196.W20ScalarT240.Terminal9FourTenProfileActual
import P196.W20ScalarT240.Terminal5ThreeNineForcedProfile

namespace W20ScalarT240.Terminal5ThirteenNineCarry
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)


private theorem two_cuts (q : List Nat) (scalar i c v : Nat)
    (hi : i+1<q.length) (hc : highCarryAt q scalar (i+2)=c)
    (hv : highCarryAt q scalar i=v) :
    (q.getD i 0+(q.getD (i+1) 0+c)/10)/10=v := by
  have a := highCarryAt_eq q scalar i (by omega)
  have b := highCarryAt_eq q scalar (i+1) hi
  rw [b,hc] at a
  exact a.symm.trans hv

theorem caps_phase5_71039139_actual_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,9]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 6=1 ∧
    highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 6=1 ∧
    highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=0 ∧
    (rows.getD (base+8) []).take 6=[1,13,17,15,13,16] ∧
    (rows.getD (base+9) []).take 5=[5,12,14,10,11] := by
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have entry4 : (rows.getD (base+5) []).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  obtain ⟨_cut5,_cut6,_cut7,cut9,_rest⟩ :=
    Terminal5ThreeNineForcedProfile.caps_phase5_71039_forced_profile
      width rows hc base hb hw4 entry4
  let N : Fin 19 := 13
  let M : Fin 19 := 9
  obtain ⟨a,aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 6 (by decide) hw 6 (by decide)
  have q6 : (rows.getD (base+6) []).take 6=row6 N M a := by
    change (rows.getD (base+6) []).take 6=
      (step 5 ((rows.getD (base+5) []).take 6) a.val).take 6 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 6 (by decide) hw 6 (by decide)
  have q7 : (rows.getD (base+7) []).take 6=row7 N M a b := by
    change (rows.getD (base+7) []).take 6=
      (step 6 ((rows.getD (base+6) []).take 6) b.val).take 6 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 6 (by decide) hw 6 (by decide)
  have q8 : (rows.getD (base+8) []).take 6=row8 N M a b c := by
    change (rows.getD (base+8) []).take 6=
      (step 7 ((rows.getD (base+7) []).take 6) c.val).take 6 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 6 (by decide) hw 5 (by decide)
  have q9 : (rows.getD (base+9) []).take 5=row9 N M a b c d := by
    change (rows.getD (base+9) []).take 5=
      (step 8 ((rows.getD (base+8) []).take 6) d.val).take 5 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,ea,_e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 5 (by decide) hw5 5 (by decide)
  have val9_0 : (rows.getD (base+9) []).getD 3 0=(row9 N M a b c d).getD 3 0 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q9
    dsimp only at h
    rw [take_getD _ 5 3 (by decide)] at h
    exact h
  have val9_1 : (rows.getD (base+9) []).getD 4 0=(row9 N M a b c d).getD 4 0 := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) q9
    dsimp only at h
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len9 := (caps_head_data width rows hc (base+9) (by omega)).source_length
  have ecut : highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=e.val := ea.symm
  have gate9 := two_cuts (rows.getD (base+9) []) (scalarCarry (base+9)) 3 e.val 1
    (by rw [len9]; omega) ecut cut9
  rw [val9_0,val9_1] at gate9
  have image := image_certificate a b c d e gate9
  have actual_profile := Terminal9FourTenProfile.caps_phase9_5121410_fifth_profile
    width rows hc base hb hw5 ((row9 N M a b c d).getD 4 0) (q9.trans image)
  have finite_profile : Terminal9FourTenProfile.TenResult
      ((row9 N M a b c d).getD 4 0) e.val := by
    rw [ea]
    exact actual_profile
  obtain ⟨h5,h7,h9,forced8,forced9⟩ := after_certificate a b c d e gate9 finite_profile
  exact ⟨aa.symm.trans h5,ca.symm.trans h7,ea.symm.trans h9,
    q8.trans forced8,q9.trans forced9⟩

#print axioms caps_phase5_71039139_actual_profile
end W20ScalarT240.Terminal5ThirteenNineCarry
