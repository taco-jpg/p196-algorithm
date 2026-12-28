import P196.W20ScalarT240.Terminal9FourThirteenAlgebra
import P196.W20ScalarT240.Terminal9TwelveThirdProfile

namespace W20ScalarT240.Terminal9FourThirteen
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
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



private theorem one_cut (q : List Nat) (scalar i c v : Nat)
    (hi : i<q.length) (hc : highCarryAt q scalar (i+1)=c)
    (hv : highCarryAt q scalar i=v) : (q.getD i 0+c)/10=v := by
  have h := highCarryAt_eq q scalar i hi
  rw [hc] at h
  exact h.symm.trans hv

theorem caps_phase9_5121413_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+9) []).take 4=[5,12,14,13]) : False := by
  have hw3 : 3≤width := by omega
  have entry2 : (rows.getD (base+9) []).take 2=[5,12] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have entry3 : (rows.getD (base+9) []).take 3=[5,12,14] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  obtain ⟨t,aa,bb,r,n,_tb,_ab,_bb,_aa_actual,_bb_actual,q9triple,_q10triple,
    q11triple,profile,_cut92,cut11⟩ :=
    Terminal9TwelveThirdProfile.caps_phase9_512_third_profile
      width rows hc base hb hw3 entry2
  have t14 : t=14 := congrArg (fun q : List Nat => q.getD 2 0)
    (q9triple.symm.trans entry3)
  have n6 : n=6 := by
    rcases profile with low | middle | high <;> omega
  have q11six : (rows.getD (base+11) []).take 3=[1,7,6] := by
    simpa only [n6] using q11triple
  obtain ⟨_n6,_cut11,cut13,_rest⟩ :=
    Terminal11SevenFuture.caps_phase11_17_third_six width rows hc base hb hw3
      6 (by decide) q11six
  obtain ⟨a,aa,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 4 (by decide) hw 4 (by decide)
  have q10 : (rows.getD (base+10) []).take 4=row10 a := by
    change (rows.getD (base+10) []).take 4=
      (step 9 ((rows.getD (base+9) []).take 4) a.val).take 4 at e9
    simpa only [hentry,row10] using e9
  obtain ⟨b,ba,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 4 (by decide) hw 4 (by decide)
  have q11 : (rows.getD (base+11) []).take 4=row11 a b := by
    change (rows.getD (base+11) []).take 4=
      (step 10 ((rows.getD (base+10) []).take 4) b.val).take 4 at e10
    simpa only [q10,row11] using e10
  obtain ⟨c,ca,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 4 (by decide) hw 4 (by decide)
  have q12 : (rows.getD (base+12) []).take 4=row12 a b c := by
    change (rows.getD (base+12) []).take 4=
      (step 11 ((rows.getD (base+11) []).take 4) c.val).take 4 at e11
    simpa only [q11,row12] using e11
  obtain ⟨d,da,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 4 (by decide) hw 3 (by decide)
  have q13 : (rows.getD (base+13) []).take 3=row13 a b c d := by
    change (rows.getD (base+13) []).take 3=
      (step 12 ((rows.getD (base+12) []).take 4) d.val).take 3 at e12
    simpa only [q12,row13] using e12
  obtain ⟨e,ea,_e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 3 (by decide) hw3 3 (by decide)
  have val11 : (rows.getD (base+11) []).getD 3 0=(row11 a b).getD 3 0 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q11
    dsimp only at h
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len11 := (caps_head_data width rows hc (base+11) (by omega)).source_length
  have ccut : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=c.val := ca.symm
  have gate11 := one_cut (rows.getD (base+11) []) (scalarCarry (base+11)) 3 c.val 0
    (by rw [len11]; omega) ccut cut11
  rw [val11] at gate11
  have val13 : (rows.getD (base+13) []).getD 2 0=(row13 a b c d).getD 2 0 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) q13
    dsimp only at h
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have len13 := (caps_head_data width rows hc (base+13) (by omega)).source_length
  have ecut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=e.val := ea.symm
  have gate13 := one_cut (rows.getD (base+13) []) (scalarCarry (base+13)) 2 e.val 0
    (by rw [len13]; omega) ecut cut13
  rw [val13] at gate13
  exact thirteen_certificate a b c d e gate11 gate13

#print axioms caps_phase9_5121413_excluded
end W20ScalarT240.Terminal9FourThirteen
