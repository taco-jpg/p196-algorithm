import P196.W20ScalarT240.Terminal9FourNineTwelveAlgebra
import P196.W20ScalarT240.Terminal9FourNineSmallActual
import P196.W20ScalarT240.Terminal9TwelveThirdProfile

namespace W20ScalarT240.Terminal9FourNineTwelve
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization Terminal9FourNineSmall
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


theorem caps_phase9_512149_fifth_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=12)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,9,p]) : False := by
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have entry2 : (rows.getD (base+9) []).take 2=[5,12] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have entry3 : (rows.getD (base+9) []).take 3=[5,12,14] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  obtain ⟨t,aa,bb,r,n,_tb,_ab,_bb,aa_actual,_bb_actual,q9triple,_q10triple,
    q11triple,profile,_cut92,cut11⟩ :=
    Terminal9TwelveThirdProfile.caps_phase9_512_third_profile
      width rows hc base hb hw3 entry2
  have t14 : t=14 := congrArg (fun q : List Nat => q.getD 2 0)
    (q9triple.symm.trans entry3)
  have forced : aa=1 ∧ n=6 := by
    rcases profile with low | middle | high <;> omega
  have cut9 : highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 3=1 :=
    aa_actual.symm.trans forced.1
  have q11six : (rows.getD (base+11) []).take 3=[1,7,6] := by
    simpa only [forced.2] using q11triple
  obtain ⟨_n6,_cut11,cut13,cut15,_rest⟩ :=
    Terminal11SevenFuture.caps_phase11_17_third_six width rows hc base hb hw3
      6 (by decide) q11six
  let P : Fin 19 := ⟨p,by omega⟩
  obtain ⟨a,aa,e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 5 (by decide) hw 5 (by decide)
  have q10 : (rows.getD (base+10) []).take 5=row10 P a := by
    change (rows.getD (base+10) []).take 5=
      (step 9 ((rows.getD (base+9) []).take 5) a.val).take 5 at e9
    simpa only [hentry,row10] using e9
  obtain ⟨b,ba,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 5 (by decide) hw 5 (by decide)
  have q11 : (rows.getD (base+11) []).take 5=row11 P a b := by
    change (rows.getD (base+11) []).take 5=
      (step 10 ((rows.getD (base+10) []).take 5) b.val).take 5 at e10
    simpa only [q10,row11] using e10
  obtain ⟨c,ca,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 5 (by decide) hw 5 (by decide)
  have q12 : (rows.getD (base+12) []).take 5=row12 P a b c := by
    change (rows.getD (base+12) []).take 5=
      (step 11 ((rows.getD (base+11) []).take 5) c.val).take 5 at e11
    simpa only [q11,row12] using e11
  obtain ⟨d,da,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 5 (by decide) hw 4 (by decide)
  have q13 : (rows.getD (base+13) []).take 4=row13 P a b c d := by
    change (rows.getD (base+13) []).take 4=
      (step 12 ((rows.getD (base+12) []).take 5) d.val).take 4 at e12
    simpa only [q12,row13] using e12
  obtain ⟨e,ea,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 4 (by decide) hw4 4 (by decide)
  have q14 : (rows.getD (base+14) []).take 4=row14 P a b c d e := by
    change (rows.getD (base+14) []).take 4=
      (step 13 ((rows.getD (base+13) []).take 4) e.val).take 4 at e13
    simpa only [q13,row14] using e13
  obtain ⟨f,fa,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 4 (by decide) hw4 4 (by decide)
  have q15 : (rows.getD (base+15) []).take 4=row15 P a b c d e f := by
    change (rows.getD (base+15) []).take 4=
      (step 14 ((rows.getD (base+14) []).take 4) f.val).take 4 at e14
    simpa only [q14,row15] using e14
  obtain ⟨g,ga,_e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 4 (by decide) hw4 4 (by decide)
  have val9_0 : (rows.getD (base+9) []).getD 3 0=9 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) hentry
    dsimp only at h
    rw [take_getD _ 5 3 (by decide)] at h
    exact h
  have val9_1 : (rows.getD (base+9) []).getD 4 0=p := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) hentry
    dsimp only at h
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len9 := (caps_head_data width rows hc (base+9) (by omega)).source_length
  have acut : highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=a.val := aa.symm
  have gate9 := two_cuts (rows.getD (base+9) []) (scalarCarry (base+9)) 3 a.val 1
    (by rw [len9]; omega) acut cut9
  rw [val9_0,val9_1] at gate9
  have val11_0 : (rows.getD (base+11) []).getD 3 0=(row11 P a b).getD 3 0 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q11
    dsimp only at h
    rw [take_getD _ 5 3 (by decide)] at h
    exact h
  have val11_1 : (rows.getD (base+11) []).getD 4 0=(row11 P a b).getD 4 0 := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) q11
    dsimp only at h
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len11 := (caps_head_data width rows hc (base+11) (by omega)).source_length
  have ccut : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 5=c.val := ca.symm
  have gate11 := two_cuts (rows.getD (base+11) []) (scalarCarry (base+11)) 3 c.val 0
    (by rw [len11]; omega) ccut cut11
  rw [val11_0,val11_1] at gate11
  have val13_0 : (rows.getD (base+13) []).getD 2 0=(row13 P a b c d).getD 2 0 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) q13
    dsimp only at h
    rw [take_getD _ 4 2 (by decide)] at h
    exact h
  have val13_1 : (rows.getD (base+13) []).getD 3 0=(row13 P a b c d).getD 3 0 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q13
    dsimp only at h
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len13 := (caps_head_data width rows hc (base+13) (by omega)).source_length
  have ecut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=e.val := ea.symm
  have gate13 := two_cuts (rows.getD (base+13) []) (scalarCarry (base+13)) 2 e.val 0
    (by rw [len13]; omega) ecut cut13
  rw [val13_0,val13_1] at gate13
  have val15_0 : (rows.getD (base+15) []).getD 2 0=(row15 P a b c d e f).getD 2 0 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) q15
    dsimp only at h
    rw [take_getD _ 4 2 (by decide)] at h
    exact h
  have val15_1 : (rows.getD (base+15) []).getD 3 0=(row15 P a b c d e f).getD 3 0 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q15
    dsimp only at h
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len15 := (caps_head_data width rows hc (base+15) (by omega)).source_length
  have gcut : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 4=g.val := ga.symm
  have gate15 := two_cuts (rows.getD (base+15) []) (scalarCarry (base+15)) 2 g.val 1
    (by rw [len15]; omega) gcut cut15
  rw [val15_0,val15_1] at gate15
  have p12 : P=(12 : Fin 19) := Fin.ext hp
  have cert : SmallGate P a b c d e f g := by
    simpa only [p12] using twelve_certificate a b c d e f g
  exact cert gate9 gate11 gate13 gate15

theorem caps_phase9_512149_up_to_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=9 ∨ p=10 ∨ p=11 ∨ p=12)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,9,p]) : False := by
  rcases hp with h | h | h | h
  · exact caps_phase9_512149_small_fifth_excluded
      width rows hc base hb hw p (Or.inl h) hentry
  · exact caps_phase9_512149_small_fifth_excluded
      width rows hc base hb hw p (Or.inr (Or.inl h)) hentry
  · exact caps_phase9_512149_small_fifth_excluded
      width rows hc base hb hw p (Or.inr (Or.inr h)) hentry
  · exact caps_phase9_512149_fifth_twelve_excluded width rows hc base hb hw p h hentry

#print axioms caps_phase9_512149_fifth_twelve_excluded
#print axioms caps_phase9_512149_up_to_twelve_excluded
end W20ScalarT240.Terminal9FourNineTwelve
