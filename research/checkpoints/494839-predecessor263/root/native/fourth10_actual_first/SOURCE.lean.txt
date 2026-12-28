import P196.W20ScalarT240.Terminal9FourTenProfileAlgebra
import P196.W20ScalarT240.Terminal9FourFourteenClosed
import P196.W20ScalarT240.Terminal9TwelveThirdProfile

namespace W20ScalarT240.Terminal9FourTenProfile
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
      intro hq i
      cases i with
      | zero => exact hq x (by simp)
      | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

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



/-- Actual SAME-row result; phase17 Selection is derived internally. -/
theorem caps_phase9_5121410_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,10,p])
    : TenResult p (highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5) := by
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
  obtain ⟨_n6,_cut11,cut13,cut15,_q12,_q13,_q14,_q15,_q16,q17head⟩ :=
    Terminal11SevenFuture.caps_phase11_17_third_six width rows hc base hb hw3
      6 (by decide) q11six
  have h17 := Terminal9FourFourteenClosed.caps_phase17_selection_of_head
    width rows hc base hb (by omega) q17head
  have edge9 := actual_edge width rows hc (base+9) (by omega)
  obtain ⟨_len9,_len10,bound9,_ports⟩ := edge_ports width (base+9)
    (rows.getD (base+9) []) (rows.getD ((base+9+1)%240) []) edge9
  have pbound : p≤18 := by
    have h := getD_bound (rows.getD (base+9) []) bound9 4
    have v := congrArg (fun q : List Nat => q.getD 4 0) hentry
    dsimp only at v
    rw [take_getD _ 5 4 (by decide)] at v
    rw [v] at h
    exact h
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
  obtain ⟨g,ga,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 4 (by decide) hw4 4 (by decide)
  have q16 : (rows.getD (base+16) []).take 4=row16 P a b c d e f g := by
    change (rows.getD (base+16) []).take 4=
      (step 15 ((rows.getD (base+15) []).take 4) g.val).take 4 at e15
    simpa only [q15,row16] using e15
  obtain ⟨h,ha,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 4 (by decide) hw4 3 (by decide)
  have q17 : (rows.getD (base+17) []).take 3=row17 P a b c d e f g h := by
    change (rows.getD (base+17) []).take 3=
      (step 16 ((rows.getD (base+16) []).take 4) h.val).take 3 at e16
    simpa only [q16,row17] using e16
  obtain ⟨i,ia,_e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 3 (by decide) hw3 3 (by decide)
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
  have val17_1 : (rows.getD (base+17) []).getD 1 0=(row17 P a b c d e f g h).getD 1 0 := by
    have hq := congrArg (fun q : List Nat => q.getD 1 0) q17
    dsimp only at hq
    rw [take_getD _ 3 1 (by decide)] at hq
    exact hq
  have val17_2 : (rows.getD (base+17) []).getD 2 0=(row17 P a b c d e f g h).getD 2 0 := by
    have hq := congrArg (fun q : List Nat => q.getD 2 0) q17
    dsimp only at hq
    rw [take_getD _ 3 2 (by decide)] at hq
    exact hq
  have len17 := (caps_head_data width rows hc (base+17) (by omega)).source_length
  have icut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=i.val := ia.symm
  have carry17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 2
    (by rw [len17]; omega)
  rw [icut,val17_2] at carry17
  have selected : Terminal9FourFourteenSmall.Selection ((row17 P a b c d e f g h).getD 1 0)
      (((row17 P a b c d e f g h).getD 2 0+i.val)/10) := by
    rw [←val17_1,←carry17]
    exact h17
  have result := ten_certificate P a b c d e f g h i gate11 gate13 gate15 selected
  change TenResult p a.val at result
  simpa only [aa] using result

#print axioms caps_phase9_5121410_fifth_profile
end W20ScalarT240.Terminal9FourTenProfile
