import P196.W20ScalarT240.Terminal5TwelveFourteenSmallAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineSixthActual
import P196.W20ScalarT240.Terminal9FourThirteenActual

namespace W20ScalarT240.Terminal5TwelveFourteenSmall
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

theorem caps_phase5_71039_twelve_fourteen_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (n m : Nat) (hcase : Cases n m)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,n,m]) : False := by
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have entry4 : (rows.getD (base+5) []).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  obtain ⟨cut5,cut6,cut7,cut9,_rest⟩ :=
    Terminal5ThreeNineForcedProfile.caps_phase5_71039_forced_profile
      width rows hc base hb hw4 entry4
  let N : Fin 19 := ⟨n,by rcases hcase with h | h <;> omega⟩
  let M : Fin 19 := ⟨m,by rcases hcase with h | h <;> omega⟩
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
  have val5_0 : (rows.getD (base+5) []).getD 4 0=n := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) hentry
    dsimp only at h
    rw [take_getD _ 6 4 (by decide)] at h
    exact h
  have val5_1 : (rows.getD (base+5) []).getD 5 0=m := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) hentry
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len5 := (caps_head_data width rows hc (base+5) (by omega)).source_length
  have acut : highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 6=a.val := aa.symm
  have gate5 := two_cuts (rows.getD (base+5) []) (scalarCarry (base+5)) 4 a.val 1
    (by rw [len5]; omega) acut cut5
  rw [val5_0,val5_1] at gate5
  have val6_0 : (rows.getD (base+6) []).getD 4 0=(row6 N M a).getD 4 0 := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) q6
    dsimp only at h
    rw [take_getD _ 6 4 (by decide)] at h
    exact h
  have val6_1 : (rows.getD (base+6) []).getD 5 0=(row6 N M a).getD 5 0 := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) q6
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len6 := (caps_head_data width rows hc (base+6) (by omega)).source_length
  have bcut : highCarryAt (rows.getD (base+6) []) (scalarCarry (base+6)) 6=b.val := ba.symm
  have gate6 := two_cuts (rows.getD (base+6) []) (scalarCarry (base+6)) 4 b.val 0
    (by rw [len6]; omega) bcut cut6
  rw [val6_0,val6_1] at gate6
  have val7_0 : (rows.getD (base+7) []).getD 4 0=(row7 N M a b).getD 4 0 := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) q7
    dsimp only at h
    rw [take_getD _ 6 4 (by decide)] at h
    exact h
  have val7_1 : (rows.getD (base+7) []).getD 5 0=(row7 N M a b).getD 5 0 := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) q7
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len7 := (caps_head_data width rows hc (base+7) (by omega)).source_length
  have ccut : highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 6=c.val := ca.symm
  have gate7 := two_cuts (rows.getD (base+7) []) (scalarCarry (base+7)) 4 c.val 1
    (by rw [len7]; omega) ccut cut7
  rw [val7_0,val7_1] at gate7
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
  have image := image_certificate N M a b c d e hcase gate5 gate6 gate7 gate9
  have q94 : (rows.getD (base+9) []).take 4=[5,12,14,13] := by
    have h := congrArg (fun q : List Nat => q.take 4) q9
    simpa only [List.take_take] using h.trans image
  exact Terminal9FourThirteen.caps_phase9_5121413_excluded width rows hc base hb hw4 q94

theorem caps_phase5_7103912_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,12,m]) :
    m=2 ∨ m=3 ∨ m=4 ∨ (6≤m ∧ m≤9) := by
  have upper := (Terminal5ThreeNineSixth.caps_phase5_71039_sixth_profile
    width rows hc base hb hw 12 m hentry).2.2.2.1 rfl
  apply Classical.byContradiction
  intro h
  have hm : m=0 ∨ m=1 ∨ m=5 := by omega
  exact caps_phase5_71039_twelve_fourteen_small_excluded
    width rows hc base hb hw 12 m (Or.inl ⟨rfl,hm⟩) hentry

theorem caps_phase5_7103914_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,14,m]) :
    m=0 ∨ m=4 ∨ (9≤m ∧ m≤14) := by
  have upper := (Terminal5ThreeNineSixth.caps_phase5_71039_sixth_profile
    width rows hc base hb hw 14 m hentry).2.2.2.2.2 rfl
  apply Classical.byContradiction
  intro h
  have hm : m=1 ∨ m=2 ∨ m=3 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  exact caps_phase5_71039_twelve_fourteen_small_excluded
    width rows hc base hb hw 14 m (Or.inr ⟨rfl,hm⟩) hentry

#print axioms caps_phase5_71039_twelve_fourteen_small_excluded
#print axioms caps_phase5_7103912_sixth_profile
#print axioms caps_phase5_7103914_sixth_profile
end W20ScalarT240.Terminal5TwelveFourteenSmall
