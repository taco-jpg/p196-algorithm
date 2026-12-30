import P196.W20ScalarT240.Terminal17HighSixthAlgebra
import P196.W20ScalarT240.Terminal17ElevenHighFifthActual
import P196.W20ScalarT240.Terminal21ThirteenLowFourthCut22

/-! Actual sixth-column adapter. Every suffix bit belongs to its displayed
row of the original capsB sequence. The five gates are derived internally.
No diagnostic, shortened trajectory, or interchangeable suffix inlet is used. -/
namespace W20ScalarT240.Terminal17HighSixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤22) : base+phase<240 := by
  omega

private theorem width_bounds (width : Nat) (hw : 6≤width) :
    5≤width ∧ 4≤width ∧ 5<width ∧ 4<width := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem source_fifth_choice (v : Nat)
    (hv : Terminal13TwelveConditional.FiveValues v) :
    ∃ j : Fin 5, sourceFifth j=v := by
  rcases hv with h | h | h | h | h
  · refine ⟨0,?_⟩
    change 10=v
    exact h.symm
  · refine ⟨1,?_⟩
    change 11=v
    exact h.symm
  · refine ⟨2,?_⟩
    change 14=v
    exact h.symm
  · refine ⟨3,?_⟩
    change 15=v
    exact h.symm
  · refine ⟨4,?_⟩
    change 16=v
    exact h.symm

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (j : Fin 5) (x : Fin 19) (a b c d e f : Fin 2) : Prop where
  jval : sourceFifth j=(rows.getD (base+17) []).getD 4 0
  xval : x.val=(rows.getD (base+17) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5
  fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5
  q17six : (rows.getD (base+17) []).take 6=[10,7,8,11,sourceFifth j,x.val]
  q18 : (rows.getD (base+18) []).take 6=row18 j x a
  q19 : (rows.getD (base+19) []).take 6=row19 j x a b
  q20 : (rows.getD (base+20) []).take 6=row20 j x a b c
  q21 : (rows.getD (base+21) []).take 5=row21 j x a b c d
  q22 : (rows.getD (base+22) []).take 5=row22 j x a b c d e
  inner17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=
    (x.val+a.val)/10
  inner19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=
    ((row19 j x a b).getD 5 0+c.val)/10
  inner21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
    ((row21 j x a b c d).getD 4 0+e.val)/10
  inner22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4=
    ((row22 j x a b c d e).getD 4 0+f.val)/10
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4=0
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0
  gate17 : (sourceFifth j+(x.val+a.val)/10)/10=1
  gate19 : ((row19 j x a b).getD 4 0+((row19 j x a b).getD 5 0+c.val)/10)/10=0
  gate21prefix : (row21 j x a b c d).take 3=[9,5,13]
  gate21cover : Terminal21ThirteenLowFourth.FourthCover
    ((row21 j x a b c d).getD 3 0) (((row21 j x a b c d).getD 4 0+e.val)/10)
  gate22 : ((row21 j x a b c d).getD 3 0=4 ∨
    (row21 j x a b c d).getD 3 0=9) →
      ((row22 j x a b c d e).getD 4 0+f.val)/10=0
  cover : SixthCover (sourceFifth j) x.val a.val

theorem caps_low11_high13_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ∃ j : Fin 5, ∃ x : Fin 19, ∃ a b c d e f : Fin 2,
      ActualProfile rows base j x a b c d e f := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨hw5,hw4,lt5,lt4⟩ := width_bounds width hw6
  have future := Terminal13HighForcedFuture.caps_low11_high13_forced_future
    width rows hc base hb k11 hentry h13one
  have five := Terminal17ElevenHighFifth.caps_low11_high13_fifth_cover
    width rows hc base hb k11 hentry h13one
  obtain ⟨j,jval⟩ := source_fifth_choice _ five
  obtain ⟨u,y,a0,b0,c0,d0,e0,f0,p⟩ :=
    Terminal13TwelveSixth.caps_high13_sixth_seventh_profile
      width rows hc base hb k11 hentry h13one
  have value17 : (rows.getD (base+17) []).getD 4 0=
      Terminal13TwelveSixth.fifth17 u.val a0.val b0.val c0.val d0.val :=
    take_value _ _ 5 4 (by decide) p.q17five
  have q17five : (rows.getD (base+17) []).take 5=[10,7,8,11,sourceFifth j] :=
    p.q17five.trans (congrArg (fun v : Nat => [10,7,8,11,v])
      (value17.symm.trans jval.symm))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc _ (phase_lt base 17 hb (by decide)))
  let x := (rows.getD (base+17) []).getD 5 0
  have q17six0 : (rows.getD (base+17) []).take 6=[10,7,8,11,sourceFifth j,x] := by
    calc
      _ = (rows.getD (base+17) []).take 5 ++ [x] :=
        take_succ_getD _ 5 (by rw [ports17.1]; exact lt5)
      _ = [10,7,8,11,sourceFifth j,x] :=
        congrArg (fun q : List Nat => q ++ [x]) q17five
  have xb : x≤18 := ports17.2.2.1 x (List.mem_of_mem_take (by rw [q17six0]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have xval : X.val=(rows.getD (base+17) []).getD 5 0 := rfl
  have q17six : (rows.getD (base+17) []).take 6=[10,7,8,11,sourceFifth j,X.val] :=
    q17six0
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw6 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 6 := aa
  have q18 : (rows.getD (base+18) []).take 6=row18 j X a := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) a.val).take 6 at e17
    simpa only [q17six,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw6 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 6 := ba
  have q19 : (rows.getD (base+19) []).take 6=row19 j X a b := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) b.val).take 6 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw6 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 6 := ca
  have q20 : (rows.getD (base+20) []).take 6=row20 j X a b c := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) c.val).take 6 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw6 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 6 := da
  have q21 : (rows.getD (base+21) []).take 5=row21 j X a b c d := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at e20
    simpa only [q20,row21] using e20
  obtain ⟨e,ea,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw5 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 5 := ea
  have q22 : (rows.getD (base+22) []).take 5=row22 j X a b c d e := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) e.val).take 5 at e21
    simpa only [q21,row22] using e21
  have ports22 := edge_ports width (base+22) _ _
    (actual_edge width rows hc _ (phase_lt base 22 hb (by decide)))
  let fbit := highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5
  have fb : fbit≤1 := ports22.2.2.2.2.1 5
  let f : Fin 2 := ⟨fbit,Nat.lt_succ_of_le fb⟩
  have fcut : f.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 5 := rfl
  have inner17 := highCarryAt_eq (rows.getD (base+17) [])
    (scalarCarry (base+17)) 5 (by rw [ports17.1]; exact lt5)
  rw [←xval,←acut] at inner17
  have outer17 := highCarryAt_eq (rows.getD (base+17) [])
    (scalarCarry (base+17)) 4 (by rw [ports17.1]; exact lt4)
  rw [←jval,inner17] at outer17
  have gate17 : (sourceFifth j+(X.val+a.val)/10)/10=1 :=
    outer17.symm.trans future.cut17
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc _ (phase_lt base 19 hb (by decide)))
  have value19four : (rows.getD (base+19) []).getD 4 0=(row19 j X a b).getD 4 0 :=
    take_value _ _ 6 4 (by decide) q19
  have value19five : (rows.getD (base+19) []).getD 5 0=(row19 j X a b).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q19
  have inner19 := highCarryAt_eq (rows.getD (base+19) [])
    (scalarCarry (base+19)) 5 (by rw [ports19.1]; exact lt5)
  rw [value19five,←ccut] at inner19
  have outer19 := highCarryAt_eq (rows.getD (base+19) [])
    (scalarCarry (base+19)) 4 (by rw [ports19.1]; exact lt4)
  rw [value19four,inner19] at outer19
  have gate19 : ((row19 j X a b).getD 4 0+
      ((row19 j X a b).getD 5 0+c.val)/10)/10=0 :=
    outer19.symm.trans future.cut19
  have q21three : (rows.getD (base+21) []).take 3=
      (row21 j X a b c d).take 3 := by
    have cropped : ((rows.getD (base+21) []).take 5).take 3=
        (row21 j X a b c d).take 3 :=
      congrArg (fun q : List Nat => q.take 3) q21
    simpa only [List.take_take] using cropped
  have gate21prefix : (row21 j X a b c d).take 3=[9,5,13] :=
    q21three.symm.trans future.q21
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  have value21three : (rows.getD (base+21) []).getD 3 0=
      (row21 j X a b c d).getD 3 0 :=
    take_value _ _ 5 3 (by decide) q21
  have value21four : (rows.getD (base+21) []).getD 4 0=
      (row21 j X a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q21
  have inner21 := highCarryAt_eq (rows.getD (base+21) [])
    (scalarCarry (base+21)) 4 (by rw [ports21.1]; exact lt4)
  rw [value21four,←ecut] at inner21
  have gate21cover := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_cover
    width rows hc base hb hw4 future.q21 future.cut21
  rw [value21three,inner21] at gate21cover
  have value22four : (rows.getD (base+22) []).getD 4 0=
      (row22 j X a b c d e).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q22
  have inner22 := highCarryAt_eq (rows.getD (base+22) [])
    (scalarCarry (base+22)) 4 (by rw [ports22.1]; exact lt4)
  rw [value22four,←fcut] at inner22
  have gate22 : ((row21 j X a b c d).getD 3 0=4 ∨
      (row21 j X a b c d).getD 3 0=9) →
        ((row22 j X a b c d e).getD 4 0+f.val)/10=0 := by
    intro hv
    have hvactual : (rows.getD (base+21) []).getD 3 0=4 ∨
        (rows.getD (base+21) []).getD 3 0=9 := by
      simpa only [value21three] using hv
    have hz := Terminal21ThirteenLowFourth.caps_low11_high13_cut22_zero_of_four_or_nine
      width rows hc base hb k11 hentry h13one hvactual
    exact inner22.symm.trans hz
  have checked := certificate j X a b c d e f
    gate17 gate19 gate21prefix gate21cover gate22
  refine ⟨j,X,a,b,c,d,e,f,?_⟩
  exact {
    jval := jval
    xval := xval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    q17six := q17six
    q18 := q18
    q19 := q19
    q20 := q20
    q21 := q21
    q22 := q22
    inner17 := inner17
    inner19 := inner19
    inner21 := inner21
    inner22 := inner22
    cut17 := future.cut17
    cut19 := future.cut19
    cut21 := future.cut21
    gate17 := gate17
    gate19 := gate19
    gate21prefix := gate21prefix
    gate21cover := gate21cover
    gate22 := gate22
    cover := checked
  }

theorem caps_low11_high13_sixth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    SixthCover ((rows.getD (base+17) []).getD 4 0)
      ((rows.getD (base+17) []).getD 5 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6) := by
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ :=
    caps_low11_high13_sixth_profile width rows hc base hb k11 hentry h13one
  simpa only [p.jval,p.xval,p.acut] using p.cover

theorem caps_low11_high13_sixteen_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=16) :
    ((rows.getD (base+17) []).getD 5 0=0 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) ∨
    ((rows.getD (base+17) []).getD 5 0=5 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0) := by
  have h := caps_low11_high13_sixth_cover width rows hc base hb k11 hentry h13one
  rw [hv] at h
  exact cover_sixteen _ _ h

theorem caps_low11_high13_fourteen_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=14) :
    ((rows.getD (base+17) []).getD 5 0=13 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) ∨
    ((rows.getD (base+17) []).getD 5 0=18 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0) ∨
    ((rows.getD (base+17) []).getD 5 0=18 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) := by
  have h := caps_low11_high13_sixth_cover width rows hc base hb k11 hentry h13one
  rw [hv] at h
  exact cover_fourteen _ _ h

#print axioms caps_low11_high13_sixth_profile
#print axioms caps_low11_high13_sixth_cover
#print axioms caps_low11_high13_sixteen_sixth
#print axioms caps_low11_high13_fourteen_sixth
end W20ScalarT240.Terminal17HighSixth
