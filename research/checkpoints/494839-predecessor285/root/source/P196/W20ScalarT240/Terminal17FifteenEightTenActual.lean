import P196.W20ScalarT240.Terminal17FifteenEightTenAlgebra
import P196.W20ScalarT240.Terminal17FifteenEightNineActual

namespace W20ScalarT240.Terminal17FifteenEightTen
open ColumnNormalization ExceptionalPrefix Terminal76Boundary ActualPrefixForward Terminal17FifteenEightNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤24) : base+t<240 := by omega

private theorem width_bounds (width : Nat) (hw : 7≤width) :
    6≤width ∧ 6<width ∧ 5<width := by omega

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

theorem caps_phase21_ten_five_cut_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q21 : (rows.getD (base+21) []).take 6=[9,5,13,8,10,5])
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1) :
    False := by
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 6 := aa
  have q22 : (rows.getD (base+22) []).take 6=next22 a := by
    change (rows.getD (base+22) []).take 6=
      (step 21 ((rows.getD (base+21) []).take 6) a.val).take 6 at e21
    simpa only [q21,next22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 6 := ba
  have q23 : (rows.getD (base+23) []).take 6=next23 a b := by
    change (rows.getD (base+23) []).take 6=
      (step 22 ((rows.getD (base+22) []).take 6) b.val).take 6 at e22
    simpa only [q22,next23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 6 := ca
  have q24 : (rows.getD (base+24) []).take 6=next24 a b c := by
    change (rows.getD (base+24) []).take 6=
      (step 23 ((rows.getD (base+23) []).take 6) c.val).take 6 at e23
    simpa only [q23,next24] using e23
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc _ (phase_lt base 24 hb (by decide)))
  let dbit := highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6
  have db : dbit≤1 := ports24.2.2.2.2.1 6
  let d : Fin 2 := ⟨dbit,Nat.lt_succ_of_le db⟩
  have dcut : d.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 6 := rfl
  have lt5 : 5<width := Nat.lt_of_lt_of_le (by decide : 5<6) hw
  have value24 : (rows.getD (base+24) []).getD 5 0=(next24 a b c).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q24
  have recurrence := highCarryAt_eq (rows.getD (base+24) [])
    (scalarCarry (base+24)) 5 (by rw [ports24.1]; exact lt5)
  rw [value24,←dcut] at recurrence
  have zero : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=0 :=
    recurrence.trans (fifth_ten_sixth_five_cut_zero a b c d)
  exact (by decide : (0 : Nat)≠1) (zero.symm.trans cut24)

structure SeventhProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d e : Fin 2) : Prop where
  yval : y.val=(rows.getD (base+17) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6
  q17 : (rows.getD (base+17) []).take 7=[10,7,8,11,15,18,y.val]
  q18 : (rows.getD (base+18) []).take 7=seven18 y a
  q19 : (rows.getD (base+19) []).take 7=seven19 y a b
  q20 : (rows.getD (base+20) []).take 7=seven20 y a b c
  q21 : (rows.getD (base+21) []).take 6=six21 y a b c d
  gate17 : (y.val+a.val)/10=1
  gate19 : ((seven19 y a b).getD 6 0+c.val)/10=1
  gate21 : ((six21 y a b c d).getD 5 0+e.val)/10=0
  not_five : (rows.getD (base+21) []).getD 5 0≠5
  selection : SeventhPairs y.val a.val

theorem caps_phase17_eighteen_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17six : (rows.getD (base+17) []).take 6=[10,7,8,11,15,18])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (q21five : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1) :
    ∃ y : Fin 19, ∃ a b c d e : Fin 2, SeventhProfile rows base y a b c d e := by
  obtain ⟨hw6,lt6,lt5⟩ := width_bounds width hw
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc _ (phase_lt base 17 hb (by decide)))
  let y0 := (rows.getD (base+17) []).getD 6 0
  have q17seven0 : (rows.getD (base+17) []).take 7=[10,7,8,11,15,18,y0] := by
    calc
      _ = (rows.getD (base+17) []).take 6 ++ [y0] :=
        take_succ_getD _ 6 (by rw [ports17.1]; exact lt6)
      _ = [10,7,8,11,15,18,y0] :=
        congrArg (fun q : List Nat => q ++ [y0]) q17six
  have yb : y0≤18 :=
    ports17.2.2.1 y0 (List.mem_of_mem_take (by rw [q17seven0]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have yval : y.val=(rows.getD (base+17) []).getD 6 0 := rfl
  have q17seven : (rows.getD (base+17) []).take 7=[10,7,8,11,15,18,y.val] :=
    q17seven0
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 7 := aa
  have q18 : (rows.getD (base+18) []).take 7=seven18 y a := by
    change (rows.getD (base+18) []).take 7=
      (step 17 ((rows.getD (base+17) []).take 7) a.val).take 7 at e17
    simpa only [q17seven,seven18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 7 := ba
  have q19 : (rows.getD (base+19) []).take 7=seven19 y a b := by
    change (rows.getD (base+19) []).take 7=
      (step 18 ((rows.getD (base+18) []).take 7) b.val).take 7 at e18
    simpa only [q18,seven19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 7 := ca
  have q20 : (rows.getD (base+20) []).take 7=seven20 y a b c := by
    change (rows.getD (base+20) []).take 7=
      (step 19 ((rows.getD (base+19) []).take 7) c.val).take 7 at e19
    simpa only [q19,seven20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 7 := da
  have q21 : (rows.getD (base+21) []).take 6=six21 y a b c d := by
    change (rows.getD (base+21) []).take 6=
      (step 20 ((rows.getD (base+20) []).take 7) d.val).take 6 at e20
    simpa only [q20,six21] using e20
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  let ebit := highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6
  have eb : ebit≤1 := ports21.2.2.2.2.1 6
  let e : Fin 2 := ⟨ebit,Nat.lt_succ_of_le eb⟩
  have ecut : e.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 6 := rfl
  have rec17 := highCarryAt_eq (rows.getD (base+17) [])
    (scalarCarry (base+17)) 6 (by rw [ports17.1]; exact lt6)
  rw [←yval,←acut] at rec17
  have gate17 : (y.val+a.val)/10=1 := rec17.symm.trans cut17
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc _ (phase_lt base 19 hb (by decide)))
  have value19 : (rows.getD (base+19) []).getD 6 0=(seven19 y a b).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q19
  have rec19 := highCarryAt_eq (rows.getD (base+19) [])
    (scalarCarry (base+19)) 6 (by rw [ports19.1]; exact lt6)
  rw [value19,←ccut] at rec19
  have gate19 : ((seven19 y a b).getD 6 0+c.val)/10=1 := rec19.symm.trans cut19
  have value21 : (rows.getD (base+21) []).getD 5 0=(six21 y a b c d).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q21
  have rec21 := highCarryAt_eq (rows.getD (base+21) [])
    (scalarCarry (base+21)) 5 (by rw [ports21.1]; exact lt5)
  rw [value21,←ecut] at rec21
  have gate21 : ((six21 y a b c d).getD 5 0+e.val)/10=0 := rec21.symm.trans cut21
  have not_five : (rows.getD (base+21) []).getD 5 0≠5 := by
    intro five
    have literal : (rows.getD (base+21) []).take 6=[9,5,13,8,10,5] := by
      calc
        _ = (rows.getD (base+21) []).take 5 ++ [(rows.getD (base+21) []).getD 5 0] :=
          take_succ_getD _ 5 (by rw [ports21.1]; exact lt5)
        _ = [9,5,13,8,10,5] := by rw [q21five,five]; rfl
    exact caps_phase21_ten_five_cut_one_excluded width rows hc base hb hw6 literal cut24
  have scalar_not_five : (six21 y a b c d).getD 5 0≠5 :=
    fun h => not_five (value21.trans h)
  have selected := seventh_certificate y a b c d e gate17 gate19 gate21 scalar_not_five
  refine ⟨y,a,b,c,d,e,?_⟩
  exact {
    yval := yval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q17 := q17seven
    q18 := q18
    q19 := q19
    q20 := q20
    q21 := q21
    gate17 := gate17
    gate19 := gate19
    gate21 := gate21
    not_five := not_five
    selection := selected }

theorem caps_low11_high13_fifteen_eight_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    ∃ x t : Fin 19, ∃ A B C D E F G H : Fin 2,
      Terminal17FifteenFuture.ActualProfile rows base 2 x t A B C D E F G H ∧
      Terminal17FifteenOuter.TwoRefinement rows base x t A C E F G H ∧
      C.val=1 ∧ t.val=10 ∧ E.val=0 ∧
      ∃ y : Fin 19, ∃ a b c d e : Fin 2, SeventhProfile rows base y a b c d e := by
  obtain ⟨x,t,A,B,C,D,E,F,G,H,p,q,c1,t10,e0⟩ :=
    caps_low11_high13_fifteen_eight_profile width rows hc base hb k11 hentry h13one hv v21
  have row17 : (rows.getD (base+17) []).take 6=[10,7,8,11,15,18] := by
    have row := p.original.q17six
    change (rows.getD (base+17) []).take 6=[10,7,8,11,15,x.val] at row
    rw [q.sixth] at row
    exact row
  have row21 : (rows.getD (base+21) []).take 5=[9,5,13,8,10] := by
    have row := p.q21
    change (rows.getD (base+21) []).take 5=[9,5,13,8,t.val] at row
    rw [t10] at row
    exact row
  obtain ⟨y,a,b,c,d,e,selected⟩ := caps_phase17_eighteen_seventh_profile
    width rows hc base hb
    (Terminal11LowWidthExtension.caps_low11_high13_width_seven
      width rows hc base hb k11 hentry h13one)
    row17 (p.original.acut.symm.trans q.source_carry)
    (p.original.ccut.symm.trans c1) (p.original.ecut.symm.trans e0)
    row21 (p.hcut.symm.trans q.last24)
  exact ⟨x,t,A,B,C,D,E,F,G,H,p,q,c1,t10,e0,y,a,b,c,d,e,selected⟩

theorem caps_low11_high13_fifteen_eight_seventh_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    SeventhPairs ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7) := by
  obtain ⟨x,t,A,B,C,D,E,F,G,H,p,q,c1,t10,e0,y,a,b,c,d,e,selected⟩ :=
    caps_low11_high13_fifteen_eight_seventh_profile width rows hc base hb k11 hentry h13one hv v21
  simpa only [selected.yval,selected.acut] using selected.selection

theorem caps_low11_high13_fifteen_eight_seventh_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    10≤(rows.getD (base+17) []).getD 6 0 := by
  exact seventh_lower _ _ (caps_low11_high13_fifteen_eight_seventh_pairs
    width rows hc base hb k11 hentry h13one hv v21)

theorem caps_low11_high13_fifteen_eight_seventh_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8)
    (y14 : (rows.getD (base+17) []).getD 6 0=14) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1 := by
  exact seventh_fourteen_carry _ _ (caps_low11_high13_fifteen_eight_seventh_pairs
    width rows hc base hb k11 hentry h13one hv v21) y14

theorem caps_low11_high13_fifteen_eight_sixth_not_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    (rows.getD (base+21) []).getD 5 0≠5 := by
  obtain ⟨x,t,A,B,C,D,E,F,G,H,p,q,c1,t10,e0,y,a,b,c,d,e,selected⟩ :=
    caps_low11_high13_fifteen_eight_seventh_profile width rows hc base hb k11 hentry h13one hv v21
  exact selected.not_five

#print axioms caps_phase21_ten_five_cut_one_excluded
#print axioms caps_phase17_eighteen_seventh_profile
#print axioms caps_low11_high13_fifteen_eight_seventh_profile
#print axioms caps_low11_high13_fifteen_eight_seventh_pairs
#print axioms caps_low11_high13_fifteen_eight_seventh_lower
#print axioms caps_low11_high13_fifteen_eight_seventh_fourteen
#print axioms caps_low11_high13_fifteen_eight_sixth_not_five
end W20ScalarT240.Terminal17FifteenEightTen
