import P196.W20ScalarT240.Terminal21EightTenTailAlgebra
import P196.W20ScalarT240.Terminal17FifteenEightTenActual

namespace W20ScalarT240.Terminal21EightTenTail
open ColumnNormalization ExceptionalPrefix Terminal76Boundary ActualPrefixForward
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
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤28) : base+t<240 := by omega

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

private theorem above_five (n : Nat) (lower : 5≤n) (ne : n≠5) : 6≤n := by omega

structure FifthActualProfile (rows : List (List Nat)) (base : Nat)
    (q : Fin 19) (a b c d : Fin 2) : Prop where
  original : Terminal25TenFull.ActualProfile rows base
  qval : q.val=(rows.getD (base+25) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5
  q25 : (rows.getD (base+25) []).take 5=[8,12,10,1,q.val]
  q26 : (rows.getD (base+26) []).take 5=five26 q a
  q27 : (rows.getD (base+27) []).take 5=five27 q a b
  q28 : (rows.getD (base+28) []).take 5=five28 q a b c
  q29 : (rows.getD (base+29) []).take 4=four29 q a b c d
  gate25 : (q.val+a.val)/10=0
  gate27 : ((five27 q a b).getD 4 0+c.val)/10=0
  pairs : FifthPairs q.val a.val
  values : FifthValues q.val
  zero_return : q.val=0 →
    14≤(rows.getD (base+29) []).getD 3 0 ∧
      (rows.getD (base+29) []).getD 3 0≤18

theorem caps_phase25_ten_one_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    («prefix» : (rows.getD (base+25) []).take 4=[8,12,10,1]) :
    ∃ q : Fin 19, ∃ a b c d : Fin 2, FifthActualProfile rows base q a b c d := by
  have hv : (rows.getD (base+25) []).getD 2 0=10 :=
    take_value _ _ 4 2 (by decide) «prefix»
  have original := Terminal25TenFull.caps_phase25_ten_full_profile width rows hc base hb hv
  have fourth : (rows.getD (base+25) []).getD 3 0=1 :=
    take_value _ _ 4 3 (by decide) «prefix»
  obtain ⟨cut25,cut27,_q26four,_q27four,_q28four,_q29three⟩ :=
    Terminal17FifteenOuter.ten_one_future _ _ _ _ _ _ _ _ original fourth
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc _ (phase_lt base 25 hb (by decide)))
  have lt4 : 4<width := Nat.lt_of_lt_of_le (by decide : 4<5) hw
  let q0 := (rows.getD (base+25) []).getD 4 0
  have q25five0 : (rows.getD (base+25) []).take 5=[8,12,10,1,q0] := by
    calc
      _ = (rows.getD (base+25) []).take 4 ++ [q0] :=
        take_succ_getD _ 4 (by rw [ports25.1]; exact lt4)
      _ = [8,12,10,1,q0] := congrArg (fun s : List Nat => s ++ [q0]) «prefix»
  have qb : q0≤18 := ports25.2.2.1 q0
    (List.mem_of_mem_take (by rw [q25five0]; simp))
  let q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  have qval : q.val=(rows.getD (base+25) []).getD 4 0 := rfl
  have q25 : (rows.getD (base+25) []).take 5=[8,12,10,1,q.val] := q25five0
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5 := aa
  have q26 : (rows.getD (base+26) []).take 5=five26 q a := by
    change (rows.getD (base+26) []).take 5=
      (step 25 ((rows.getD (base+25) []).take 5) a.val).take 5 at e25
    simpa only [q25,five26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5 := ba
  have q27 : (rows.getD (base+27) []).take 5=five27 q a b := by
    change (rows.getD (base+27) []).take 5=
      (step 26 ((rows.getD (base+26) []).take 5) b.val).take 5 at e26
    simpa only [q26,five27] using e26
  obtain ⟨c,ca,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5 := ca
  have q28 : (rows.getD (base+28) []).take 5=five28 q a b c := by
    change (rows.getD (base+28) []).take 5=
      (step 27 ((rows.getD (base+27) []).take 5) c.val).take 5 at e27
    simpa only [q27,five28] using e27
  obtain ⟨d,da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5 := da
  have q29 : (rows.getD (base+29) []).take 4=four29 q a b c d := by
    change (rows.getD (base+29) []).take 4=
      (step 28 ((rows.getD (base+28) []).take 5) d.val).take 4 at e28
    simpa only [q28,four29] using e28
  have rec25 := highCarryAt_eq (rows.getD (base+25) [])
    (scalarCarry (base+25)) 4 (by rw [ports25.1]; exact lt4)
  rw [←qval,←acut] at rec25
  have gate25 : (q.val+a.val)/10=0 := rec25.symm.trans cut25
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc _ (phase_lt base 27 hb (by decide)))
  have value27 : (rows.getD (base+27) []).getD 4 0=(five27 q a b).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q27
  have rec27 := highCarryAt_eq (rows.getD (base+27) [])
    (scalarCarry (base+27)) 4 (by rw [ports27.1]; exact lt4)
  rw [value27,←ccut] at rec27
  have gate27 : ((five27 q a b).getD 4 0+c.val)/10=0 := rec27.symm.trans cut27
  have checked := fifth_certificate q a b c d gate25 gate27
  have value29 : (rows.getD (base+29) []).getD 3 0=(four29 q a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q29
  have zero_return : q.val=0 →
      14≤(rows.getD (base+29) []).getD 3 0 ∧
        (rows.getD (base+29) []).getD 3 0≤18 := by
    intro zero
    rw [value29]
    exact checked.2.2 zero
  refine ⟨q,a,b,c,d,?_⟩
  exact {
    original := original
    qval := qval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q25 := q25
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    gate25 := gate25
    gate27 := gate27
    pairs := checked.1
    values := checked.2.1
    zero_return := zero_return }

structure TailActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+21) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6
  q21 : (rows.getD (base+21) []).take 6=[9,5,13,8,10,z.val]
  q22 : (rows.getD (base+22) []).take 6=six22 z a
  q23 : (rows.getD (base+23) []).take 6=six23 z a b
  q24 : (rows.getD (base+24) []).take 6=six24 z a b c
  q25 : (rows.getD (base+25) []).take 5=five25 z a b c d
  gate21 : (z.val+a.val)/10=0
  gate23 : ((six23 z a b).getD 5 0+c.val)/10=0
  gate24 : ((six24 z a b c).getD 5 0+d.val)/10=1
  prefix25 : (rows.getD (base+25) []).take 4=[8,12,10,1]

theorem caps_phase21_ten_tail_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    («prefix» : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, ∃ q : Fin 19, ∃ A B C D : Fin 2,
      TailActualProfile rows base z a b c d ∧
      FifthActualProfile rows base q A B C D ∧
      (6≤z.val → HighSixthCases z.val a.val b.val c.val d.val q.val) := by
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  have lt5 : 5<width := Nat.lt_of_lt_of_le (by decide : 5<6) hw
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  let z0 := (rows.getD (base+21) []).getD 5 0
  have q21six0 : (rows.getD (base+21) []).take 6=[9,5,13,8,10,z0] := by
    calc
      _ = (rows.getD (base+21) []).take 5 ++ [z0] :=
        take_succ_getD _ 5 (by rw [ports21.1]; exact lt5)
      _ = [9,5,13,8,10,z0] := congrArg (fun s : List Nat => s ++ [z0]) «prefix»
  have zb : z0≤18 := ports21.2.2.1 z0
    (List.mem_of_mem_take (by rw [q21six0]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+21) []).getD 5 0 := rfl
  have q21 : (rows.getD (base+21) []).take 6=[9,5,13,8,10,z.val] := q21six0
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 := aa
  have q22 : (rows.getD (base+22) []).take 6=six22 z a := by
    change (rows.getD (base+22) []).take 6=
      (step 21 ((rows.getD (base+21) []).take 6) a.val).take 6 at e21
    simpa only [q21,six22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6 := ba
  have q23 : (rows.getD (base+23) []).take 6=six23 z a b := by
    change (rows.getD (base+23) []).take 6=
      (step 22 ((rows.getD (base+22) []).take 6) b.val).take 6 at e22
    simpa only [q22,six23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6 := ca
  have q24 : (rows.getD (base+24) []).take 6=six24 z a b c := by
    change (rows.getD (base+24) []).take 6=
      (step 23 ((rows.getD (base+23) []).take 6) c.val).take 6 at e23
    simpa only [q23,six24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6 := da
  have q25 : (rows.getD (base+25) []).take 5=five25 z a b c d := by
    change (rows.getD (base+25) []).take 5=
      (step 24 ((rows.getD (base+24) []).take 6) d.val).take 5 at e24
    simpa only [q24,five25] using e24
  have rec21 := highCarryAt_eq (rows.getD (base+21) [])
    (scalarCarry (base+21)) 5 (by rw [ports21.1]; exact lt5)
  rw [←zval,←acut] at rec21
  have gate21 : (z.val+a.val)/10=0 := rec21.symm.trans cut21
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc _ (phase_lt base 23 hb (by decide)))
  have value23 : (rows.getD (base+23) []).getD 5 0=(six23 z a b).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q23
  have rec23 := highCarryAt_eq (rows.getD (base+23) [])
    (scalarCarry (base+23)) 5 (by rw [ports23.1]; exact lt5)
  rw [value23,←ccut] at rec23
  have gate23 : ((six23 z a b).getD 5 0+c.val)/10=0 := rec23.symm.trans cut23
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc _ (phase_lt base 24 hb (by decide)))
  have value24 : (rows.getD (base+24) []).getD 5 0=(six24 z a b c).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q24
  have rec24 := highCarryAt_eq (rows.getD (base+24) [])
    (scalarCarry (base+24)) 5 (by rw [ports24.1]; exact lt5)
  rw [value24,←dcut] at rec24
  have gate24 : ((six24 z a b c).getD 5 0+d.val)/10=1 := rec24.symm.trans cut24
  have checked := tail_certificate z a b c d gate21 gate23 gate24
  have q25four : (rows.getD (base+25) []).take 4=[8,12,10,1] := by
    have cropped : (rows.getD (base+25) []).take 4=(five25 z a b c d).take 4 := by
      simpa only [List.take_take] using congrArg (fun s : List Nat => s.take 4) q25
    exact cropped.trans checked.1
  obtain ⟨q,A,B,C,D,next⟩ :=
    caps_phase25_ten_one_fifth_profile width rows hc base hb hw5 q25four
  have scalar_q : (five25 z a b c d).getD 4 0=q.val :=
    (take_value _ _ 5 4 (by decide) q25).symm.trans next.qval.symm
  have selected : 6≤z.val → HighSixthCases z.val a.val b.val c.val d.val q.val := by
    intro lower
    have values : FifthValues ((five25 z a b c d).getD 4 0) := by
      rw [scalar_q]
      exact next.values
    rw [←scalar_q]
    exact checked.2 lower values
  refine ⟨z,a,b,c,d,q,A,B,C,D,?_,next,selected⟩
  exact {
    zval := zval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q21 := q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    gate21 := gate21
    gate23 := gate23
    gate24 := gate24
    prefix25 := q25four }

theorem caps_phase21_ten_sixth_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    («prefix» : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 ∧
    (rows.getD (base+25) []).getD 4 0=0 ∧
    14≤(rows.getD (base+29) []).getD 3 0 ∧
    (rows.getD (base+29) []).getD 3 0≤18 := by
  obtain ⟨z,a,b,c,d,q,A,B,C,D,p,r,selected⟩ :=
    caps_phase21_ten_tail_profile width rows hc base hb hw «prefix» cut21 cut23 cut24
  have zz : z.val=8 := p.zval.trans hz
  have lower : 6≤z.val := by rw [zz]; decide
  have out := eight_carry_one z.val a.val b.val c.val d.val q.val (selected lower) zz
  exact ⟨p.acut.symm.trans out.1,r.qval.symm.trans out.2,r.zero_return out.2⟩

theorem caps_phase21_ten_sixth_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    («prefix» : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=9) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0 ∧
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=1 ∧
    (rows.getD (base+25) []).getD 4 0=0 ∧
    14≤(rows.getD (base+29) []).getD 3 0 ∧
    (rows.getD (base+29) []).getD 3 0≤18 := by
  obtain ⟨z,a,b,c,d,q,A,B,C,D,p,r,selected⟩ :=
    caps_phase21_ten_tail_profile width rows hc base hb hw «prefix» cut21 cut23 cut24
  have zz : z.val=9 := p.zval.trans hz
  have lower : 6≤z.val := by rw [zz]; decide
  obtain ⟨aa,bb,cc,dd,qq⟩ :=
    nine_carry_zero z.val a.val b.val c.val d.val q.val (selected lower) zz
  exact ⟨p.acut.symm.trans aa,p.bcut.symm.trans bb,p.ccut.symm.trans cc,
    p.dcut.symm.trans dd,r.qval.symm.trans qq,r.zero_return qq⟩

def PriorEntry (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ x t : Fin 19, ∃ A B C D E F G H : Fin 2,
    Terminal17FifteenFuture.ActualProfile rows base 2 x t A B C D E F G H ∧
    Terminal17FifteenOuter.TwoRefinement rows base x t A C E F G H ∧
    C.val=1 ∧ t.val=10 ∧ E.val=0 ∧
    ∃ y : Fin 19, ∃ a b c d e : Fin 2,
      Terminal17FifteenEightTen.SeventhProfile rows base y a b c d e

def DownstreamProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ z : Fin 19, ∃ a b c d : Fin 2, ∃ q : Fin 19, ∃ A B C D : Fin 2,
    TailActualProfile rows base z a b c d ∧
    FifthActualProfile rows base q A B C D ∧
    HighSixthCases z.val a.val b.val c.val d.val q.val

theorem caps_low11_high13_fifteen_eight_downstream_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    PriorEntry rows base ∧ DownstreamProfile rows base := by
  obtain ⟨x,t,A,B,C,D,E,F,G,H,p,r,Cone,tt,Ezero,y,i,j,k,l,m,s⟩ :=
    Terminal17FifteenEightTen.caps_low11_high13_fifteen_eight_seventh_profile
      width rows hc base hb k11 hentry h13one hv v21
  have prior : PriorEntry rows base :=
    ⟨x,t,A,B,C,D,E,F,G,H,p,r,Cone,tt,Ezero,y,i,j,k,l,m,s⟩
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have «prefix» : (rows.getD (base+21) []).take 5=[9,5,13,8,10] := by
    simpa only [tt] using p.q21
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 :=
    p.original.ecut.symm.trans Ezero
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 :=
    p.gcut.symm.trans r.last23
  have cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 :=
    p.hcut.symm.trans r.last24
  have old_value : (rows.getD (base+21) []).getD 5 0=
      (Terminal17FifteenEightNine.six21 y i j k l).getD 5 0 :=
    take_value _ _ 6 5 (by decide) s.q21
  have lower_five := early_lower_certificate y i j k l s.gate17 s.gate19
  have lower : 6≤(rows.getD (base+21) []).getD 5 0 :=
    above_five _ (by rw [old_value]; exact lower_five) s.not_five
  obtain ⟨z,a,b,c,d,q,AA,BB,CC,DD,tail,next,selected⟩ :=
    caps_phase21_ten_tail_profile width rows hc base hb hw6 «prefix» cut21 cut23 cut24
  have lower_z : 6≤z.val := by rw [tail.zval]; exact lower
  exact ⟨prior,z,a,b,c,d,q,AA,BB,CC,DD,tail,next,selected lower_z⟩

theorem caps_low11_high13_fifteen_eight_eight_nine_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8)
    (last : (rows.getD (base+21) []).getD 5 0=8 ∨
      (rows.getD (base+21) []).getD 5 0=9) :
    (rows.getD (base+25) []).take 5=[8,12,10,1,0] ∧
    14≤(rows.getD (base+29) []).getD 3 0 ∧
    (rows.getD (base+29) []).getD 3 0≤18 := by
  obtain ⟨_prior,z,a,b,c,d,q,A,B,C,D,p,r,selected⟩ :=
    caps_low11_high13_fifteen_eight_downstream_profile
      width rows hc base hb k11 hentry h13one hv v21
  have qq : q.val=0 := by
    rcases last with eight | nine
    · exact (eight_carry_one _ _ _ _ _ _ selected (p.zval.trans eight)).2
    · exact (nine_carry_zero _ _ _ _ _ _ selected (p.zval.trans nine)).2.2.2.2
  refine ⟨?_,r.zero_return qq⟩
  simpa only [qq] using r.q25

#print axioms caps_phase25_ten_one_fifth_profile
#print axioms caps_phase21_ten_tail_profile
#print axioms caps_phase21_ten_sixth_eight
#print axioms caps_phase21_ten_sixth_nine
#print axioms caps_low11_high13_fifteen_eight_downstream_profile
#print axioms caps_low11_high13_fifteen_eight_eight_nine_return
end W20ScalarT240.Terminal21EightTenTail
