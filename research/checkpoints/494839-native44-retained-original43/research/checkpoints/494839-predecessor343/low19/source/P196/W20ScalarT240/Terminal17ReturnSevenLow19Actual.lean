import P196.W20ScalarT240.Terminal17ReturnSevenLow19Algebra
import P196.W20ScalarT240.Terminal17ReturnSevenIncomingActual
import P196.W20ScalarT240.Terminal25TwoSevenHighProfileActual
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal17ReturnSevenLow19
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤33) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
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

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm

private theorem bit_cases (n : Nat) (hn : n≤1) : n=0 ∨ n=1 := by
  omega

private theorem sum_one_right (e c : Nat) (h : e+c=1) (hc : c=1) : e=0 := by
  omega

private theorem zero_quotient_bound (z a : Nat) (h : (z+a)/10=0) : z<10 := by
  omega

private theorem fifteen_index (v y : Nat) (hy : v=14+y) (hv : v=15) : y=1 := by
  omega

private theorem eleven_quotient (c : Fin 2) : (11+c.val)/10=1 := by
  have bound := c.isLt
  omega

private theorem ten_quotient_positive (c n : Nat) (h : (10+c+n)/10=0) : False := by
  omega

private theorem source_seven_bound (v y a : Nat)
    (hy : v=14+y)
    (p : (y=0 ∧ a=1) ∨ (y=1 ∧ a=0) ∨ (y=1 ∧ a=1)) : v≤15 := by
  rcases p with p | p | p <;> omega

private theorem selected_cut_zero (y a b c e f g : Nat)
    (p : Terminal25TwoSevenHighProfile.RefinedSourceSelection y a b c e f g)
    (hy : y=1) (ha : a=1) (hc : c=1) : e=0 := by
  rcases p with h | h | h | h | h
  · rcases h with ⟨hy0,_⟩
    omega
  · rcases h with ⟨hy0,_⟩
    omega
  · rcases h with ⟨_,_,hc0,_⟩
    omega
  · exact h.2.2.2.1
  · rcases h with ⟨_,ha0,_⟩
    omega

structure ReturnActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 10) (a b c d : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+21) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9
  q21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,10,z.val]
  q22 : (rows.getD (base+22) []).take 9=row22 z a
  q23 : (rows.getD (base+23) []).take 9=row23 z a b
  q24 : (rows.getD (base+24) []).take 9=row24 z a b c
  q25 : (rows.getD (base+25) []).take 8=row25 z a b c d
  selected : ReturnProfile c.val d.val (row23 z a b) (row24 z a b c) (row25 z a b c d)

/-- The lower bound uses the same actual moving20 row and its own cut10.
It is not an extra premise on the original phase13 caller. -/
theorem caps_phase20_eighteen_ninth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry : (rows.getD (base+20) []).take 9=[12,15,9,3,5,18,7,1,18]) :
    8≤(rows.getD (base+21) []).getD 8 0 := by
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  let value := (rows.getD (base+20) []).getD 9 0
  have extended20 : (rows.getD (base+20) []).take 10=
      [12,15,9,3,5,18,7,1,18,value] := by
    rw [take_succ_getD _ 9
      (by rw [ports20.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10),entry]
    rfl
  have bound20 : value≤18 := ports20.2.2.1 value
    (List.mem_of_mem_take (by rw [extended20]; simp))
  let w : Fin 19 := ⟨value,Nat.lt_succ_of_le bound20⟩
  have q20 : (rows.getD (base+20) []).take 10=
      [12,15,9,3,5,18,7,1,18,w.val] := extended20
  obtain ⟨d,_dcut,forward20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 10 (by decide) hw10 9 (by decide)
  have q21 : (rows.getD (base+21) []).take 9=
      (step 20 [12,15,9,3,5,18,7,1,18,w.val] d.val).take 9 := by
    change (rows.getD (base+21) []).take 9=
      (step 20 ((rows.getD (base+20) []).take 10) d.val).take 9 at forward20
    simpa only [q20] using forward20
  have value21 := take_value _ _ 9 8 (by decide) q21
  rw [value21]
  exact high20_next_lower w d

theorem caps_phase21_ten_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,10])
    (hcut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=0)
    (hlower : 8≤(rows.getD (base+21) []).getD 8 0)
    (hsix : (rows.getD (base+25) []).getD 5 0=7)
    (hseven : (rows.getD (base+25) []).getD 6 0≤15) :
    ∃ z : Fin 10, ∃ a b c d : Fin 2, ReturnActualProfile rows base z a b c d := by
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  obtain ⟨a,aa,forward21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9 := aa
  have gate := actual_gate width rows hc (base+21) 8
    (phase_lt base 21 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    ((rows.getD (base+21) []).getD 8 0) a.val 0 rfl acut.symm hcut
  let z : Fin 10 := ⟨(rows.getD (base+21) []).getD 8 0,
    zero_quotient_bound _ _ gate⟩
  have zval : z.val=(rows.getD (base+21) []).getD 8 0 := rfl
  have q21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,10,z.val] := by
    rw [take_succ_getD _ 8
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9),entry]
    rfl
  have q22 : (rows.getD (base+22) []).take 9=row22 z a := by
    change (rows.getD (base+22) []).take 9=
      (step 21 ((rows.getD (base+21) []).take 9) a.val).take 9 at forward21
    change (rows.getD (base+22) []).take 9=
      (step 21 [9,5,13,8,14,16,8,10,z.val] a.val).take 9
    simpa only [q21] using forward21
  obtain ⟨b,bb,forward22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9 := bb
  have q23 : (rows.getD (base+23) []).take 9=row23 z a b := by
    change (rows.getD (base+23) []).take 9=
      (step 22 ((rows.getD (base+22) []).take 9) b.val).take 9 at forward22
    change (rows.getD (base+23) []).take 9=(step 22 (row22 z a) b.val).take 9
    simpa only [q22] using forward22
  obtain ⟨c,cc,forward23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9 := cc
  have q24 : (rows.getD (base+24) []).take 9=row24 z a b c := by
    change (rows.getD (base+24) []).take 9=
      (step 23 ((rows.getD (base+23) []).take 9) c.val).take 9 at forward23
    change (rows.getD (base+24) []).take 9=(step 23 (row23 z a b) c.val).take 9
    simpa only [q23] using forward23
  obtain ⟨d,dd,forward24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9 := dd
  have q25 : (rows.getD (base+25) []).take 8=row25 z a b c d := by
    change (rows.getD (base+25) []).take 8=
      (step 24 ((rows.getD (base+24) []).take 9) d.val).take 8 at forward24
    change (rows.getD (base+25) []).take 8=(step 24 (row24 z a b c) d.val).take 8
    simpa only [q24] using forward24
  have actual_six := take_value _ _ 8 5 (by decide) q25
  have actual_seven := take_value _ _ 8 6 (by decide) q25
  have six : (row25 z a b c d).getD 5 0=7 := actual_six.symm.trans hsix
  have seven : (row25 z a b c d).getD 6 0≤15 := by
    simpa only [actual_seven] using hseven
  have lower : 8≤z.val := by simpa only [zval] using hlower
  have selected := return_certificate z a b c d lower gate six seven
  exact ⟨z,a,b,c,d,{
    zval := zval,acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,
    q21 := q21,q22 := q22,q23 := q23,q24 := q24,q25 := q25,selected := selected }⟩

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+24-1=base+23 ∧ (base+23+1)%240=base+24 ∧
    (base+24+1)%240=base+25 ∧
    clock (base+24-1)=0 ∧ advance (base+24-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase24_ninth_low_dead_forces25_high
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (q23 : (rows.getD (base+23) []).take 9=[16,11,8,15,9,4,13,9,9])
    (q24 : (rows.getD (base+24) []).take 9=[14,3,18,10,9,10,6,9,9])
    (h23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=0)
    (h24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9=0) :
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1 := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have bound25 := ports25.2.2.2.2.1 8
  have alternatives :
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0 ∨
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1 :=
    bit_cases _ bound25
  rcases alternatives with h25 | h25
  · obtain ⟨prev,next23,next24,clockA,advanceA,clockB,advanceB⟩ := moving_phases base hb
    have raw23 := actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide))
    have edgeA : edgeB width (base+24-1) (rows.getD (base+23) [])
        (rows.getD (base+24) [])=true := by
      simpa only [prev,next23] using raw23
    have raw24 := actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide))
    have edgeB' : edgeB width (base+24) (rows.getD (base+24) [])
        (rows.getD (base+25) [])=true := by
      simpa only [next24] using raw24
    have lowA : lowCarryAt (rows.getD (base+23) [])
        (leftLow (base+23) (cut (base+23))) 9=1 := by
      change (norm ((rows.getD (base+23) []).take 9)
        (leftLow (base+23) (cut (base+23)))).2=1
      rw [q23]
      exact low23_exit _ (leftLow_le_one _ _)
    have lowB : lowCarryAt (rows.getD (base+24) [])
        (leftLow (base+24) (cut (base+24))) 9=0 := by
      change (norm ((rows.getD (base+24) []).take 9)
        (leftLow (base+24) (cut (base+24)))).2=0
      rw [q24]
      exact low24_exit _ (leftLow_le_one _ _)
    have ports24 := edge_ports width (base+24) _ _ edgeB'
    have value24 : (rows.getD (base+24) []).getD 8 0=9 :=
      take_value _ _ 9 8 (by decide) q24
    have prevB : highDigitAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8=9 := by
      rw [highDigitAt_eq _ _ 8
        (by rw [ports24.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9)]
      change ((rows.getD (base+24) []).getD 8 0+
        highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9)%10=9
      rw [value24,h24]
    exact False.elim (MovingColumnDeadEnds.moving_no_low_dead_end width (base+24)
      (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
      edgeA edgeB' clockA advanceA clockB advanceB 9 (by decide) hw9
      (by simpa only [prev] using lowA) (by simpa only [prev] using h23)
      lowB h24 (by simpa only [next24] using h25) prevB)
  · exact h25

theorem caps_phase25_high_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (y : Fin 3) (a b c d e f g h j : Fin 2)
    (prior : Terminal25TwoSevenHighProfile.RefinedTransport rows base y a b c d e f g h j)
    (entry : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,15,18])
    (h25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1) : False := by
  obtain ⟨A,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 8 (by decide) hw8 8 (by decide)
  have Acut : A.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8 := aa
  have Aone : A.val=1 := Acut.trans h25
  have q26 : (rows.getD (base+26) []).take 8=tail26 := by
    change (rows.getD (base+26) []).take 8=
      (step 25 ((rows.getD (base+25) []).take 8) A.val).take 8 at forward25
    change (rows.getD (base+26) []).take 8=(step 25 [8,12,10,1,1,7,15,18] 1).take 8
    simpa only [entry,Aone] using forward25
  obtain ⟨B,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 8 (by decide) hw8 8 (by decide)
  have Bcut : B.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 8 := bb
  have q27 : (rows.getD (base+27) []).take 8=tail27 B := by
    change (rows.getD (base+27) []).take 8=
      (step 26 ((rows.getD (base+26) []).take 8) B.val).take 8 at forward26
    change (rows.getD (base+27) []).take 8=(step 26 tail26 B.val).take 8
    simpa only [q26] using forward26
  obtain ⟨C,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 8 (by decide) hw8 8 (by decide)
  have Ccut : C.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8 := cc
  have q28 : (rows.getD (base+28) []).take 8=tail28 B C := by
    change (rows.getD (base+28) []).take 8=
      (step 27 ((rows.getD (base+27) []).take 8) C.val).take 8 at forward27
    change (rows.getD (base+28) []).take 8=(step 27 (tail27 B) C.val).take 8
    simpa only [q27] using forward27
  obtain ⟨D,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 8 (by decide) hw8 7 (by decide)
  have Dcut : D.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8 := dd
  have q29 : (rows.getD (base+29) []).take 7=tail29 B C D := by
    change (rows.getD (base+29) []).take 7=
      (step 28 ((rows.getD (base+28) []).take 8) D.val).take 7 at forward28
    change (rows.getD (base+29) []).take 7=(step 28 (tail28 B C) D.val).take 7
    simpa only [q28] using forward28
  have fixed := high_tail_certificate B C D
  have fixed27 : (rows.getD (base+27) []).take 8=[14,13,6,4,5,8,8,11] :=
    q27.trans fixed.2.1
  have fixed29 : (rows.getD (base+29) []).take 7=[17,11,12,9,8,15,10+C.val] :=
    q29.trans fixed.2.2.2
  have yOne : y.val=1 := fifteen_index _ _ prior.prior.yval
    (take_value _ _ 8 6 (by decide) entry)
  have value25 : (rows.getD (base+25) []).getD 7 0=18 :=
    take_value _ _ 8 7 (by decide) entry
  have gate25 := actual_gate width rows hc (base+25) 7
    (phase_lt base 25 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    18 1 a.val value25 h25 prior.prior.acut.symm
  have aOne : a.val=1 := gate25.symm
  have value27 : (rows.getD (base+27) []).getD 7 0=11 :=
    take_value _ _ 8 7 (by decide) fixed27
  have gate27 := actual_gate width rows hc (base+27) 7
    (phase_lt base 27 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    11 C.val c.val value27 Ccut.symm prior.prior.ccut.symm
  have cOne : c.val=1 := gate27.symm.trans (eleven_quotient C)
  have eZero := selected_cut_zero y.val a.val b.val c.val e.val f.val g.val
    prior.selected yOne aOne cOne
  have h29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=0 :=
    prior.prior.ecut.symm.trans eZero
  have value29 : (rows.getD (base+29) []).getD 6 0=10+C.val :=
    take_value _ _ 7 6 (by decide) fixed29
  have gate29 := actual_gate width rows hc (base+29) 6
    (phase_lt base 29 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
    (10+C.val) (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7) 0
    value29 rfl h29
  exact ten_quotient_positive _ _ gate29

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  incoming : Terminal17ReturnSevenIncoming.OriginalProfile rows base k11
  high : Terminal25TwoSevenHighProfile.OriginalProfile rows base k11
  cut19zero : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=0
  cut21one : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,17]
  q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,9]

theorem caps_original_seven_low19_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,incoming⟩ := Terminal17ReturnSevenIncoming.caps_original_seven_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  obtain ⟨_hw,high⟩ := Terminal25TwoSevenHighProfile.caps_original_seven_high_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  obtain ⟨n,a,b,c,d,e,f,g,h,returned⟩ := incoming.2
  have bits : c.val=0 ∨ c.val=1 := bit_cases c.val (Nat.le_of_lt_succ c.isLt)
  rcases bits with cZero | cOne
  · have eOne : e.val=1 := by
      have relation := returned.correlation
      simpa only [cZero,Nat.add_zero] using relation
    have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,9] := by
      simpa only [cZero,Nat.add_zero] using returned.q21
    exact ⟨hw,{
      incoming := incoming,high := high,
      cut19zero := returned.prior.ccut.symm.trans cZero,
      cut21one := returned.prior.ecut.symm.trans eOne,
      q17 := returned.q17,q21 := q21 }⟩
  · have eZero : e.val=0 := sum_one_right e.val c.val returned.correlation cOne
    have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,10] := by
      simpa only [cOne] using returned.q21
    obtain ⟨y,A,B,C,D,E,F,G,H,J,transport⟩ := high.transport
    have selected := Terminal25TwoSevenHighProfile.source_ports y.val A.val B.val C.val
      E.val F.val G.val transport.prior.selected
    have seven := source_seven_bound _ _ _ transport.prior.yval selected
    have hw9 : 9≤width := Nat.le_trans (by decide : 9≤11) hw
    have nOne : n=1 := Fin.ext returned.nval
    have aOne : a=1 := Fin.ext returned.source_cut
    have cOneFin : c=1 := Fin.ext cOne
    have q20 : (rows.getD (base+20) []).take 9=[12,15,9,3,5,18,7,1,18] := by
      have fixed20 := returned.prior.q20
      rw [nOne,aOne,cOneFin] at fixed20
      exact fixed20.trans (high20_prefix b)
    have lower21 := caps_phase20_eighteen_ninth_lower width rows hc base hb
      (Nat.le_trans (by decide : 10≤11) hw) q20
    obtain ⟨z,a9,b9,c9,d9,r⟩ := caps_phase21_ten_seven_profile width rows hc base hb hw9
      q21 (returned.prior.ecut.symm.trans eZero) lower21 hsix25 seven
    have q23 : (rows.getD (base+23) []).take 9=[16,11,8,15,9,4,13,9,9] :=
      r.q23.trans r.selected.2.2.1
    have q24 : (rows.getD (base+24) []).take 9=[14,3,18,10,9,10,6,9,9] :=
      r.q24.trans r.selected.2.2.2.1
    have q25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,15,18] :=
      r.q25.trans r.selected.2.2.2.2
    have h25 := caps_phase24_ninth_low_dead_forces25_high width rows hc base hb hw9 q23 q24
      (r.ccut.symm.trans r.selected.1) (r.dcut.symm.trans r.selected.2.1)
    exact False.elim (caps_phase25_high_eight_excluded width rows hc base hb
      (Nat.le_trans (by decide : 8≤11) hw) y A B C D E F G H J transport q25 h25)

theorem caps_original_seven_low19_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=0 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1 ∧
    (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,9] := by
  obtain ⟨hw,p⟩ := caps_original_seven_low19_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  exact ⟨hw,p,p.cut19zero,p.cut21one,p.q21⟩

#print axioms caps_phase20_eighteen_ninth_lower
#print axioms caps_phase21_ten_seven_profile
#print axioms caps_phase24_ninth_low_dead_forces25_high
#print axioms caps_phase25_high_eight_excluded
#print axioms caps_original_seven_low19_profile
#print axioms caps_original_seven_low19_ports
end W20ScalarT240.Terminal17ReturnSevenLow19
