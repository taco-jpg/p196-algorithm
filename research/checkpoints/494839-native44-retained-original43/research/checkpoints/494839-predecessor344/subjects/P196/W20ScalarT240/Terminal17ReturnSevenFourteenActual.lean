import P196.W20ScalarT240.Terminal17ReturnSevenFourteenAlgebra
import P196.W20ScalarT240.Terminal17ReturnSevenLow19Actual
import P196.W20ScalarT240.Terminal33HighRefined
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal17ReturnSevenFourteen
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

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

private theorem fourteen_index (v y : Nat) (hy : v=14+y) (hv : v=14) : y=0 := by
  omega

private theorem selected_complement (y a b c e f g : Nat)
    (p : Terminal25TwoSevenHighProfile.RefinedSourceSelection y a b c e f g)
    (hy : y=0) : g+e=1 := by
  rcases p with h | h | h | h | h
  · rcases h with ⟨_,_,_,_,he,hg⟩
    omega
  · rcases h with ⟨_,_,_,_,he,hg⟩
    omega
  · rcases h with ⟨hy1,_⟩
    omega
  · rcases h with ⟨hy1,_⟩
    omega
  · rcases h with ⟨hy1,_⟩
    omega

structure InputActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+21) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9
  q21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,z.val]
  q22 : (rows.getD (base+22) []).take 9=input22 z a
  q23 : (rows.getD (base+23) []).take 9=input23 z a b
  q24 : (rows.getD (base+24) []).take 9=input24 z a b c
  q25 : (rows.getD (base+25) []).take 8=input25 z a b c d
  fixed25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,14,17]

theorem caps_phase21_nine_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,9])
    (hcut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1)
    (hsix : (rows.getD (base+25) []).getD 5 0=7)
    (hseven : (rows.getD (base+25) []).getD 6 0=14) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, InputActualProfile rows base z a b c d := by
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let z0 := (rows.getD (base+21) []).getD 8 0
  have raw21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,z0] := by
    rw [take_succ_getD _ 8
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9),entry]
    rfl
  have zb : z0≤18 := ports21.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw21]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+21) []).getD 8 0 := rfl
  have q21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,z.val] := raw21
  obtain ⟨a,aa,forward21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9 := aa
  have q22 : (rows.getD (base+22) []).take 9=input22 z a := by
    change (rows.getD (base+22) []).take 9=
      (step 21 ((rows.getD (base+21) []).take 9) a.val).take 9 at forward21
    change (rows.getD (base+22) []).take 9=(step 21 ([9,5,13,8,14,16,8,9,z.val]) a.val).take 9
    simpa only [q21] using forward21
  obtain ⟨b,bb,forward22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9 := bb
  have q23 : (rows.getD (base+23) []).take 9=input23 z a b := by
    change (rows.getD (base+23) []).take 9=
      (step 22 ((rows.getD (base+22) []).take 9) b.val).take 9 at forward22
    change (rows.getD (base+23) []).take 9=(step 22 (input22 z a) b.val).take 9
    simpa only [q22] using forward22
  obtain ⟨c,cc,forward23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9 := cc
  have q24 : (rows.getD (base+24) []).take 9=input24 z a b c := by
    change (rows.getD (base+24) []).take 9=
      (step 23 ((rows.getD (base+23) []).take 9) c.val).take 9 at forward23
    change (rows.getD (base+24) []).take 9=(step 23 (input23 z a b) c.val).take 9
    simpa only [q23] using forward23
  obtain ⟨d,dd,forward24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9 := dd
  have q25 : (rows.getD (base+25) []).take 8=input25 z a b c d := by
    change (rows.getD (base+25) []).take 8=
      (step 24 ((rows.getD (base+24) []).take 9) d.val).take 8 at forward24
    change (rows.getD (base+25) []).take 8=(step 24 (input24 z a b c) d.val).take 8
    simpa only [q24] using forward24
  have gate := actual_gate width rows hc (base+21) 8
    (phase_lt base 21 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) z.val a.val 1 rfl acut.symm hcut
  have six : (input25 z a b c d).getD 5 0=7 :=
    (take_value _ _ 8 5 (by decide) q25).symm.trans hsix
  have seven : (input25 z a b c d).getD 6 0=14 :=
    (take_value _ _ 8 6 (by decide) q25).symm.trans hseven
  have fixed25 := q25.trans (input_certificate z a b c d gate six seven)
  exact ⟨z,a,b,c,d,{
    zval := zval,acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,
    q21 := q21,q22 := q22,q23 := q23,q24 := q24,q25 := q25,fixed25 := fixed25 }⟩

theorem caps_phase33_small_sixth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (x : Fin 4)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,x.val]) : False := by
  have entry4 : (rows.getD (base+33) []).take 4=[10,1,2,11] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take] using cropped
  have prior := Terminal33HighRefined.caps_phase33_high_refined_profile
    width rows hc base hb entry4
  obtain ⟨a,aa,forward33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 6 (by decide) hw6 6 (by decide)
  have q34 : (rows.getD (base+34) []).take 6=[1,3,5,2,9,2*x.val+1+a.val] := by
    change (rows.getD (base+34) []).take 6=
      (step 33 ((rows.getD (base+33) []).take 6) a.val).take 6 at forward33
    rw [entry] at forward33
    exact forward33.trans (small_rows x a)
  have ports34 := edge_ports width (base+34) _ _
    (actual_edge width rows hc (base+34) (phase_lt base 34 hb (by decide)))
  let b : Fin 2 := ⟨highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 6,
    Nat.lt_succ_of_le (ports34.2.2.2.2.1 6)⟩
  have value34 : (rows.getD (base+34) []).getD 5 0=2*x.val+1+a.val :=
    take_value _ _ 6 5 (by decide) q34
  have gate := actual_gate width rows hc (base+34) 5
    (phase_lt base 34 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    (2*x.val+1+a.val) b.val 1 value34 rfl prior.cut34
  exact Nat.zero_ne_one ((small_quotient x a b).symm.trans gate)

structure TailActualProfile (rows : List (List Nat)) (base : Nat)
    (a b c d e f g h : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 8
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 7
  gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7
  hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 7
  q25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,14,17]
  q26 : (rows.getD (base+26) []).take 8=row26 a
  q27 : (rows.getD (base+27) []).take 8=row27 a b
  q28 : (rows.getD (base+28) []).take 8=row28 a b c
  q29 : (rows.getD (base+29) []).take 7=row29 a b c d
  q30 : (rows.getD (base+30) []).take 7=row30 a b c d e
  q31 : (rows.getD (base+31) []).take 7=row31 a b c d e f
  q32 : (rows.getD (base+32) []).take 7=row32 a b c d e f g
  q33 : (rows.getD (base+33) []).take 6=row33 a b c d e f g h
  selected : TailProfile
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6)
    ((rows.getD (base+33) []).take 6)

theorem caps_phase25_fourteen_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,14,17])
    (complement :
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6+
      highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1)
    (nine : (rows.getD (base+33) []).getD 4 0=9) :
    ∃ a b c d e f g h : Fin 2, TailActualProfile rows base a b c d e f g h := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  obtain ⟨a,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8 := aa
  have q26 : (rows.getD (base+26) []).take 8=row26 a := by
    change (rows.getD (base+26) []).take 8=
      (step 25 ((rows.getD (base+25) []).take 8) a.val).take 8 at forward25
    change (rows.getD (base+26) []).take 8=(step 25 ([8,12,10,1,1,7,14,17]) a.val).take 8
    simpa only [entry] using forward25
  obtain ⟨b,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 8 (by decide) hw8 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 8 := bb
  have q27 : (rows.getD (base+27) []).take 8=row27 a b := by
    change (rows.getD (base+27) []).take 8=
      (step 26 ((rows.getD (base+26) []).take 8) b.val).take 8 at forward26
    change (rows.getD (base+27) []).take 8=(step 26 (row26 a) b.val).take 8
    simpa only [q26] using forward26
  obtain ⟨c,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 8 (by decide) hw8 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8 := cc
  have q28 : (rows.getD (base+28) []).take 8=row28 a b c := by
    change (rows.getD (base+28) []).take 8=
      (step 27 ((rows.getD (base+27) []).take 8) c.val).take 8 at forward27
    change (rows.getD (base+28) []).take 8=(step 27 (row27 a b) c.val).take 8
    simpa only [q27] using forward27
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 8 (by decide) hw8 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8 := dd
  have q29 : (rows.getD (base+29) []).take 7=row29 a b c d := by
    change (rows.getD (base+29) []).take 7=
      (step 28 ((rows.getD (base+28) []).take 8) d.val).take 7 at forward28
    change (rows.getD (base+29) []).take 7=(step 28 (row28 a b c) d.val).take 7
    simpa only [q28] using forward28
  obtain ⟨e,ee,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 7 (by decide) hw7 7 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7 := ee
  have q30 : (rows.getD (base+30) []).take 7=row30 a b c d e := by
    change (rows.getD (base+30) []).take 7=
      (step 29 ((rows.getD (base+29) []).take 7) e.val).take 7 at forward29
    change (rows.getD (base+30) []).take 7=(step 29 (row29 a b c d) e.val).take 7
    simpa only [q29] using forward29
  obtain ⟨f,ff,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 7 (by decide) hw7 7 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 7 := ff
  have q31 : (rows.getD (base+31) []).take 7=row31 a b c d e f := by
    change (rows.getD (base+31) []).take 7=
      (step 30 ((rows.getD (base+30) []).take 7) f.val).take 7 at forward30
    change (rows.getD (base+31) []).take 7=(step 30 (row30 a b c d e) f.val).take 7
    simpa only [q30] using forward30
  obtain ⟨g,gg,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 7 (by decide) hw7 7 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7 := gg
  have q32 : (rows.getD (base+32) []).take 7=row32 a b c d e f g := by
    change (rows.getD (base+32) []).take 7=
      (step 31 ((rows.getD (base+31) []).take 7) g.val).take 7 at forward31
    change (rows.getD (base+32) []).take 7=(step 31 (row31 a b c d e f) g.val).take 7
    simpa only [q31] using forward31
  obtain ⟨h,hh,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 7 (by decide) hw7 6 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 7 := hh
  have q33 : (rows.getD (base+33) []).take 6=row33 a b c d e f g h := by
    change (rows.getD (base+33) []).take 6=
      (step 32 ((rows.getD (base+32) []).take 7) h.val).take 6 at forward32
    change (rows.getD (base+33) []).take 6=(step 32 (row32 a b c d e f g) h.val).take 6
    simpa only [q32] using forward32
  have value29 := take_value _ _ 7 6 (by decide) q29
  have value31 := take_value _ _ 7 6 (by decide) q31
  have value33 := take_value _ _ 6 4 (by decide) q33
  have gate29 := actual_gate width rows hc (base+29) 6
    (phase_lt base 29 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    ((row29 a b c d).getD 6 0) e.val
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6)
    value29 ecut.symm rfl
  have gate31 := actual_gate width rows hc (base+31) 6
    (phase_lt base 31 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    ((row31 a b c d e f).getD 6 0) g.val
    (highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6)
    value31 gcut.symm rfl
  have pure_complement :
      ((row31 a b c d e f).getD 6 0+g.val)/10+
      ((row29 a b c d).getD 6 0+e.val)/10=1 := by
    rw [gate31,gate29]
    exact complement
  have pure_nine : (row33 a b c d e f g h).getD 4 0=9 :=
    value33.symm.trans nine
  have selected := tail_certificate a b c d e f g h pure_complement pure_nine
  refine ⟨a,b,c,d,e,f,g,h,{
    acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,
    ecut := ecut,fcut := fcut,gcut := gcut,hcut := hcut,
    q25 := entry,q26 := q26,q27 := q27,q28 := q28,q29 := q29,
    q30 := q30,q31 := q31,q32 := q32,q33 := q33,selected := ?_ }⟩
  simpa only [q33,gate29] using selected

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal17ReturnSevenLow19.OriginalProfile rows base k11
  input : ∃ z : Fin 19, ∃ a b c d : Fin 2, InputActualProfile rows base z a b c d
  transport : ∃ a b c d e f g h : Fin 2, TailActualProfile rows base a b c d e f g h
  future33 : Terminal33HighRefined.RefinedProfile rows base
  q25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,14,17]
  cut29one : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1
  q33 : (rows.getD (base+33) []).take 6=[10,1,2,11,9,4]

theorem caps_original_seven_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7)
    (hseven25 : (rows.getD (base+25) []).getD 6 0=14) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal17ReturnSevenLow19.caps_original_seven_low19_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  obtain ⟨z,A,B,C,D,input⟩ := caps_phase21_nine_fourteen_profile width rows hc base hb
    (Nat.le_trans (by decide : 9≤11) hw) prior.q21 prior.cut21one hsix25 hseven25
  obtain ⟨y,a0,b0,c0,d0,e0,f0,g0,h0,j0,p⟩ := prior.high.transport
  have yZero : y.val=0 := fourteen_index _ _ p.prior.yval hseven25
  have pair := selected_complement y.val a0.val b0.val c0.val e0.val f0.val g0.val
    p.selected yZero
  have complement :
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6+
      highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1 := by
    simpa only [p.prior.gcut,p.prior.ecut] using pair
  obtain ⟨a,b,c,d,e,f,g,h,tail⟩ := caps_phase25_fourteen_seventeen_profile
    width rows hc base hb (Nat.le_trans (by decide : 8≤11) hw)
    input.fixed25 complement prior.high.ninth33
  have selected :
      highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1 ∧
      (rows.getD (base+33) []).take 6=[10,1,2,11,9,4] := by
    rcases tail.selected with zero | one
    · exact False.elim (caps_phase33_small_sixth_excluded width rows hc base hb
        (Nat.le_trans (by decide : 6≤11) hw) ⟨0,by decide⟩ zero.2)
    · rcases one.2 with three | four
      · exact False.elim (caps_phase33_small_sixth_excluded width rows hc base hb
          (Nat.le_trans (by decide : 6≤11) hw) ⟨3,by decide⟩ three)
      · exact ⟨one.1,four⟩
  have entry33 : (rows.getD (base+33) []).take 4=[10,1,2,11] := by
    have cropped := congrArg (List.take 4) prior.high.q33
    simpa only [List.take_take] using cropped
  have future33 := Terminal33HighRefined.caps_phase33_high_refined_profile
    width rows hc base hb entry33
  exact ⟨hw,{
    prior := prior,input := ⟨z,A,B,C,D,input⟩,
    transport := ⟨a,b,c,d,e,f,g,h,tail⟩,future33 := future33,
    q25 := input.fixed25,cut29one := selected.1,q33 := selected.2 }⟩

theorem caps_original_seven_fourteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7)
    (hseven25 : (rows.getD (base+25) []).getD 6 0=14) :
    11≤width ∧ OriginalProfile rows base k11 ∧
    (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,14,17] ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1 ∧
    (rows.getD (base+33) []).take 6=[10,1,2,11,9,4] := by
  obtain ⟨hw,p⟩ := caps_original_seven_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25 hseven25
  exact ⟨hw,p,p.q25,p.cut29one,p.q33⟩

#print axioms caps_phase21_nine_fourteen_profile
#print axioms caps_phase33_small_sixth_excluded
#print axioms caps_phase25_fourteen_seventeen_profile
#print axioms caps_original_seven_fourteen_profile
#print axioms caps_original_seven_fourteen_ports
end W20ScalarT240.Terminal17ReturnSevenFourteen
