import P196.W20ScalarT240.Terminal13SevenTenThirteenIncomingAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNextActual

namespace W20ScalarT240.Terminal13SevenTenThirteenIncoming
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

private theorem prior_eighth_source
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r y : Fin 19) (b c d : Fin 2)
    (prior : Terminal13SevenTenIncoming.ActualProfile width rows base k j i p q r y b c d)
    (seventh13 : (rows.getD (base+13) []).getD 6 0=8) : r.val=2 ∨ r.val=11 := by
  have value : (Terminal13SevenTenIncoming.image7 k j i p.val q.val r.val d.val).getD 6 0=8 :=
    (take_value _ _ 7 6 (by decide) prior.q13).symm.trans seventh13
  rw [Terminal13SevenTenIncoming.image7_value,←prior.cut7] at value
  exact eighth_source p.val q.val r.val i.val b.val c.val d.val
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ r.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) prior.prior.pcase prior.prior.qcase prior.cut7 value

private theorem width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (r x : Fin 19)
    (rval : r.val=(rows.getD (base+12) []).getD 7 0)
    (xval : x.val=(rows.getD (base+13) []).getD 7 0)
    (rr : r.val=2 ∨ r.val=11) (xx : x.val=9 ∨ x.val=10 ∨ x.val=14) :
    9≤width := by
  by_cases next : 9≤width
  · exact next
  · have eq8 : width=8 := by omega
    subst width
    have tail12 := caps_scalar_tail 8 rows hc (base+12) (phase_lt base 12 hb (by decide))
    have tail13 := caps_scalar_tail 8 rows hc (base+13) (phase_lt base 13 hb (by decide))
    change (rows.getD (base+12) []).getD 7 0=scalar (base+12) at tail12
    change (rows.getD (base+13) []).getD 7 0=scalar (base+13) at tail13
    exact False.elim (physical_eight base r.val x.val hb rr xx
      (rval.trans tail12) (xval.trans tail13))

private theorem width_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (s x : Fin 19) (d : Fin 2)
    (sval : s.val=(rows.getD (base+12) []).getD 8 0)
    (selected : (x.val=9 ∧ s.val=7+9*d.val) ∨ (x.val=10 ∧ s.val=8+9*d.val))
    (cut13zero : x.val=10 →
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=0) :
    10≤width := by
  by_cases next : 10≤width
  · exact next
  · have eq9 : width=9 := by omega
    subst width
    have tail12 := caps_scalar_tail 9 rows hc (base+12) (phase_lt base 12 hb (by decide))
    change (rows.getD (base+12) []).getD 8 0=scalar (base+12) at tail12
    have physical := physical_nine base s.val x.val d.val hb
      (Nat.le_of_lt_succ d.isLt) selected (sval.trans tail12)
    have zero13 := cut13zero physical.1
    have base0 : base=0 := physical.2
    subst base
    have tail13 := caps_scalar_tail 9 rows hc 13 (by decide)
    change (rows.getD 13 []).getD 8 0=16 at tail13
    have ports13 := edge_ports 9 13 _ _
      (actual_edge 9 rows hc 13 (by decide))
    have rec13 : highCarryAt (rows.getD 13 []) (scalarCarry 13) 8=
        ((rows.getD 13 []).getD 8 0+
          highCarryAt (rows.getD 13 []) (scalarCarry 13) 9)/10 :=
      highCarryAt_eq _ _ 8 (by rw [ports13.1]; decide)
    change highCarryAt (rows.getD 13 []) (scalarCarry 13) 8=0 at zero13
    rw [zero13,tail13] at rec13
    omega

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s x : Fin 19) (b c d a : Fin 2) : Prop where
  prior : ∃ af bf cf df ef zf ff gf hf ifin : Fin 2,
    Terminal13SevenTenThirteenNext.ActualProfile width rows base k x af bf cf df ef zf ff gf hf ifin
  incoming : ∃ y : Fin 19,
    Terminal13SevenTenIncoming.ActualProfile width rows base k j i p q r y b c d
  width_ten : 10≤width
  rval : r.val=(rows.getD (base+12) []).getD 7 0
  sval : s.val=(rows.getD (base+12) []).getD 8 0
  xval : x.val=(rows.getD (base+13) []).getD 7 0
  dcut : d.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8
  acut : a.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9
  q12 : (rows.getD (base+12) []).take 9=source9 k j i p.val q.val r.val s.val
  q13 : (rows.getD (base+13) []).take 8=image8 k j i p.val q.val r.val s.val a.val
  cut8 : d.val=(s.val+a.val)/10
  rcase : r.val=2 ∨ r.val=11
  xcase : x.val=9 ∨ x.val=10
  scase : (x.val=9 ∧ s.val=7+9*d.val) ∨ (x.val=10 ∧ s.val=8+9*d.val)

private theorem incoming_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k : Fin 2) (x : Fin 19) (af bf cf df ef zf ff gf hf ifin : Fin 2)
    (prior : Terminal13SevenTenThirteenNext.ActualProfile
      width rows base k x af bf cf df ef zf ff gf hf ifin) :
    ∃ j i : Fin 2, ∃ p q r s : Fin 19, ∃ b c d a : Fin 2,
      IncomingProfile width rows base k j i p q r s x b c d a := by
  obtain ⟨y0,a0,b0,c0,d0,e0,f0,g0,h0,t0,i0,j0,k0,l0,old,oldtail⟩ := prior.prior
  obtain ⟨j,i,p,q,r,b,c,d,inc⟩ := old.prior_incoming
  have seventh13 : (rows.getD (base+13) []).getD 6 0=8 :=
    take_value _ _ 8 6 (by decide) prior.early.q13
  have rr := prior_eighth_source width rows base k j i p q r y0 b c d inc seventh13
  have xx := (Terminal13SevenTenThirteenNext.source_values _ _ _ _ _ prior.early.selected).1
  have hw9 := width_nine width rows hc base hb prior.width_eight
    r x inc.rval prior.xval rr xx
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let s0 := (rows.getD (base+12) []).getD 8 0
  have q12nine0 : (rows.getD (base+12) []).take 9=source9 k j i p.val q.val r.val s0 := by
    rw [take_succ_getD _ 8 (by rw [ports12.1]; omega),inc.q12]
    rfl
  have sb : s0≤18 := ports12.2.2.1 s0
    (List.mem_of_mem_take (by rw [q12nine0]; simp [source9,Terminal13SevenTenIncoming.source8]))
  let s : Fin 19 := ⟨s0,Nat.lt_succ_of_le sb⟩
  have sval : s.val=(rows.getD (base+12) []).getD 8 0 := rfl
  have q12nine : (rows.getD (base+12) []).take 9=source9 k j i p.val q.val r.val s.val := q12nine0
  obtain ⟨a,aa,edge12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 9 (by decide) hw9 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9 := aa
  have q13eight : (rows.getD (base+13) []).take 8=image8 k j i p.val q.val r.val s.val a.val := by
    change (rows.getD (base+13) []).take 8=
      (step 12 ((rows.getD (base+12) []).take 9) a.val).take 8 at edge12
    simpa only [q12nine,image8] using edge12
  have rec12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8=
      ((rows.getD (base+12) []).getD 8 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports12.1]; omega)
  have cut8 : d.val=(s.val+a.val)/10 := by
    rw [←sval,←acut] at rec12
    exact inc.dcut.trans rec12
  have value : x.val=(image8 k j i p.val q.val r.val s.val a.val).getD 7 0 :=
    prior.xval.trans (take_value _ _ 8 7 (by decide) q13eight)
  have upper : x.val≤12 := by
    rw [value,image8_value]
    exact eighth_upper p.val q.val r.val s.val i.val b.val d.val a.val
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ b.isLt)
      (Nat.le_of_lt_succ d.isLt) inc.prior.pcase inc.prior.qcase rr cut8
  have xcase : x.val=9 ∨ x.val=10 := by omega
  have formula :
      (s.val+(r.val+(q.val+(p.val+i.val)/10)/10)/10)%10+
        (r.val+(s.val+a.val)/10)%10=x.val := by
    simpa only [image8_value] using value.symm
  have selected := ninth_source p.val q.val r.val s.val i.val b.val d.val a.val x.val
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ s.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ d.isLt)
    (Nat.le_of_lt_succ a.isLt) inc.prior.pcase inc.prior.qcase rr cut8 xcase formula
  have cut13zero : x.val=10 →
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=0 := by
    intro x10
    have selected10 : Terminal13SevenTenThirteenNext.SourceCases
        10 af.val bf.val cf.val (Terminal13SevenTenThirteenNext.t17 x.val af.val bf.val cf.val df.val) := by
      simpa only [x10] using prior.early.selected
    exact prior.early.acut.symm.trans (source_ten_ports _ _ _ _ selected10).1
  have hw10 := width_ten width rows hc base hb hw9 s x d sval selected cut13zero
  exact ⟨j,i,p,q,r,s,b,c,d,a,
    ⟨af,bf,cf,df,ef,zf,ff,gf,hf,ifin,prior⟩,⟨y0,inc⟩,
    hw10,inc.rval,sval,prior.xval,inc.dcut,acut,q12nine,q13eight,cut8,rr,xcase,selected⟩

private theorem actual_ten_exit_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (y : Fin 19)
    (q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,10,y.val])
    (lower : 7≤y.val)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=0)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0) : False := by
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 9 (by decide) hw 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 := aa
  have q14 : (rows.getD (base+14) []).take 9=ten14 y.val a.val := by
    change (rows.getD (base+14) []).take 9=
      (step 13 ((rows.getD (base+13) []).take 9) a.val).take 9 at e13
    simpa only [q13,ten14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 9 (by decide) hw 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9 := ba
  have q15 : (rows.getD (base+15) []).take 9=ten15 y.val a.val b.val := by
    change (rows.getD (base+15) []).take 9=
      (step 14 ((rows.getD (base+14) []).take 9) b.val).take 9 at e14
    simpa only [q14,ten15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 9 (by decide) hw 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9 := ca
  have q16 : (rows.getD (base+16) []).take 9=ten16 y.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 9=
      (step 15 ((rows.getD (base+15) []).take 9) c.val).take 9 at e15
    simpa only [q15,ten16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 9 (by decide) hw 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 := da
  have q17 : (rows.getD (base+17) []).take 8=ten17 y.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 8=
      (step 16 ((rows.getD (base+16) []).take 9) d.val).take 8 at e16
    simpa only [q16,ten17] using e16
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have value13 : (rows.getD (base+13) []).getD 8 0=y.val :=
    take_value _ _ 9 8 (by decide) q13
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=
      ((rows.getD (base+13) []).getD 8 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports13.1]; omega)
  have gate13 : (y.val+a.val)/10=0 := by
    rw [value13,←acut] at rec13
    exact rec13.symm.trans cut13
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have value15 := take_value _ _ 9 8 (by decide) q15
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=
      ((rows.getD (base+15) []).getD 8 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports15.1]; omega)
  have gate15 : ((ten15 y.val a.val b.val).getD 8 0+c.val)/10=0 := by
    rw [value15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have high := ten_exit_lower y a b c d lower gate13 gate15
  have value17 := take_value _ _ 8 7 (by decide) q17
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=
      ((rows.getD (base+17) []).getD 7 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports17.1]; omega)
  rw [cut17,value17] at rec17
  omega

private theorem prior_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (k : Fin 2) (x y : Fin 19) (af bf cf df ef zf ff gf hf ifin : Fin 2)
    (prior : Terminal13SevenTenThirteenNext.ActualProfile
      width rows base k x af bf cf df ef zf ff gf hf ifin)
    (x10 : x.val=10) (lower : 7≤y.val)
    (q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,10,y.val]) : False := by
  have source : Terminal13SevenTenThirteenNext.SourceCases
      10 af.val bf.val cf.val (Terminal13SevenTenThirteenNext.t17 x.val af.val bf.val cf.val df.val) := by
    simpa only [x10] using prior.early.selected
  have fixed := source_ten_ports _ _ _ _ source
  have zeq : zf.val=1 := by
    have link := prior.zvalue
    omega
  have ezero := late_eighteen_zero _ _ _ _ _ prior.late.selected zeq
  exact actual_ten_exit_excluded width rows hc base hb hw y q13 lower
    (prior.early.acut.symm.trans fixed.1)
    (prior.early.ccut.symm.trans fixed.2.1)
    (prior.late.ecut.symm.trans ezero)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s t x y : Fin 19) (b c d a l u : Fin 2) : Prop where
  prior : IncomingProfile width rows base k j i p q r s x b c d a
  tval : t.val=(rows.getD (base+12) []).getD 9 0
  yval : y.val=(rows.getD (base+13) []).getD 8 0
  lcut : l.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10
  ucut : u.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9
  q12 : (rows.getD (base+12) []).take 10=source10 k j i p.val q.val r.val s.val t.val
  q13 : (rows.getD (base+13) []).take 9=image9 k j i p.val q.val r.val s.val t.val l.val
  q13_literal : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,y.val]
  cut9 : a.val=(t.val+l.val)/10
  source_nine : x.val=9
  incoming_ninth : s.val=7+9*d.val
  cut13_eight : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=1
  gate13 : (y.val+u.val)/10=1
  ninth_bounds : 9≤y.val ∧ y.val≤17

private theorem tenth_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k j i : Fin 2) (p q r s x : Fin 19) (b c d a : Fin 2)
    (prior : IncomingProfile width rows base k j i p q r s x b c d a) :
    ∃ t y : Fin 19, ∃ l u : Fin 2,
      ActualProfile width rows base k j i p q r s t x y b c d a l u := by
  obtain ⟨af,bf,cf,df,ef,zf,ff,gf,hf,ifin,old⟩ := prior.prior
  have hw := prior.width_ten
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let t0 := (rows.getD (base+12) []).getD 9 0
  have q12ten0 : (rows.getD (base+12) []).take 10=
      source10 k j i p.val q.val r.val s.val t0 := by
    rw [take_succ_getD _ 9 (by rw [ports12.1]; omega),prior.q12]
    rfl
  have tb : t0≤18 := ports12.2.2.1 t0
    (List.mem_of_mem_take (by rw [q12ten0]; simp [source10,source9,Terminal13SevenTenIncoming.source8]))
  let t : Fin 19 := ⟨t0,Nat.lt_succ_of_le tb⟩
  have tval : t.val=(rows.getD (base+12) []).getD 9 0 := rfl
  have q12ten : (rows.getD (base+12) []).take 10=
      source10 k j i p.val q.val r.val s.val t.val := q12ten0
  obtain ⟨l,la,edge12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 10 (by decide) hw 9 (by decide)
  have lcut : l.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10 := la
  have q13nine : (rows.getD (base+13) []).take 9=
      image9 k j i p.val q.val r.val s.val t.val l.val := by
    change (rows.getD (base+13) []).take 9=
      (step 12 ((rows.getD (base+12) []).take 10) l.val).take 9 at edge12
    simpa only [q12ten,image9] using edge12
  have rec12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9=
      ((rows.getD (base+12) []).getD 9 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10)/10 :=
    highCarryAt_eq _ _ 9 (by rw [ports12.1]; omega)
  have cut9 : a.val=(t.val+l.val)/10 := by
    rw [←tval,←lcut] at rec12
    exact prior.acut.trans rec12
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let y0 := (rows.getD (base+13) []).getD 8 0
  have q13literal0 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,x.val,y0] := by
    rw [take_succ_getD _ 8 (by rw [ports13.1]; omega),old.early.q13]
    rfl
  have yb : y0≤18 := ports13.2.2.1 y0
    (List.mem_of_mem_take (by rw [q13literal0]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have yval : y.val=(rows.getD (base+13) []).getD 8 0 := rfl
  have q13literal : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,x.val,y.val] :=
    q13literal0
  have value : y.val=(image9 k j i p.val q.val r.val s.val t.val l.val).getD 8 0 :=
    yval.trans (take_value _ _ 9 8 (by decide) q13nine)
  have xnine : x.val=9 := by
    rcases prior.xcase with x9 | x10
    · exact x9
    · have ss : s.val=8+9*d.val := by
        have selected := prior.scase
        omega
      have lower : 7≤y.val := by
        rw [value]
        exact image9_ten_lower k j i p.val q.val r.val s.val t.val l.val d.val a.val
          (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt) ss cut9
      have fixed13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,10,y.val] := by
        simpa only [x10] using q13literal
      exact False.elim (prior_ten_excluded width rows hc base hb
        (Nat.le_trans (by decide) hw) k x y af bf cf df ef zf ff gf hf ifin old x10 lower fixed13)
  have ss : s.val=7+9*d.val := by
    have selected := prior.scase
    omega
  have source : Terminal13SevenTenThirteenNext.SourceCases
      9 af.val bf.val cf.val (Terminal13SevenTenThirteenNext.t17 x.val af.val bf.val cf.val df.val) := by
    simpa only [xnine] using old.early.selected
  have cut13eight : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=1 :=
    old.early.acut.symm.trans (source_nine_port _ _ _ _ source)
  let u : Fin 2 := ⟨highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9,
    Nat.lt_succ_of_le (ports13.2.2.2.2.1 9)⟩
  have ucut : u.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 := rfl
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=
      ((rows.getD (base+13) []).getD 8 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports13.1]; omega)
  have gate13 : (y.val+u.val)/10=1 := by
    rw [←yval,←ucut] at rec13
    exact rec13.symm.trans cut13eight
  have bound0 : 6≤y.val ∧ y.val≤17 := by
    rw [value]
    exact image9_nine_bounds k j i p.val q.val r.val s.val t.val l.val d.val a.val
      (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt) ss cut9
  have ub : u.val≤1 := Nat.le_of_lt_succ u.isLt
  have bounds : 9≤y.val ∧ y.val≤17 := by omega
  have fixed13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,y.val] := by
    simpa only [xnine] using q13literal
  exact ⟨t,y,l,u,prior,tval,yval,lcut,ucut,q12ten,q13nine,fixed13,cut9,xnine,ss,
    cut13eight,gate13,bounds⟩

theorem caps_low11_phase13_seven_ten_thirteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ∃ j i : Fin 2, ∃ p q r s t x y : Fin 19, ∃ b c d a l u : Fin 2,
      ActualProfile width rows base k11 j i p q r s t x y b c d a l u := by
  obtain ⟨x,af,bf,cf,df,ef,zf,ff,gf,hf,ifin,prior⟩ :=
    Terminal13SevenTenThirteenNext.caps_low11_phase13_seven_ten_thirteen_next_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨j,i,p,q,r,s,b,c,d,a,inc⟩ := incoming_actual
    width rows hc base hb k11 x af bf cf df ef zf ff gf hf ifin prior
  obtain ⟨t,y,l,u,profile⟩ := tenth_actual
    width rows hc base hb k11 j i p q r s x b c d a inc
  exact ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,profile⟩

theorem caps_low11_phase13_seven_ten_thirteen_incoming_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    10≤width ∧
    (rows.getD (base+13) []).getD 7 0=9 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=1 ∧
    9≤(rows.getD (base+13) []).getD 8 0 ∧
    (rows.getD (base+13) []).getD 8 0≤17 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,profile⟩ :=
    caps_low11_phase13_seven_ten_thirteen_incoming_profile width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine ⟨profile.prior.width_ten,profile.prior.xval.symm.trans profile.source_nine,
    profile.cut13_eight,?_,?_⟩
  · simpa only [profile.yval] using profile.ninth_bounds.1
  · simpa only [profile.yval] using profile.ninth_bounds.2

theorem caps_low11_phase13_seven_ten_thirteen_incoming_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    (rows.getD (base+13) []).take 9=
      [8,6,6,8,7,10,8,9,(rows.getD (base+13) []).getD 8 0] ∧
    ((rows.getD (base+12) []).getD 7 0=2 ∨
      (rows.getD (base+12) []).getD 7 0=11) ∧
    (rows.getD (base+12) []).getD 8 0=
      7+9*highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,profile⟩ :=
    caps_low11_phase13_seven_ten_thirteen_incoming_profile width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine ⟨?_,?_,?_⟩
  · simpa only [profile.yval] using profile.q13_literal
  · simpa only [profile.prior.rval] using profile.prior.rcase
  · simpa only [profile.prior.sval,profile.prior.dcut] using profile.incoming_ninth

theorem caps_low11_phase13_seven_ten_thirteen_eighth_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (ten : (rows.getD (base+13) []).getD 7 0=10) : False := by
  have ports := caps_low11_phase13_seven_ten_thirteen_incoming_ports width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  omega

#print axioms caps_low11_phase13_seven_ten_thirteen_incoming_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_incoming_ports
#print axioms caps_low11_phase13_seven_ten_thirteen_incoming_rows
#print axioms caps_low11_phase13_seven_ten_thirteen_eighth_ten_excluded
end W20ScalarT240.Terminal13SevenTenThirteenIncoming
