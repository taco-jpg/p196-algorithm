import P196.W20ScalarT240.Terminal13SevenTenThirteenSeventeenAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenClosed

namespace W20ScalarT240.Terminal13SevenTenThirteenSeventeen
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤29) : base+t<240 := by omega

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

structure SeedProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (g : Fin 2) : Prop where
  width_ten : 10≤width
  q13 : (rows.getD (base+13) []).take 8=[8,6,6,8,7,10,8,9]
  q14 : (rows.getD (base+14) []).take 8=[17,12,12,16,15,0,18,9]
  q15 : (rows.getD (base+15) []).take 8=[8,11,6,10,13,6,9,8]
  q16 : (rows.getD (base+16) []).take 8=[17,2,14,1,7,13,18,17]
  cut13_eight : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=1
  cut14_eight : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8=0
  cut15_eight : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=1
  cut17_seven : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1
  ninth13 : 9≤(rows.getD (base+13) []).getD 8 0 ∧
    (rows.getD (base+13) []).getD 8 0≤17
  gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7
  q21 : (rows.getD (base+21) []).take 6=source21 g.val
  q25 : (rows.getD (base+25) []).take 4=[8,12,14,13]
  prior25 : Terminal25OtherFourth.ActualProfile rows base 14

private theorem seed_actual
    (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2)
    (retained : Terminal13SevenTenThirteenEighteenClosed.ActualProfile width rows base k11) :
    ∃ g : Fin 2, SeedProfile width rows base g := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,old⟩ := retained.prior
  obtain ⟨af,bf,cf,df,ef,zf,ff,gf,hf,ifin,future⟩ := old.prior.prior.prior
  have value17 : (rows.getD (base+17) []).getD 6 0=
      Terminal13SevenTenThirteenNext.t17 x.val af.val bf.val cf.val df.val :=
    take_value _ _ 7 6 (by decide) (future.early.q17.trans future.early.trace.2.2.2.1)
  have selected := source_ports x.val af.val bf.val cf.val
    (Terminal13SevenTenThirteenNext.t17 x.val af.val bf.val cf.val df.val)
    future.early.selected old.prior.source_nine (value17.symm.trans retained.seventh17)
  have q13 : (rows.getD (base+13) []).take 8=[8,6,6,8,7,10,8,9] := by
    simpa only [old.prior.source_nine] using future.early.q13
  have q14 : (rows.getD (base+14) []).take 8=[17,12,12,16,15,0,18,9] := by
    have step14 := future.early.q14
    rw [old.prior.source_nine,selected.1] at step14
    exact step14.trans source_rows.1
  have q15 : (rows.getD (base+15) []).take 8=[8,11,6,10,13,6,9,8] := by
    have step15 := future.early.q15
    rw [old.prior.source_nine,selected.1,selected.2.1] at step15
    exact step15.trans source_rows.2.1
  have q16 : (rows.getD (base+16) []).take 8=[17,2,14,1,7,13,18,17] := by
    have step16 := future.early.q16
    rw [old.prior.source_nine,selected.1,selected.2.1,selected.2.2] at step16
    exact step16.trans source_rows.2.2
  have value17late : (rows.getD (base+17) []).getD 6 0=17+zf.val :=
    take_value _ _ 7 6 (by decide) future.late.q17
  have zero : zf.val=0 := by
    have h17:=retained.seventh17
    omega
  have one : ef.val=1 := future.late.ecut.trans retained.cut17_seven
  have v21 : Terminal13SevenTenThirteenNext.value21 zf.val ef.val gf.val hf.val=6+gf.val := by
    rw [zero,one]
    exact value21 gf.val hf.val (Nat.le_of_lt_succ gf.isLt) (Nat.le_of_lt_succ hf.isLt)
  have q21 : (rows.getD (base+21) []).take 6=source21 gf.val := by
    simpa only [v21,source21] using future.late.q21.trans future.late.trace.2.2.2
  obtain ⟨y0,a0,b0,c0,d0,e0,f0,g0,h0,t0,i0,j0,k0,l0,prior0,tail0⟩ := future.prior
  refine ⟨gf,?_⟩
  exact { width_ten:=old.prior.prior.width_ten
          q13:=q13
          q14:=q14
          q15:=q15
          q16:=q16
          cut13_eight:=old.prior.cut13_eight
          cut14_eight:=future.early.bcut.symm.trans selected.2.1
          cut15_eight:=future.early.ccut.symm.trans selected.2.2
          cut17_seven:=retained.cut17_seven
          ninth13:=by simpa only [old.prior.yval] using old.prior.ninth_bounds
          gcut:=future.late.gcut
          q21:=q21
          q25:=future.q25
          prior25:=tail0.tail.future25 }

structure EarlyProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d e : Fin 2) : Prop where
  yval : y.val=(rows.getD (base+13) []).getD 8 0
  q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,y.val]
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8
  q14 : (rows.getD (base+14) []).take 9=row14 y.val a.val
  q15 : (rows.getD (base+15) []).take 9=row15 y.val a.val b.val
  q16 : (rows.getD (base+16) []).take 9=row16 y.val a.val b.val c.val
  q17 : (rows.getD (base+17) []).take 8=row17 y.val a.val b.val c.val d.val
  gate13 : (y.val+a.val)/10=1
  gate14 : ((row14 y.val a.val).getD 8 0+b.val)/10=0
  gate15 : ((row15 y.val a.val b.val).getD 8 0+c.val)/10=1
  gate17 : ((row17 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1
  selected : 10≤y.val ∧ y.val≤14 ∧
    9≤(row17 y.val a.val b.val c.val d.val).getD 7 0 ∧
    (row17 y.val a.val b.val c.val d.val).getD 7 0≤16

private theorem early_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (g : Fin 2) (seed : SeedProfile width rows base g) :
    ∃ y : Fin 19, ∃ a b c d e : Fin 2, EarlyProfile rows base y a b c d e := by
  have hw : 9≤width := by have h:=seed.width_ten; omega
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let y0 := (rows.getD (base+13) []).getD 8 0
  have q13nine0 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,y0] :=
    (take_succ_getD _ 8 (by rw [ports13.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [y0]) seed.q13)
  have yb : y0≤18 := ports13.2.2.1 y0
    (List.mem_of_mem_take (by rw [q13nine0]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have yval : y.val=(rows.getD (base+13) []).getD 8 0 := rfl
  have q13nine : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,y.val] := q13nine0
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 9 (by decide) hw 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 := aa
  have q14 : (rows.getD (base+14) []).take 9=row14 y.val a.val := by
    change (rows.getD (base+14) []).take 9=
      (step 13 ((rows.getD (base+13) []).take 9) a.val).take 9 at e13
    simpa only [q13nine,row14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 9 (by decide) hw 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9 := ba
  have q15 : (rows.getD (base+15) []).take 9=row15 y.val a.val b.val := by
    change (rows.getD (base+15) []).take 9=
      (step 14 ((rows.getD (base+14) []).take 9) b.val).take 9 at e14
    simpa only [q14,row15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 9 (by decide) hw 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9 := ca
  have q16 : (rows.getD (base+16) []).take 9=row16 y.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 9=
      (step 15 ((rows.getD (base+15) []).take 9) c.val).take 9 at e15
    simpa only [q15,row16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 9 (by decide) hw 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 := da
  have q17 : (rows.getD (base+17) []).take 8=row17 y.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 8=
      (step 16 ((rows.getD (base+16) []).take 9) d.val).take 8 at e16
    simpa only [q16,row17] using e16
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 8)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := rfl
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=
      (y.val+highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports13.1]; omega)
  have gate13 : (y.val+a.val)/10=1 := by
    rw [←acut] at rec13
    exact rec13.symm.trans seed.cut13_eight
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide)))
  have value14 := take_value _ _ 9 8 (by decide) q14
  have rec14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8=
      ((rows.getD (base+14) []).getD 8 0+
        highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports14.1]; omega)
  have gate14 : ((row14 y.val a.val).getD 8 0+b.val)/10=0 := by
    rw [value14,←bcut] at rec14
    exact rec14.symm.trans seed.cut14_eight
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have value15 := take_value _ _ 9 8 (by decide) q15
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=
      ((rows.getD (base+15) []).getD 8 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports15.1]; omega)
  have gate15 : ((row15 y.val a.val b.val).getD 8 0+c.val)/10=1 := by
    rw [value15,←ccut] at rec15
    exact rec15.symm.trans seed.cut15_eight
  have value17 := take_value _ _ 8 7 (by decide) q17
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=
      ((rows.getD (base+17) []).getD 7 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports17.1]; omega)
  have gate17 : ((row17 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1 := by
    rw [value17,←ecut] at rec17
    exact rec17.symm.trans seed.cut17_seven
  have selected := early_certificate y a b c d e
    (by simpa only [yval] using seed.ninth13.1)
    (by simpa only [yval] using seed.ninth13.2)
    gate13 gate14 gate15 gate17
  refine ⟨y,a,b,c,d,e,?_⟩
  exact { yval:=yval
          q13:=q13nine
          acut:=acut
          bcut:=bcut
          ccut:=ccut
          dcut:=dcut
          ecut:=ecut
          q14:=q14
          q15:=q15
          q16:=q16
          q17:=q17
          gate13:=gate13
          gate14:=gate14
          gate15:=gate15
          gate17:=gate17
          selected:=selected }

structure MiddleProfile (rows : List (List Nat)) (base : Nat) (g i j c d : Fin 2) : Prop where
  q21 : (rows.getD (base+21) []).take 6=source21 g.val
  icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6
  jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6
  q22 : (rows.getD (base+22) []).take 6=middle22 g.val i.val
  q23 : (rows.getD (base+23) []).take 6=middle23 g.val i.val j.val
  q24 : (rows.getD (base+24) []).take 6=middle24 g.val i.val j.val c.val
  q25 : (rows.getD (base+25) []).take 5=middle25 g.val i.val j.val c.val d.val
  trace : MiddleRows g.val i.val j.val c.val d.val

private theorem middle_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (g : Fin 2) (seed : SeedProfile width rows base g) :
    ∃ i j c d : Fin 2, MiddleProfile rows base g i j c d := by
  have hw : 6≤width := by have h:=seed.width_ten; omega
  obtain ⟨i,ia,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 6 (by decide) hw 6 (by decide)
  have icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 := ia
  have q22 : (rows.getD (base+22) []).take 6=middle22 g.val i.val := by
    change (rows.getD (base+22) []).take 6=
      (step 21 ((rows.getD (base+21) []).take 6) i.val).take 6 at e21
    simpa only [seed.q21,middle22] using e21
  obtain ⟨j,ja,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 6 (by decide) hw 6 (by decide)
  have jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6 := ja
  have q23 : (rows.getD (base+23) []).take 6=middle23 g.val i.val j.val := by
    change (rows.getD (base+23) []).take 6=
      (step 22 ((rows.getD (base+22) []).take 6) j.val).take 6 at e22
    simpa only [q22,middle23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6 := ca
  have q24 : (rows.getD (base+24) []).take 6=middle24 g.val i.val j.val c.val := by
    change (rows.getD (base+24) []).take 6=
      (step 23 ((rows.getD (base+23) []).take 6) c.val).take 6 at e23
    simpa only [q23,middle24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6 := da
  have q25 : (rows.getD (base+25) []).take 5=middle25 g.val i.val j.val c.val d.val := by
    change (rows.getD (base+25) []).take 5=
      (step 24 ((rows.getD (base+24) []).take 6) d.val).take 5 at e24
    simpa only [q24,middle25] using e24
  refine ⟨i,j,c,d,?_⟩
  exact { q21:=seed.q21
          icut:=icut
          jcut:=jcut
          ccut:=ccut
          dcut:=dcut
          q22:=q22
          q23:=q23
          q24:=q24
          q25:=q25
          trace:=middle_certificate g i j c d }

structure ReturnProfile (rows : List (List Nat)) (base : Nat)
    (g i c p a b z : Fin 2) : Prop where
  prior25 : Terminal25OtherFourth.ActualProfile rows base 14
  q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,fifth25 g.val i.val c.val]
  pcut : p.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5
  zcut : z.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5
  q26 : (rows.getD (base+26) []).take 5=return26 (fifth25 g.val i.val c.val) a.val
  q27 : (rows.getD (base+27) []).take 5=return27 (fifth25 g.val i.val c.val) a.val b.val
  complement : p.val+highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=1
  cut29_two : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2=1
  gate25 : (fifth25 g.val i.val c.val+a.val)/10=p.val
  gate27 : p.val+((return27 (fifth25 g.val i.val c.val) a.val b.val).getD 4 0+z.val)/10=1
  selected : ReturnCases g.val i.val c.val p.val a.val z.val

private theorem return_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (g i j c d : Fin 2) (seed : SeedProfile width rows base g)
    (middle : MiddleProfile rows base g i j c d) :
    ∃ p a b z : Fin 2, ReturnProfile rows base g i c p a b z := by
  have hw : 5≤width := by have h:=seed.width_ten; omega
  have q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,fifth25 g.val i.val c.val] :=
    middle.q25.trans middle.trace.2.2.2
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5 := aa
  have q26 : (rows.getD (base+26) []).take 5=return26 (fifth25 g.val i.val c.val) a.val := by
    change (rows.getD (base+26) []).take 5=
      (step 25 ((rows.getD (base+25) []).take 5) a.val).take 5 at e25
    simpa only [q25,return26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5 := ba
  have q27 : (rows.getD (base+27) []).take 5=return27 (fifth25 g.val i.val c.val) a.val b.val := by
    change (rows.getD (base+27) []).take 5=
      (step 26 ((rows.getD (base+26) []).take 5) b.val).take 5 at e26
    simpa only [q26,return27] using e26
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc (base+27) (phase_lt base 27 hb (by decide)))
  let p : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 4)⟩
  let z : Fin 2 := ⟨highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5,
    Nat.lt_succ_of_le (ports27.2.2.2.2.1 5)⟩
  have pcut : p.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4 := rfl
  have zcut : z.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5 := rfl
  have value25 : (rows.getD (base+25) []).getD 4 0=fifth25 g.val i.val c.val :=
    take_value _ _ 5 4 (by decide) q25
  have fourth25 : (rows.getD (base+25) []).getD 3 0=13 :=
    take_value _ _ 5 3 (by decide) q25
  have rec25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=
      ((rows.getD (base+25) []).getD 4 0+
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports25.1]; omega)
  have gate25 : (fifth25 g.val i.val c.val+a.val)/10=p.val := by
    rw [←pcut,value25,←acut] at rec25
    exact rec25.symm
  have picked : Terminal25OtherFourth.Profile 14 13 p.val
      (highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4)
      (highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4)
      (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)
      ((rows.getD (base+26) []).take 4) ((rows.getD (base+27) []).take 4)
      ((rows.getD (base+28) []).take 4) ((rows.getD (base+29) []).take 3) := by
    simpa only [Terminal25OtherFourth.ActualProfile,fourth25,←pcut] using seed.prior25
  have chosen := other_fourth_ports _ _ _ _ _ _ _ _ picked
  have value27 := take_value _ _ 5 4 (by decide) q27
  have rec27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=
      ((rows.getD (base+27) []).getD 4 0+
        highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports27.1]; omega)
  have gate27 : p.val+((return27 (fifth25 g.val i.val c.val) a.val b.val).getD 4 0+z.val)/10=1 := by
    have complement:=chosen.1
    rw [rec27,value27,←zcut] at complement
    exact complement
  have selected := return_certificate g i c p a b z gate25 gate27
  refine ⟨p,a,b,z,?_⟩
  exact { prior25:=seed.prior25
          q25:=q25
          pcut:=pcut
          acut:=acut
          bcut:=bcut
          zcut:=zcut
          q26:=q26
          q27:=q27
          complement:=chosen.1
          cut29_two:=chosen.2
          gate25:=gate25
          gate27:=gate27
          selected:=selected }

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenEighteenClosed.ActualProfile width rows base k11
  joint : ∃ g : Fin 2, SeedProfile width rows base g ∧
    (∃ y : Fin 19, ∃ a b c d e : Fin 2, EarlyProfile rows base y a b c d e) ∧
    (∃ i j c d p a b z : Fin 2,
      MiddleProfile rows base g i j c d ∧ ReturnProfile rows base g i c p a b z)
  width_ten : 10≤width
  ninth13 : 10≤(rows.getD (base+13) []).getD 8 0 ∧
    (rows.getD (base+13) []).getD 8 0≤14
  eighth17 : 9≤(rows.getD (base+17) []).getD 7 0 ∧
    (rows.getD (base+17) []).getD 7 0≤16
  cut21_six : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0
  fifth25 : (rows.getD (base+25) []).getD 4 0=9 ∨
    (rows.getD (base+25) []).getD 4 0=10 ∨
    (rows.getD (base+25) []).getD 4 0=14

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ActualProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenEighteenClosed.caps_low11_phase13_seven_ten_thirteen_seventeen_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨g,seed⟩ := seed_actual width rows base k11 prior
  obtain ⟨y,a9,b9,c9,d9,e8,early⟩ := early_actual width rows hc base hb g seed
  obtain ⟨i6,j6,c6,d6,middle⟩ := middle_actual width rows hc base hb g seed
  obtain ⟨p4,a5,b5,z5,returned⟩ :=
    return_actual width rows hc base hb g i6 j6 c6 d6 seed middle
  have chosen := return_values _ _ _ _ _ _ returned.selected
  have ninth13 : 10≤(rows.getD (base+13) []).getD 8 0 ∧
      (rows.getD (base+13) []).getD 8 0≤14 := by
    simpa only [early.yval] using And.intro early.selected.1 early.selected.2.1
  have value17 := take_value _ _ 8 7 (by decide) early.q17
  have eighth17 : 9≤(rows.getD (base+17) []).getD 7 0 ∧
      (rows.getD (base+17) []).getD 7 0≤16 := by
    rw [value17]
    exact early.selected.2.2
  have value25 : (rows.getD (base+25) []).getD 4 0=fifth25 g.val i6.val c6.val :=
    take_value _ _ 5 4 (by decide) returned.q25
  have fifth25values : (rows.getD (base+25) []).getD 4 0=9 ∨
      (rows.getD (base+25) []).getD 4 0=10 ∨
      (rows.getD (base+25) []).getD 4 0=14 := by
    rw [value25]
    exact chosen.2
  exact { prior:=prior
          joint:=⟨g,seed,⟨y,a9,b9,c9,d9,e8,early⟩,
            ⟨i6,j6,c6,d6,p4,a5,b5,z5,middle,returned⟩⟩
          width_ten:=seed.width_ten
          ninth13:=ninth13
          eighth17:=eighth17
          cut21_six:=middle.icut.symm.trans chosen.1
          fifth25:=fifth25values }

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    10≤width ∧
    (10≤(rows.getD (base+13) []).getD 8 0 ∧
      (rows.getD (base+13) []).getD 8 0≤14) ∧
    (9≤(rows.getD (base+17) []).getD 7 0 ∧
      (rows.getD (base+17) []).getD 7 0≤16) ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0 ∧
    ((rows.getD (base+25) []).getD 4 0=9 ∨
      (rows.getD (base+25) []).getD 4 0=10 ∨
      (rows.getD (base+25) []).getD 4 0=14) := by
  have p:=caps_low11_phase13_seven_ten_thirteen_seventeen_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  exact ⟨p.width_ten,p.ninth13,p.eighth17,p.cut21_six,p.fifth25⟩

#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_ports
end W20ScalarT240.Terminal13SevenTenThirteenSeventeen
