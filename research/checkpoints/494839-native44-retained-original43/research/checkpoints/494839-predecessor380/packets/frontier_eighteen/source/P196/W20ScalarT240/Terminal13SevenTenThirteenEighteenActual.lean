import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNoFiveActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteen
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

private theorem phases_sixteen (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+16)-1=base+15 ∧ (base+15+1)%240=base+16 ∧
    (base+16+1)%240=base+17 ∧ base+15<240 ∧ base+16<240 ∧
    clock ((base+16)-1)=0 ∧ advance ((base+16)-1)≠1 ∧
    clock (base+16)=1 ∧ advance (base+16)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_sixteen (l : Nat) (hl : l≤1) :
    (norm [17,2,14,1,7,13,18,18,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem actual_sixteen_dual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,13,18,18,9])
    (cutB : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=0)
    (cutC : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0) : False := by
  obtain ⟨prevPhase,next15,next16,lt15,lt16,clock15,advance15,clock16,advance16⟩ :=
    phases_sixteen base hb
  have e15 := actual_edge width rows hc (base+15) lt15
  rw [next15] at e15
  have e15' : edgeB width ((base+16)-1)
      (rows.getD (base+15) []) (rows.getD (base+16) [])=true := by
    simpa only [prevPhase] using e15
  have e16 := actual_edge width rows hc (base+16) lt16
  rw [next16] at e16
  have ports16 := edge_ports width (base+16) _ _ e16
  have low : lowCarryAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 9=1 := by
    change (norm ((rows.getD (base+16) []).take 9)
      (leftLow (base+16) (cut (base+16)))).2=1
    rw [q16]
    exact low_sixteen _ (leftLow_le_one _ _)
  have value16 : (rows.getD (base+16) []).getD 8 0=9 :=
    take_value _ _ 9 8 (by decide) q16
  have previous : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) (9-1)=9 := by
    have rec16 := highDigitAt_eq (rows.getD (base+16) []) (scalarCarry (base+16))
      8 (by rw [ports16.1]; omega)
    rw [value16,cutB] at rec16
    exact rec16
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+16)
    (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])
    e15' e16 clock15 advance15 clock16 advance16 9 (by decide) hw low cutB
    (by simpa only [next16] using cutC) previous

private theorem bad_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,8])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1)
    (cut21_from19 :
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1 →
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0) : False := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 8 (by decide) hw 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := aa
  have aone : a.val=1 := acut.trans cut17
  have q18 : (rows.getD (base+18) []).take 8=bad18 := by
    change (rows.getD (base+18) []).take 8=
      (step 17 ((rows.getD (base+17) []).take 8) a.val).take 8 at e17
    simpa only [q17,aone,bad18] using e17
  obtain ⟨f,fa,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 8 (by decide) hw 8 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8 := fa
  have q19 : (rows.getD (base+19) []).take 8=bad19 f.val := by
    change (rows.getD (base+19) []).take 8=
      (step 18 ((rows.getD (base+18) []).take 8) f.val).take 8 at e18
    simpa only [q18,bad19] using e18
  obtain ⟨g,ga,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 8 (by decide) hw 8 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8 := ga
  have q20 : (rows.getD (base+20) []).take 8=bad20 f.val g.val := by
    change (rows.getD (base+20) []).take 8=
      (step 19 ((rows.getD (base+19) []).take 8) g.val).take 8 at e19
    simpa only [q19,bad20] using e19
  obtain ⟨h,ha,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 8 (by decide) hw 7 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8 := ha
  have q21 : (rows.getD (base+21) []).take 7=bad21 f.val g.val h.val := by
    change (rows.getD (base+21) []).take 7=
      (step 20 ((rows.getD (base+20) []).take 8) h.val).take 7 at e20
    simpa only [q20,bad21] using e20
  have checked := eight_rows f g h
  have q19lit := q19.trans checked.2.1
  have q21lit := q21.trans checked.2.2.2
  have value19 : (rows.getD (base+19) []).getD 7 0=17 :=
    take_value _ _ 8 7 (by decide) q19lit
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=
      ((rows.getD (base+19) []).getD 7 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports19.1]; omega)
  rw [value19,←gcut] at rec19
  have gb : g.val≤1 := Nat.le_of_lt_succ g.isLt
  have one19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1 := by omega
  have zero21 := cut21_from19 one19
  have value21 : (rows.getD (base+21) []).getD 6 0=11+g.val :=
    take_value _ _ 7 6 (by decide) q21lit
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=
      ((rows.getD (base+21) []).getD 6 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports21.1]; omega)
  rw [zero21,value21] at rec21
  omega

structure ForwardProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d e : Fin 2) : Prop where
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
  gate14 : ((row14 y.val a.val).getD 8 0+b.val)/10=1
  gate15 : ((row15 y.val a.val b.val).getD 8 0+c.val)/10=0
  gate17 : ((row17 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=0
  trace : EarlyRows y.val a.val b.val c.val d.val
  selected : BranchCases y.val a.val b.val c.val d.val e.val (t17 y.val a.val c.val d.val)

private theorem early_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (y : Fin 19) (lower : 9≤y.val) (upper : y.val≤17)
    (q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,y.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=1)
    (cut14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=0)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0) :
    ∃ a b c d e : Fin 2, ForwardProfile rows base y a b c d e := by
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 9 (by decide) hw 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 := aa
  have q14 : (rows.getD (base+14) []).take 9=row14 y.val a.val := by
    change (rows.getD (base+14) []).take 9=
      (step 13 ((rows.getD (base+13) []).take 9) a.val).take 9 at e13
    simpa only [q13,row14] using e13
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
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have value13 : (rows.getD (base+13) []).getD 8 0=y.val :=
    take_value _ _ 9 8 (by decide) q13
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=
      ((rows.getD (base+13) []).getD 8 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports13.1]; omega)
  have gate13 : (y.val+a.val)/10=1 := by
    rw [value13,←acut] at rec13
    exact rec13.symm.trans cut13
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide)))
  have value14 : (rows.getD (base+14) []).getD 8 0=(row14 y.val a.val).getD 8 0 :=
    take_value _ _ 9 8 (by decide) q14
  have rec14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8=
      ((rows.getD (base+14) []).getD 8 0+
        highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports14.1]; omega)
  have gate14 : ((row14 y.val a.val).getD 8 0+b.val)/10=1 := by
    rw [value14,←bcut] at rec14
    exact rec14.symm.trans cut14
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have value15 : (rows.getD (base+15) []).getD 8 0=(row15 y.val a.val b.val).getD 8 0 :=
    take_value _ _ 9 8 (by decide) q15
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=
      ((rows.getD (base+15) []).getD 8 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [ports15.1]; omega)
  have gate15 : ((row15 y.val a.val b.val).getD 8 0+c.val)/10=0 := by
    rw [value15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 8)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := rfl
  have value17 := take_value _ _ 8 7 (by decide) q17
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=
      ((rows.getD (base+17) []).getD 7 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports17.1]; omega)
  have gate17 : ((row17 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=0 := by
    rw [value17,←ecut] at rec17
    exact rec17.symm.trans cut17
  have checked := early_certificate y a b c d e lower upper gate13 gate14 gate15 gate17
  exact ⟨a,b,c,d,e,q13,acut,bcut,ccut,dcut,ecut,q14,q15,q16,q17,
    gate13,gate14,gate15,gate17,checked.1,checked.2⟩

private theorem refine_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (y : Fin 19) (a b c d e : Fin 2) (p : ForwardProfile rows base y a b c d e)
    (cut21_from19 :
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1 →
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0) :
    RefinedCases y.val a.val b.val c.val d.val ∧
      t17 y.val a.val c.val d.val=9 ∧ e.val=0 := by
  have no8 : t17 y.val a.val c.val d.val≠8 := by
    intro eight
    rcases p.selected with small | corner
    · have nine := small.2.2.2.2.1
      omega
    · have dzero : d.val=0 := by omega
      have w9 : w16 y.val a.val c.val=9 := by
        rw [corner.1,corner.2.1,corner.2.2.1] <;> rfl
      have q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,13,18,18,9] := by
        simpa only [w9] using p.q16.trans p.trace.2.2.1
      have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
      have es : e.val=0 ∨ e.val=1 := by omega
      rcases es with ezero | eone
      · exact actual_sixteen_dual width rows hc base hb hw q16
          (p.dcut.symm.trans dzero) (p.ecut.symm.trans ezero)
      · have q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,8] := by
          simpa only [eight] using p.q17.trans p.trace.2.2.2
        exact bad_eight_excluded width rows hc base hb (Nat.le_trans (by decide) hw)
          q17 (p.ecut.symm.trans eone) cut21_from19
  exact remove_eight _ _ _ _ _ _ _ (Nat.le_of_lt_succ d.isLt) p.selected no8

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s t x y : Fin 19) (b c d a l u : Fin 2)
    (a9 b9 c9 d9 e8 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenNoFive.ActualProfile
    width rows base k j i p q r s t x y b c d a l u
  early : ForwardProfile rows base y a9 b9 c9 d9 e8
  shared13 : a9.val=u.val
  selected : RefinedCases y.val a9.val b9.val c9.val d9.val
  ninth_values : y.val=9 ∨ y.val=14 ∨ y.val=16
  cut13_nine : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1
  q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9]
  cut17_eight : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0

private theorem from_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k j i : Fin 2) (p q r s t x y : Fin 19) (b c d a l u : Fin 2)
    (prior : Terminal13SevenTenThirteenNoFive.ActualProfile
      width rows base k j i p q r s t x y b c d a l u)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ∃ a9 b9 c9 d9 e8 : Fin 2,
      ActualProfile width rows base k j i p q r s t x y b c d a l u a9 b9 c9 d9 e8 := by
  obtain ⟨af,bf,cf,df,ef,zf,ff,gf,hf,ifin,future⟩ := prior.prior.prior.prior
  have width_ten := prior.prior.prior.width_ten
  have hw : 9≤width := by omega
  have value17 : (rows.getD (base+17) []).getD 6 0=17+zf.val :=
    take_value _ _ 7 6 (by decide) future.late.q17
  have z1 : zf.val=1 := by omega
  have cut17zero : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0 := by
    rcases prior.seventh_ports with low | high
    · omega
    · exact high.2
  have e0 : ef.val=0 := future.late.ecut.trans cut17zero
  have oldSelected := future.early.selected
  rw [←future.zvalue] at oldSelected
  have old := old_ports x.val af.val bf.val cf.val zf.val
    oldSelected prior.prior.source_nine z1
  have cut14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8=1 :=
    future.early.bcut.symm.trans old.1
  have cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=0 :=
    future.early.ccut.symm.trans old.2
  have relation :
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1 →
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0 := by
    intro one19
    have g1 : gf.val=1 := future.late.gcut.trans one19
    have izero := next_relation _ _ _ _ _ future.late.selected z1 e0 g1
    exact future.late.icut.symm.trans izero
  obtain ⟨a9,b9,c9,d9,e8,forward⟩ := early_actual width rows hc base hb hw y
    prior.prior.ninth_bounds.1 prior.prior.ninth_bounds.2 prior.prior.q13_literal
    prior.prior.cut13_eight cut14 cut15 cut17zero
  have selected := refine_actual width rows hc base hb hw y a9 b9 c9 d9 e8 forward relation
  have values := refined_values _ _ _ _ _ selected.1
  have shared13 : a9.val=u.val := forward.acut.trans prior.prior.ucut.symm
  have q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9] := by
    simpa only [selected.2.1] using forward.q17.trans forward.trace.2.2.2
  exact ⟨a9,b9,c9,d9,e8,prior,forward,shared13,selected.1,values.1,
    forward.acut.symm.trans values.2,q17,forward.ecut.symm.trans selected.2.2⟩

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ∃ j i : Fin 2, ∃ p q r s t x y : Fin 19, ∃ b c d a l u a9 b9 c9 d9 e8 : Fin 2,
      ActualProfile width rows base k11 j i p q r s t x y b c d a l u a9 b9 c9 d9 e8 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,prior⟩ :=
    Terminal13SevenTenThirteenNoFive.caps_low11_phase13_seven_ten_thirteen_refined_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨a9,b9,c9,d9,e8,record⟩ := from_profile width rows hc base hb
    k11 j i p q r s t x y b c d a l u prior eighteen
  exact ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,a9,b9,c9,d9,e8,record⟩

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ((rows.getD (base+13) []).getD 8 0=9 ∨
      (rows.getD (base+13) []).getD 8 0=14 ∨
      (rows.getD (base+13) []).getD 8 0=16) ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1 ∧
    (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9] ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,a9,b9,c9,d9,e8,record⟩ :=
    caps_low11_phase13_seven_ten_thirteen_eighteen_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  have values : (rows.getD (base+13) []).getD 8 0=9 ∨
      (rows.getD (base+13) []).getD 8 0=14 ∨
      (rows.getD (base+13) []).getD 8 0=16 := by
    simpa only [record.prior.prior.yval] using record.ninth_values
  exact ⟨values,record.cut13_nine,record.q17,record.cut17_eight⟩

theorem caps_low11_phase13_seven_ten_thirteen_seventh_refined_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    (((rows.getD (base+17) []).getD 6 0=17 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1)) ∨
    ((rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0 ∧
      ((rows.getD (base+13) []).getD 8 0=9 ∨
        (rows.getD (base+13) []).getD 8 0=14 ∨
        (rows.getD (base+13) []).getD 8 0=16) ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1) := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,prior⟩ :=
    Terminal13SevenTenThirteenNoFive.caps_low11_phase13_seven_ten_thirteen_refined_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  rcases prior.seventh_ports with low | high
  · exact Or.inl low
  · obtain ⟨a9,b9,c9,d9,e8,record⟩ := from_profile width rows hc base hb
      k11 j i p q r s t x y b c d a l u prior high.1
    have values : (rows.getD (base+13) []).getD 8 0=9 ∨
        (rows.getD (base+13) []).getD 8 0=14 ∨
        (rows.getD (base+13) []).getD 8 0=16 := by
      simpa only [record.prior.prior.yval] using record.ninth_values
    exact Or.inr ⟨record.q17,record.cut17_eight,values,record.cut13_nine⟩

#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_ports
#print axioms caps_low11_phase13_seven_ten_thirteen_seventh_refined_cover
end W20ScalarT240.Terminal13SevenTenThirteenEighteen
