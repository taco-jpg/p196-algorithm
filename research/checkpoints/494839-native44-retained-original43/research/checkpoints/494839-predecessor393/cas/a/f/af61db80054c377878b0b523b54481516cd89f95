import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenIncomingAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenReturnActual

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteenIncoming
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

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25) :
    (rows.getD (base+s) []).length=width :=
  (edge_ports width (base+s) _ _
    (actual_edge width rows hc (base+s) (phase_lt base s hb hs))).1

private theorem coefficient_bound (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25)
    (i : Nat) (hi : i<width) : (rows.getD (base+s) []).getD i 0≤18 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc (base+s) (phase_lt base s hb hs))
  have ext := take_succ_getD (rows.getD (base+s) []) i (by rw [ports.1]; exact hi)
  exact ports.2.2.1 _ (List.mem_of_mem_take (by rw [ext]; simp))

private theorem carry_bound (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25) (i : Nat) :
    highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) i≤1 :=
  (edge_ports width (base+s) _ _
    (actual_edge width rows hc (base+s) (phase_lt base s hb hs))).2.2.2.2.1 i

private theorem carry_rec (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25)
    (i : Nat) (hi : i<width) :
    highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) i=
      ((rows.getD (base+s) []).getD i 0+
        highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) (i+1))/10 := by
  exact highCarryAt_eq _ _ i (by rw [row_length width rows hc base s hb hs]; exact hi)

private theorem forward_value (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤52)
    (k r i : Nat) (hk : 0<k) (hw : k≤width)
    (hr : r≤k-advance s) (hi : i<r)
    (p : List Nat) (hp : (rows.getD (base+s) []).take k=p) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).getD i 0=(step s p a.val).getD i 0 := by
  obtain ⟨a,acut,forward⟩ := caps_forward_prefix width rows hc base hb s hs k hk hw r hr
  change (rows.getD (base+(s+1)) []).take r=
    (step s ((rows.getD (base+s) []).take k) a.val).take r at forward
  rw [hp] at forward
  have value := take_value _ _ r i hi forward
  exact ⟨a,acut,value.trans (take_getD _ r i hi)⟩

structure NinthProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (a b c : Fin 2) : Prop where
  tval : t.val=(rows.getD (base+17) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9
  q17 : (rows.getD (base+17) []).take 9=source17 t.val
  q18 : (rows.getD (base+18) []).take 9=source18 (next18 t.val a.val)
  q19 : (rows.getD (base+19) []).take 9=
    [6,7,9,11,11,11,16,7,next19 (next18 t.val a.val) b.val]
  selected : NextCases t.val (next18 t.val a.val) (next19 (next18 t.val a.val) b.val)
    a.val b.val c.val

private theorem ninth_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9])
    (q18 : (rows.getD (base+18) []).take 8=[1,15,12,17,3,8,17,9])
    (q19 : (rows.getD (base+19) []).take 8=[6,7,9,11,11,11,16,7])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0)
    (cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=0) :
    ∃ t : Fin 19, ∃ a b c : Fin 2, NinthProfile rows base t a b c := by
  let t : Fin 19 := ⟨(rows.getD (base+17) []).getD 8 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 17 hb (by decide) 8 (by omega))⟩
  have tval : t.val=(rows.getD (base+17) []).getD 8 0 := rfl
  have q17nine : (rows.getD (base+17) []).take 9=source17 t.val := by
    rw [take_succ_getD _ 8 (by rw [row_length width rows hc base 17 hb (by decide)]; omega),q17] <;> rfl
  obtain ⟨a,acut,out17⟩ := forward_value width rows hc base 17 hb (by decide)
    9 9 8 (by decide) hw (by decide) (by decide) _ q17nine
  have uval : (rows.getD (base+18) []).getD 8 0=next18 t.val a.val :=
    out17.trans (next17_value t.val a.val)
  have q18nine : (rows.getD (base+18) []).take 9=source18 (next18 t.val a.val) := by
    rw [take_succ_getD _ 8 (by rw [row_length width rows hc base 18 hb (by decide)]; omega),
      q18,uval] <;> rfl
  obtain ⟨b,bcut,out18⟩ := forward_value width rows hc base 18 hb (by decide)
    9 9 8 (by decide) hw (by decide) (by decide) _ q18nine
  have vval : (rows.getD (base+19) []).getD 8 0=next19 (next18 t.val a.val) b.val :=
    out18.trans (next18_value (next18 t.val a.val) b.val)
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9,
    Nat.lt_succ_of_le (carry_bound width rows hc base 19 hb (by decide) 9)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9 := rfl
  have g17 : (t.val+a.val)/10=0 := by
    have rec17 := carry_rec width rows hc base 17 hb (by decide) 8 (by omega)
    rw [←tval,←acut] at rec17
    exact rec17.symm.trans cut17
  have g18 : (next18 t.val a.val+b.val)/10=0 := by
    have rec18 := carry_rec width rows hc base 18 hb (by decide) 8 (by omega)
    rw [uval,←bcut] at rec18
    exact rec18.symm.trans cut18
  have g19 : (next19 (next18 t.val a.val) b.val+c.val)/10=0 := by
    have rec19 := carry_rec width rows hc base 19 hb (by decide) 8 (by omega)
    rw [vval,←ccut] at rec19
    exact rec19.symm.trans cut19
  have q19nine : (rows.getD (base+19) []).take 9=
      [6,7,9,11,11,11,16,7,next19 (next18 t.val a.val) b.val] := by
    rw [take_succ_getD _ 8 (by rw [row_length width rows hc base 19 hb (by decide)]; omega),
      q19,vval] <;> rfl
  refine ⟨t,a,b,c,?_⟩
  exact { tval := tval
          acut := acut
          bcut := bcut
          ccut := ccut
          q17 := q17nine
          q18 := q18nine
          q19 := q19nine
          selected := next_certificate t a b c g17 g18 g19 }

structure SmallTransport (rows : List (List Nat)) (base : Nat)
    (y z : Fin 19) (a b c d : Fin 2) : Prop where
  yval : y.val=(rows.getD (base+13) []).getD 8 0
  zval : z.val=(rows.getD (base+13) []).getD 9 0
  ycase : y.val=9 ∨ y.val=14
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10
  q13 : (rows.getD (base+13) []).take 10=source13 y.val z.val
  q14 : (rows.getD (base+14) []).take 10=source14 9 (smallU y.val z.val a.val)
  q15 : (rows.getD (base+15) []).take 10=
    source15 0 (smallV (smallU y.val z.val a.val) b.val)
  q16 : (rows.getD (base+16) []).take 10=
    source16 0 (middleW (smallV (smallU y.val z.val a.val) b.val) c.val)
  value17 : (rows.getD (base+17) []).getD 8 0=
    smallT (middleW (smallV (smallU y.val z.val a.val) b.val) c.val) d.val
  gate13 : (z.val+a.val)/10=1
  gate14 : (smallU y.val z.val a.val+b.val)/10=1
  gate15 : (smallV (smallU y.val z.val a.val) b.val+c.val)/10=0
  selected :
    (y.val=9 ∧ LowCases z.val a.val c.val d.val
      (smallT (middleW (smallV (smallU y.val z.val a.val) b.val) c.val) d.val)) ∨
    (y.val=14 ∧ HighCases z.val a.val c.val d.val
      (smallT (middleW (smallV (smallU y.val z.val a.val) b.val) c.val) d.val))

private theorem small_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (y : Fin 19) (yval : y.val=(rows.getD (base+13) []).getD 8 0)
    (hy : y.val=9 ∨ y.val=14)
    (q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,y.val])
    (q14 : (rows.getD (base+14) []).take 9=[17,12,12,16,15,0,18,9,9])
    (q15 : (rows.getD (base+15) []).take 9=[8,11,6,10,13,6,9,9,0])
    (q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,13,18,18,0])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1)
    (cut14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0)
    (target : (rows.getD (base+17) []).getD 8 0=4 ∨
      (rows.getD (base+17) []).getD 8 0=9) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, SmallTransport rows base y z a b c d := by
  let z : Fin 19 := ⟨(rows.getD (base+13) []).getD 9 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 13 hb (by decide) 9 (by omega))⟩
  have zval : z.val=(rows.getD (base+13) []).getD 9 0 := rfl
  have q13ten : (rows.getD (base+13) []).take 10=source13 y.val z.val := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 13 hb (by decide)]; omega),q13] <;> rfl
  obtain ⟨a,acut,out13⟩ := forward_value width rows hc base 13 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ q13ten
  have uval : (rows.getD (base+14) []).getD 9 0=smallU y.val z.val a.val :=
    out13.trans (source13_small_value y.val z.val a.val hy)
  have q14ten : (rows.getD (base+14) []).take 10=source14 9 (smallU y.val z.val a.val) := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 14 hb (by decide)]; omega),q14,uval] <;> rfl
  obtain ⟨b,bcut,out14⟩ := forward_value width rows hc base 14 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ q14ten
  have vval : (rows.getD (base+15) []).getD 9 0=smallV (smallU y.val z.val a.val) b.val :=
    out14.trans (source14_small_value _ _)
  have q15ten : (rows.getD (base+15) []).take 10=
      source15 0 (smallV (smallU y.val z.val a.val) b.val) := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 15 hb (by decide)]; omega),q15,vval] <;> rfl
  obtain ⟨c,ccut,out15⟩ := forward_value width rows hc base 15 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ q15ten
  have wval : (rows.getD (base+16) []).getD 9 0=
      middleW (smallV (smallU y.val z.val a.val) b.val) c.val :=
    out15.trans (source15_value 0 _ _ (Or.inl rfl))
  have q16ten : (rows.getD (base+16) []).take 10=
      source16 0 (middleW (smallV (smallU y.val z.val a.val) b.val) c.val) := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 16 hb (by decide)]; omega),q16,wval] <;> rfl
  obtain ⟨d,dcut,out16⟩ := forward_value width rows hc base 16 hb (by decide)
    10 9 8 (by decide) hw (by decide) (by decide) _ q16ten
  have value17 : (rows.getD (base+17) []).getD 8 0=
      smallT (middleW (smallV (smallU y.val z.val a.val) b.val) c.val) d.val :=
    out16.trans (source16_small_value _ _)
  have g13 : (z.val+a.val)/10=1 := by
    have rec13 := carry_rec width rows hc base 13 hb (by decide) 9 (by omega)
    rw [←zval,←acut] at rec13
    exact rec13.symm.trans cut13
  have g14 : (smallU y.val z.val a.val+b.val)/10=1 := by
    have rec14 := carry_rec width rows hc base 14 hb (by decide) 9 (by omega)
    rw [uval,←bcut] at rec14
    exact rec14.symm.trans cut14
  have g15 : (smallV (smallU y.val z.val a.val) b.val+c.val)/10=0 := by
    have rec15 := carry_rec width rows hc base 15 hb (by decide) 9 (by omega)
    rw [vval,←ccut] at rec15
    exact rec15.symm.trans cut15
  have targets : smallT (middleW (smallV (smallU y.val z.val a.val) b.val) c.val) d.val=4 ∨
      smallT (middleW (smallV (smallU y.val z.val a.val) b.val) c.val) d.val=9 := by
    simpa only [value17] using target
  refine ⟨z,a,b,c,d,?_⟩
  exact { yval := yval
          zval := zval
          ycase := hy
          acut := acut
          bcut := bcut
          ccut := ccut
          dcut := dcut
          q13 := q13ten
          q14 := q14ten
          q15 := q15ten
          q16 := q16ten
          value17 := value17
          gate13 := g13
          gate14 := g14
          gate15 := g15
          selected := small_source y.val z a b c d hy g13 g14 g15 targets }

private theorem sixteen_actual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,16])
    (q14 : (rows.getD (base+14) []).take 9=[17,12,12,16,15,0,18,9,13])
    (q15 : (rows.getD (base+15) []).take 9=[8,11,6,10,13,6,9,9,4])
    (q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,13,18,18,9])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=1)
    (cut16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=1)
    (target : (rows.getD (base+17) []).getD 8 0=4 ∨
      (rows.getD (base+17) []).getD 8 0=9) : False := by
  let z : Fin 19 := ⟨(rows.getD (base+13) []).getD 9 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 13 hb (by decide) 9 (by omega))⟩
  have zval : z.val=(rows.getD (base+13) []).getD 9 0 := rfl
  have q13ten : (rows.getD (base+13) []).take 10=source13 16 z.val := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 13 hb (by decide)]; omega),q13] <;> rfl
  obtain ⟨a,acut,out13⟩ := forward_value width rows hc base 13 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ q13ten
  have uval : (rows.getD (base+14) []).getD 9 0=highU z.val a.val :=
    out13.trans (source13_high_value 16 z.val a.val (Or.inr rfl))
  have q14ten : (rows.getD (base+14) []).take 10=source14 13 (highU z.val a.val) := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 14 hb (by decide)]; omega),q14,uval] <;> rfl
  obtain ⟨b,bcut,out14⟩ := forward_value width rows hc base 14 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ q14ten
  have vval : (rows.getD (base+15) []).getD 9 0=highV (highU z.val a.val) b.val :=
    out14.trans (source14_high_value _ _)
  have q15ten : (rows.getD (base+15) []).take 10=source15 4 (highV (highU z.val a.val) b.val) := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 15 hb (by decide)]; omega),q15,vval] <;> rfl
  obtain ⟨c,ccut,out15⟩ := forward_value width rows hc base 15 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ q15ten
  have wval : (rows.getD (base+16) []).getD 9 0=middleW (highV (highU z.val a.val) b.val) c.val :=
    out15.trans (source15_value 4 _ _ (Or.inr rfl))
  have q16ten : (rows.getD (base+16) []).take 10=
      source16 9 (middleW (highV (highU z.val a.val) b.val) c.val) := by
    rw [take_succ_getD _ 9 (by rw [row_length width rows hc base 16 hb (by decide)]; omega),q16,wval] <;> rfl
  obtain ⟨d,dcut,out16⟩ := forward_value width rows hc base 16 hb (by decide)
    10 9 8 (by decide) hw (by decide) (by decide) _ q16ten
  have value17 : (rows.getD (base+17) []).getD 8 0=
      highT (middleW (highV (highU z.val a.val) b.val) c.val) d.val :=
    out16.trans (source16_high_value _ _)
  have g13 : (z.val+a.val)/10=1 := by
    have rec13 := carry_rec width rows hc base 13 hb (by decide) 9 (by omega)
    rw [←zval,←acut] at rec13
    exact rec13.symm.trans cut13
  have g15 : (highV (highU z.val a.val) b.val+c.val)/10=1 := by
    have rec15 := carry_rec width rows hc base 15 hb (by decide) 9 (by omega)
    rw [vval,←ccut] at rec15
    exact rec15.symm.trans cut15
  have g16 : (middleW (highV (highU z.val a.val) b.val) c.val+d.val)/10=1 := by
    have rec16 := carry_rec width rows hc base 16 hb (by decide) 9 (by omega)
    rw [wval,←dcut] at rec16
    exact rec16.symm.trans cut16
  exact high_impossible z a b c d g13 g15 g16 (by simpa only [value17] using target)

private theorem small_from_prior
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (k j i : Fin 2) (p q r s t x y : Fin 19) (b c d a l u : Fin 2)
    (a9 b9 c9 d9 e8 : Fin 2)
    (prior : Terminal13SevenTenThirteenEighteen.ActualProfile
      width rows base k j i p q r s t x y b c d a l u a9 b9 c9 d9 e8)
    (target : (rows.getD (base+17) []).getD 8 0=4 ∨
      (rows.getD (base+17) []).getD 8 0=9) :
    ∃ z : Fin 19, ∃ a10 b10 c10 d10 : Fin 2,
      SmallTransport rows base y z a10 b10 c10 d10 := by
  have r14 := prior.early.q14.trans prior.early.trace.1
  have r15 := prior.early.q15.trans prior.early.trace.2.1
  have r16 := prior.early.q16.trans prior.early.trace.2.2.1
  rcases prior.selected with selected | selected
  · have q14 : (rows.getD (base+14) []).take 9=[17,12,12,16,15,0,18,9,9] := by
      rcases selected.1 with yy | yy <;> rw [yy,selected.2.1] at r14 <;> exact r14
    have q15 : (rows.getD (base+15) []).take 9=[8,11,6,10,13,6,9,9,0] := by
      rcases selected.1 with yy | yy <;> rw [yy,selected.2.1] at r15 <;> exact r15
    have q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,13,18,18,0] := by
      rcases selected.1 with yy | yy <;>
        rw [yy,selected.2.1,selected.2.2.2] at r16 <;> exact r16
    exact small_actual width rows hc base hb hw y prior.prior.prior.yval
      selected.1 prior.early.q13 q14 q15 q16 prior.cut13_nine
      (prior.early.bcut.symm.trans selected.2.2.1)
      (prior.early.ccut.symm.trans selected.2.2.2) target
  · have q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,16] := by
      simpa only [selected.1] using prior.early.q13
    have q14 : (rows.getD (base+14) []).take 9=[17,12,12,16,15,0,18,9,13] := by
      rw [selected.1,selected.2.1] at r14
      exact r14
    have q15 : (rows.getD (base+15) []).take 9=[8,11,6,10,13,6,9,9,4] := by
      rw [selected.1,selected.2.1] at r15
      exact r15
    have q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,13,18,18,9] := by
      rw [selected.1,selected.2.1,selected.2.2.1] at r16
      exact r16
    exact False.elim (sixteen_actual_excluded width rows hc base hb hw q13 q14 q15 q16
      prior.cut13_nine (prior.early.ccut.symm.trans selected.2.2.1)
      (prior.early.dcut.symm.trans selected.2.2.2) target)

structure IncomingExtension (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s t z : Fin 19) (l n : Fin 2) : Prop where
  tval : t.val=(rows.getD (base+12) []).getD 9 0
  zval : z.val=(rows.getD (base+12) []).getD 10 0
  lcut : l.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10
  ncut : n.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11
  q12 : (rows.getD (base+12) []).take 11=source11 k j i p.val q.val r.val s.val t.val z.val
  q13 : (rows.getD (base+13) []).take 10=image10 k j i p.val q.val r.val s.val t.val z.val n.val
  cut10 : l.val=(z.val+n.val)/10
  tcase : t.val=7 ∨ t.val=16

private theorem incoming_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k j i : Fin 2) (p q r s t x y z : Fin 19) (b c d a l u : Fin 2)
    (a10 b10 c10 d10 : Fin 2)
    (prior : Terminal13SevenTenThirteenIncoming.ActualProfile
      width rows base k j i p q r s t x y b c d a l u)
    (outgoing : SmallTransport rows base y z a10 b10 c10 d10) :
    ∃ R : Fin 19, ∃ n : Fin 2,
      11≤width ∧ IncomingExtension rows base k j i p q r s t R l n ∧
      y.val=14 ∧ z.val≤17 := by
  obtain ⟨oldy,oldin⟩ := prior.prior.incoming
  have image9val :
      (Terminal13SevenTenThirteenIncoming.image9 k j i p.val q.val r.val s.val t.val l.val).getD 8 0=y.val :=
    (take_value _ _ 9 8 (by decide) prior.q13).symm.trans prior.yval.symm
  have source_cases := incoming_ninth_cases k j i p.val q.val r.val s.val t.val l.val
    b.val d.val a.val y.val (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ l.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt)
    oldin.prior.pcase oldin.prior.qcase prior.prior.rcase prior.incoming_ninth prior.cut9
    outgoing.ycase image9val
  have lower := (small_lower y.val z.val a10.val c10.val d10.val _ outgoing.selected).2
  have hw : 11≤width := by
    by_cases enough : 11≤width
    · exact enough
    · have eq10 : width=10 := by have oldwidth := prior.prior.width_ten; omega
      subst width
      have tail12 := caps_scalar_tail 10 rows hc (base+12) (phase_lt base 12 hb (by decide))
      have tail13 := caps_scalar_tail 10 rows hc (base+13) (phase_lt base 13 hb (by decide))
      change (rows.getD (base+12) []).getD 9 0=scalar (base+12) at tail12
      change (rows.getD (base+13) []).getD 9 0=scalar (base+13) at tail13
      have ts : t.val=2 ∨ t.val=7 ∨ t.val=11 ∨ t.val=16 := by
        rcases source_cases with h | h <;> omega
      exact False.elim (physical_ten base t.val z.val hb ts lower
        (prior.tval.trans tail12) (outgoing.zval.trans tail13))
  let R : Fin 19 := ⟨(rows.getD (base+12) []).getD 10 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 12 hb (by decide) 10 (by omega))⟩
  have Rval : R.val=(rows.getD (base+12) []).getD 10 0 := rfl
  have q12eleven : (rows.getD (base+12) []).take 11=
      source11 k j i p.val q.val r.val s.val t.val R.val := by
    rw [take_succ_getD _ 10 (by rw [row_length width rows hc base 12 hb (by decide)]; omega),
      prior.q12] <;> rfl
  obtain ⟨n,nraw,edge12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 11 (by decide) hw 10 (by decide)
  have ncut : n.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 := nraw
  have q13ten : (rows.getD (base+13) []).take 10=
      image10 k j i p.val q.val r.val s.val t.val R.val n.val := by
    change (rows.getD (base+13) []).take 10=
      (step 12 ((rows.getD (base+12) []).take 11) n.val).take 10 at edge12
    simpa only [q12eleven,image10] using edge12
  have cut10 : l.val=(R.val+n.val)/10 := by
    have rec12 := carry_rec width rows hc base 12 hb (by decide) 10 (by omega)
    rw [←Rval,←ncut] at rec12
    exact prior.lcut.trans rec12
  have image10val : (image10 k j i p.val q.val r.val s.val t.val R.val n.val).getD 9 0=z.val :=
    (take_value _ _ 10 9 (by decide) q13ten).symm.trans outgoing.zval.symm
  have bounds : (y.val=9 → z.val≤12) ∧ (y.val=14 → z.val≤17) := by
    have raw := incoming_tenth_upper k j i p.val q.val r.val s.val t.val R.val n.val l.val y.val
      (Nat.le_of_lt_succ l.isLt) cut10 source_cases
    simpa only [image10val] using raw
  have y14 : y.val=14 := by
    rcases outgoing.ycase with yy | yy
    · have upper := bounds.1 yy
      omega
    · exact yy
  have tcase : t.val=7 ∨ t.val=16 := by
    rcases source_cases with h | h
    · omega
    · exact h.2
  refine ⟨R,n,hw,?_,y14,bounds.2 y14⟩
  exact { tval := prior.tval
          zval := Rval
          lcut := prior.lcut
          ncut := ncut
          q12 := q12eleven
          q13 := q13ten
          cut10 := cut10
          tcase := tcase }

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenEighteenReturn.ActualProfile width rows base k11
  width_eleven : 11≤width
  ninth : ∃ t : Fin 19, ∃ a b c : Fin 2, NinthProfile rows base t a b c
  source : ∃ y z : Fin 19, ∃ a b c d : Fin 2, SmallTransport rows base y z a b c d
  incoming : ∃ j i : Fin 2, ∃ p q r s t R : Fin 19, ∃ l n : Fin 2,
    IncomingExtension rows base k11 j i p q r s t R l n
  ninth13 : (rows.getD (base+13) []).getD 8 0=14
  cut13_ten : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0
  correlated :
    ((rows.getD (base+13) []).getD 9 0=15 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0 ∧
      (rows.getD (base+17) []).getD 8 0=4) ∨
    ((rows.getD (base+13) []).getD 9 0=16 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 ∧
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 ∧
      (rows.getD (base+17) []).getD 8 0=9) ∨
    ((rows.getD (base+13) []).getD 9 0=17 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 ∧
      (rows.getD (base+17) []).getD 8 0=4)

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ActualProfile width rows base k11 := by
  have prior := Terminal13SevenTenThirteenEighteenReturn.caps_low11_phase13_seven_ten_thirteen_eighteen_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,a9,b9,c9,d9,e8,old⟩ := prior.prior
  obtain ⟨f,g,h,i7,j7,k7,l7,a5,b5,c5,m6,returned⟩ := prior.future
  have q18 : (rows.getD (base+18) []).take 8=[1,15,12,17,3,8,17,9] :=
    returned.early.q18.trans returned.early.trace.1
  have q19 : (rows.getD (base+19) []).take 8=[6,7,9,11,11,11,16,7] := by
    have fixed := returned.early.q19.trans returned.early.trace.2.1
    simpa only [returned.selected.1,Nat.add_zero] using fixed
  obtain ⟨T,A,B,C,next⟩ := ninth_actual width rows hc base hb
    (Nat.le_trans (by decide) prior.width_ten) old.q17 q18 q19 old.cut17_eight
    (returned.early.fcut.symm.trans returned.selected.1)
    (returned.early.gcut.symm.trans returned.selected.2.1)
  have target : (rows.getD (base+17) []).getD 8 0=4 ∨
      (rows.getD (base+17) []).getD 8 0=9 := by
    simpa only [next.tval] using next.selected.1
  obtain ⟨z,a10,b10,c10,d10,outgoing⟩ := small_from_prior width rows hc base hb prior.width_ten
    k11 j i p q r s t x y b c d a l u a9 b9 c9 d9 e8 old target
  obtain ⟨R,n,hw,extension,y14,zupper⟩ := incoming_actual width rows hc base hb
    k11 j i p q r s t x y z b c d a l u a10 b10 c10 d10 old.prior.prior outgoing
  have high : HighCases z.val a10.val c10.val d10.val
      (smallT (middleW (smallV (smallU y.val z.val a10.val) b10.val) c10.val) d10.val) := by
    rcases outgoing.selected with h | h
    · exact False.elim ((by decide : ¬((9 : Nat)=14)) (h.1.symm.trans y14))
    · exact h.2
  have refined := high_refined z.val a10.val c10.val d10.val _ zupper high
  have a10zero : a10.val=0 := by
    rcases refined with h | h | h <;> exact h.2.1
  have correlated :
      ((rows.getD (base+13) []).getD 9 0=15 ∧
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0 ∧
        (rows.getD (base+17) []).getD 8 0=4) ∨
      ((rows.getD (base+13) []).getD 9 0=16 ∧
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 ∧
        highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 ∧
        (rows.getD (base+17) []).getD 8 0=9) ∨
      ((rows.getD (base+13) []).getD 9 0=17 ∧
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 ∧
        (rows.getD (base+17) []).getD 8 0=4) := by
    rcases refined with h | h | h
    · exact Or.inl ⟨outgoing.zval.symm.trans h.1,
        outgoing.ccut.symm.trans h.2.2.1,outgoing.value17.trans h.2.2.2⟩
    · exact Or.inr (Or.inl ⟨outgoing.zval.symm.trans h.1,
        outgoing.ccut.symm.trans h.2.2.1,outgoing.dcut.symm.trans h.2.2.2.1,
        outgoing.value17.trans h.2.2.2.2⟩)
    · exact Or.inr (Or.inr ⟨outgoing.zval.symm.trans h.1,
        outgoing.ccut.symm.trans h.2.2.1,outgoing.value17.trans h.2.2.2⟩)
  exact { prior := prior
          width_eleven := hw
          ninth := ⟨T,A,B,C,next⟩
          source := ⟨y,z,a10,b10,c10,d10,outgoing⟩
          incoming := ⟨j,i,p,q,r,s,t,R,l,n,extension⟩
          ninth13 := outgoing.yval.symm.trans y14
          cut13_ten := outgoing.acut.symm.trans a10zero
          correlated := correlated }

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_incoming_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    11≤width ∧
    (rows.getD (base+13) []).getD 8 0=14 ∧
    ((rows.getD (base+13) []).getD 9 0=15 ∨
      (rows.getD (base+13) []).getD 9 0=16 ∨
      (rows.getD (base+13) []).getD 9 0=17) ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0 ∧
    ((rows.getD (base+17) []).getD 8 0=4 ∨ (rows.getD (base+17) []).getD 8 0=9) ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=0 ∧
    highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9=0 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=0 ∧
    (rows.getD (base+18) []).take 9=[1,15,12,17,3,8,17,9,9] ∧
    (rows.getD (base+19) []).take 9=[6,7,9,11,11,11,16,7,9] ∧
    ((rows.getD (base+12) []).getD 9 0=7 ∨ (rows.getD (base+12) []).getD 9 0=16) := by
  have record := caps_low11_phase13_seven_ten_thirteen_eighteen_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  obtain ⟨T,A,B,C,next⟩ := record.ninth
  obtain ⟨j,i,p,q,r,s,t,R,l,n,extension⟩ := record.incoming
  have zvalues : (rows.getD (base+13) []).getD 9 0=15 ∨
      (rows.getD (base+13) []).getD 9 0=16 ∨ (rows.getD (base+13) []).getD 9 0=17 := by
    rcases record.correlated with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have tvalues : (rows.getD (base+17) []).getD 8 0=4 ∨
      (rows.getD (base+17) []).getD 8 0=9 := by
    simpa only [next.tval] using next.selected.1
  have q18 : (rows.getD (base+18) []).take 9=[1,15,12,17,3,8,17,9,9] := by
    have h := next.q18
    rw [next.selected.2.2.2.2.1] at h
    exact h
  have q19 : (rows.getD (base+19) []).take 9=[6,7,9,11,11,11,16,7,9] := by
    simpa only [next.selected.2.2.2.2.2] using next.q19
  have tsource : (rows.getD (base+12) []).getD 9 0=7 ∨
      (rows.getD (base+12) []).getD 9 0=16 := by
    simpa only [extension.tval] using extension.tcase
  exact ⟨record.width_eleven,record.ninth13,zvalues,record.cut13_ten,tvalues,
    next.acut.symm.trans next.selected.2.1,
    next.bcut.symm.trans next.selected.2.2.1,
    next.ccut.symm.trans next.selected.2.2.2.1,q18,q19,tsource⟩

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_source_correlations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ((rows.getD (base+13) []).getD 9 0=15 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0 ∧
      (rows.getD (base+17) []).getD 8 0=4) ∨
    ((rows.getD (base+13) []).getD 9 0=16 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 ∧
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 ∧
      (rows.getD (base+17) []).getD 8 0=9) ∨
    ((rows.getD (base+13) []).getD 9 0=17 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 ∧
      (rows.getD (base+17) []).getD 8 0=4) := by
  exact (caps_low11_phase13_seven_ten_thirteen_eighteen_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen).correlated

#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_incoming_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_incoming_ports
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_source_correlations
end W20ScalarT240.Terminal13SevenTenThirteenEighteenIncoming
