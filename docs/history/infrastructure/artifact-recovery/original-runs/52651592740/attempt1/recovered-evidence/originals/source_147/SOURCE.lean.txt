import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenSeventeenAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenIncomingActual
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteenSeventeen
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

private theorem append_value
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base s : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25)
    (n : Nat) (hw : n<width) (p : List Nat) (v : Nat)
    (hp : (rows.getD (base+s) []).take n=p)
    (hv : (rows.getD (base+s) []).getD n 0=v) :
    (rows.getD (base+s) []).take (n+1)=p ++ [v] := by
  rw [take_succ_getD _ n (by rw [row_length width rows hc base s hb hs]; exact hw),hp,hv]


structure LateProfile (rows : List (List Nat)) (base : Nat)
    (r t : Fin 19) (a b c : Fin 2) : Prop where
  rval : r.val=(rows.getD (base+17) []).getD 8 0
  tval : t.val=(rows.getD (base+17) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10
  q17 : (rows.getD (base+17) []).take 10=q17 r.val t.val
  q18 : (rows.getD (base+18) []).take 10=q18 (late18 r.val t.val a.val)
  q19 : (rows.getD (base+19) []).take 10=
    [6,7,9,11,11,11,16,7,9,late19 (late18 r.val t.val a.val) b.val]
  selected : LateCases r.val t.val a.val b.val c.val
    (late18 r.val t.val a.val) (late19 (late18 r.val t.val a.val) b.val)

private theorem late_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (prior : Terminal13SevenTenThirteenEighteenIncoming.ActualProfile width rows base k11) :
    ∃ r t : Fin 19, ∃ a b c : Fin 2, LateProfile rows base r t a b c := by
  have hw : 10≤width := by have h:=prior.width_eleven; omega
  obtain ⟨r,a9,b9,c9,old⟩ := prior.ninth
  let t : Fin 19 := ⟨(rows.getD (base+17) []).getD 9 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 17 hb (by decide) 9 (by omega))⟩
  have tval : t.val=(rows.getD (base+17) []).getD 9 0 := rfl
  have new17 : (rows.getD (base+17) []).take 10=q17 r.val t.val :=
    append_value width rows hc base 17 hb (by decide) 9 (by omega) _ _ old.q17 tval.symm
  obtain ⟨a,acut,out17⟩ := forward_value width rows hc base 17 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ new17
  have uval : (rows.getD (base+18) []).getD 9 0=late18 r.val t.val a.val :=
    out17.trans (late17_value _ _ _ old.selected.1)
  have old18 : (rows.getD (base+18) []).take 9=
      Terminal13SevenTenThirteenEighteenIncoming.source18 9 := by
    simpa only [old.selected.2.2.2.2.1] using old.q18
  have new18 : (rows.getD (base+18) []).take 10=q18 (late18 r.val t.val a.val) :=
    append_value width rows hc base 18 hb (by decide) 9 (by omega) _ _ old18 uval
  obtain ⟨b,bcut,out18⟩ := forward_value width rows hc base 18 hb (by decide)
    10 10 9 (by decide) hw (by decide) (by decide) _ new18
  have vval : (rows.getD (base+19) []).getD 9 0=late19 (late18 r.val t.val a.val) b.val :=
    out18.trans (late18_value _ _)
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10,
    Nat.lt_succ_of_le (carry_bound width rows hc base 19 hb (by decide) 10)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10 := rfl
  have g17 : (t.val+a.val)/10=0 := by
    have h:=carry_rec width rows hc base 17 hb (by decide) 9 (by omega)
    rw [←tval,←acut] at h
    exact h.symm.trans (old.acut.symm.trans old.selected.2.1)
  have g18 : (late18 r.val t.val a.val+b.val)/10=0 := by
    have h:=carry_rec width rows hc base 18 hb (by decide) 9 (by omega)
    rw [uval,←bcut] at h
    exact h.symm.trans (old.bcut.symm.trans old.selected.2.2.1)
  have g19 : (late19 (late18 r.val t.val a.val) b.val+c.val)/10=0 := by
    have h:=carry_rec width rows hc base 19 hb (by decide) 9 (by omega)
    rw [vval,←ccut] at h
    exact h.symm.trans (old.ccut.symm.trans old.selected.2.2.2.1)
  have old19 : (rows.getD (base+19) []).take 9=[6,7,9,11,11,11,16,7,9] := by
    simpa only [old.selected.2.2.2.2.2] using old.q19
  have new19 : (rows.getD (base+19) []).take 10=
      [6,7,9,11,11,11,16,7,9,late19 (late18 r.val t.val a.val) b.val] :=
    append_value width rows hc base 19 hb (by decide) 9 (by omega) _ _ old19 vval
  exact ⟨r,t,a,b,c,{
    rval := old.tval
    tval := tval
    acut := acut
    bcut := bcut
    ccut := ccut
    q17 := new17
    q18 := new18
    q19 := new19
    selected := late_certificate _ t a b c old.selected.1 g17 g18 g19 }⟩


structure SourceProfile (rows : List (List Nat)) (base : Nat)
    (z y : Fin 19) (a b c d : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+13) []).getD 9 0
  yval : y.val=(rows.getD (base+13) []).getD 10 0
  zcase : z.val=15 ∨ z.val=16 ∨ z.val=17
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 11
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11
  q13 : (rows.getD (base+13) []).take 11=q13 z.val y.val
  q14 : (rows.getD (base+14) []).take 11=q14 z.val (U y.val a.val)
  q15 : (rows.getD (base+15) []).take 11=q15 z.val (V z.val (U y.val a.val) b.val)
  q16 : (rows.getD (base+16) []).take 11=q16 z.val (W (V z.val (U y.val a.val) b.val) c.val)
  value17 : (rows.getD (base+17) []).getD 9 0=T z.val (W (V z.val (U y.val a.val) b.val) c.val) d.val
  gate13 : (y.val+a.val)/10=0
  gate15 : (V z.val (U y.val a.val) b.val+c.val)/10=
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10
  gate16 : (W (V z.val (U y.val a.val) b.val) c.val+d.val)/10=
    highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10

private theorem source_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 11≤width)
    (z : Fin 19) (zval : z.val=(rows.getD (base+13) []).getD 9 0)
    (zz : z.val=15 ∨ z.val=16 ∨ z.val=17)
    (old13 : (rows.getD (base+13) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source13 14 z.val)
    (old14 : (rows.getD (base+14) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source14 9 (top14 z.val))
    (old15 : (rows.getD (base+15) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source15 0 (top15 z.val))
    (old16 : (rows.getD (base+16) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source16 0 (top16 z.val))
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, SourceProfile rows base z y a b c d := by
  let y : Fin 19 := ⟨(rows.getD (base+13) []).getD 10 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 13 hb (by decide) 10 (by omega))⟩
  have yval : y.val=(rows.getD (base+13) []).getD 10 0 := rfl
  have new13 : (rows.getD (base+13) []).take 11=q13 z.val y.val :=
    append_value width rows hc base 13 hb (by decide) 10 (by omega) _ _ old13 yval.symm
  obtain ⟨a,acut,out13⟩ := forward_value width rows hc base 13 hb (by decide)
    11 11 10 (by decide) hw (by decide) (by decide) _ new13
  have uval : (rows.getD (base+14) []).getD 10 0=U y.val a.val :=
    out13.trans (source13_value z.val y.val a.val zz)
  have new14 : (rows.getD (base+14) []).take 11=q14 z.val (U y.val a.val) :=
    append_value width rows hc base 14 hb (by decide) 10 (by omega) _ _ old14 uval
  obtain ⟨b,bcut,out14⟩ := forward_value width rows hc base 14 hb (by decide)
    11 11 10 (by decide) hw (by decide) (by decide) _ new14
  have vval : (rows.getD (base+15) []).getD 10 0=V z.val (U y.val a.val) b.val :=
    out14.trans (source14_value z.val (U y.val a.val) b.val zz)
  have new15 : (rows.getD (base+15) []).take 11=q15 z.val (V z.val (U y.val a.val) b.val) :=
    append_value width rows hc base 15 hb (by decide) 10 (by omega) _ _ old15 vval
  obtain ⟨c,ccut,out15⟩ := forward_value width rows hc base 15 hb (by decide)
    11 11 10 (by decide) hw (by decide) (by decide) _ new15
  have wval : (rows.getD (base+16) []).getD 10 0=W (V z.val (U y.val a.val) b.val) c.val :=
    out15.trans (source15_value z.val (V z.val (U y.val a.val) b.val) c.val zz)
  have new16 : (rows.getD (base+16) []).take 11=q16 z.val (W (V z.val (U y.val a.val) b.val) c.val) :=
    append_value width rows hc base 16 hb (by decide) 10 (by omega) _ _ old16 wval
  obtain ⟨d,dcut,out16⟩ := forward_value width rows hc base 16 hb (by decide)
    11 10 9 (by decide) hw (by decide) (by decide) _ new16
  have value17 : (rows.getD (base+17) []).getD 9 0=T z.val (W (V z.val (U y.val a.val) b.val) c.val) d.val :=
    out16.trans (source16_value z.val (W (V z.val (U y.val a.val) b.val) c.val) d.val zz)
  have g13 : (y.val+a.val)/10=0 := by
    have h:=carry_rec width rows hc base 13 hb (by decide) 10 (by omega)
    rw [←yval,←acut] at h
    exact h.symm.trans cut13
  have g15 : (V z.val (U y.val a.val) b.val+c.val)/10=
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 := by
    have h:=carry_rec width rows hc base 15 hb (by decide) 10 (by omega)
    rw [vval,←ccut] at h
    exact h.symm
  have g16 : (W (V z.val (U y.val a.val) b.val) c.val+d.val)/10=
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 := by
    have h:=carry_rec width rows hc base 16 hb (by decide) 10 (by omega)
    rw [wval,←dcut] at h
    exact h.symm
  exact ⟨y,a,b,c,d,{
    zval := zval
    yval := yval
    zcase := zz
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q13 := new13
    q14 := new14
    q15 := new15
    q16 := new16
    value17 := value17
    gate13 := g13
    gate15 := g15
    gate16 := g16 }⟩

private theorem prepare_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (prior : Terminal13SevenTenThirteenEighteenIncoming.ActualProfile width rows base k11) :
    ∃ z y : Fin 19, ∃ a b c d : Fin 2, SourceProfile rows base z y a b c d := by
  obtain ⟨oldy,z,A,B,C,D,old⟩ := prior.source
  have yy : oldy.val=14 := old.yval.trans prior.ninth13
  have aa : A.val=0 := old.acut.trans prior.cut13_ten
  have bs : (z.val=15 ∧ C.val=0) ∨ (z.val=16 ∧ C.val=1) ∨ (z.val=17 ∧ C.val=1) := by
    have h:=prior.correlated
    rw [←old.zval,←old.ccut] at h
    rcases h with h | h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.1,h.2.1⟩)
  have zz : z.val=15 ∨ z.val=16 ∨ z.val=17 := by
    rcases bs with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have literal:=old_rows z.val B C.val bs
  have h13 : (rows.getD (base+13) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source13 14 z.val := by
    simpa only [yy] using old.q13
  have h14 : (rows.getD (base+14) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source14 9 (top14 z.val) := by
    simpa only [yy,aa,literal.1] using old.q14
  have h15 : (rows.getD (base+15) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source15 0 (top15 z.val) := by
    simpa only [yy,aa,literal.2.1] using old.q15
  have h16 : (rows.getD (base+16) []).take 10=Terminal13SevenTenThirteenEighteenIncoming.source16 0 (top16 z.val) := by
    simpa only [yy,aa,literal.2.2] using old.q16
  obtain ⟨y,a,b,c,d,outgoing⟩ := source_actual width rows hc base hb prior.width_eleven
    z old.zval zz h13 h14 h15 h16 prior.cut13_ten
  exact ⟨z,y,a,b,c,d,outgoing⟩


structure TwelfthProfile (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s t R S : Fin 19) (l n P : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenEighteenIncoming.IncomingExtension rows base k j i p q r s t R l n
  sval : S.val=(rows.getD (base+12) []).getD 11 0
  pcut : P.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 12
  q12 : (rows.getD (base+12) []).take 12=source12 k j i p.val q.val r.val s.val t.val R.val S.val
  q13 : (rows.getD (base+13) []).take 11=image11 k j i p.val q.val r.val s.val t.val R.val S.val P.val
  cut11 : n.val=(S.val+P.val)/10

private theorem twelfth_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (k j i : Fin 2) (p q r s t R : Fin 19) (l n : Fin 2)
    (old : Terminal13SevenTenThirteenEighteenIncoming.IncomingExtension rows base k j i p q r s t R l n)
    (rs : R.val=9 ∨ R.val=18) :
    ∃ S : Fin 19, ∃ P : Fin 2, 12≤width ∧ TwelfthProfile rows base k j i p q r s t R S l n P := by
  have hw : 12≤width := by
    by_cases enough : 12≤width
    · exact enough
    · have eq11 : width=11 := by omega
      subst width
      have tail12:=caps_scalar_tail 11 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 10 0=scalar (base+12) at tail12
      exact False.elim (physical_eleven base R.val hb rs (old.zval.trans tail12))
  let S : Fin 19 := ⟨(rows.getD (base+12) []).getD 11 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 12 hb (by decide) 11 (by omega))⟩
  have sval : S.val=(rows.getD (base+12) []).getD 11 0 := rfl
  have new12 : (rows.getD (base+12) []).take 12=source12 k j i p.val q.val r.val s.val t.val R.val S.val :=
    append_value width rows hc base 12 hb (by decide) 11 (by omega) _ _ old.q12 sval.symm
  obtain ⟨P,praw,edge12⟩ := caps_forward_prefix width rows hc base hb 12 (by decide)
    12 (by decide) hw 11 (by decide)
  have pcut : P.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 12 := praw
  have new13 : (rows.getD (base+13) []).take 11=image11 k j i p.val q.val r.val s.val t.val R.val S.val P.val := by
    change (rows.getD (base+13) []).take 11=(step 12 ((rows.getD (base+12) []).take 12) P.val).take 11 at edge12
    simpa only [new12,image11] using edge12
  have cut11 : n.val=(S.val+P.val)/10 := by
    have h:=carry_rec width rows hc base 12 hb (by decide) 11 (by omega)
    rw [←sval,←pcut] at h
    exact old.ncut.trans h
  exact ⟨S,P,hw,{ prior:=old, sval:=sval, pcut:=pcut, q12:=new12, q13:=new13, cut11:=cut11 }⟩

private theorem old_image_value
    (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s t R : Fin 19) (l n : Fin 2)
    (old : Terminal13SevenTenThirteenEighteenIncoming.IncomingExtension rows base k j i p q r s t R l n) :
    (R.val+(t.val+low9 p.val q.val r.val s.val i.val)/10)%10+
      (t.val+l.val)%10=(rows.getD (base+13) []).getD 9 0 := by
  have value:=(take_value _ _ 10 9 (by decide) old.q13).symm
  rw [Terminal13SevenTenThirteenEighteenIncoming.image10_value,←old.cut10] at value
  exact value

private theorem sixteen_actual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (k j i : Fin 2) (p q r s t R : Fin 19) (l n : Fin 2)
    (old : Terminal13SevenTenThirteenEighteenIncoming.IncomingExtension rows base k j i p q r s t R l n)
    (value16 : (rows.getD (base+13) []).getD 9 0=16)
    (upper : (rows.getD (base+13) []).getD 10 0≤7) : False := by
  have lowb:=low9_bound p.val q.val r.val s.val i.val
    (Nat.le_of_lt_succ p.isLt) (Nat.le_of_lt_succ q.isLt) (Nat.le_of_lt_succ r.isLt)
    (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ i.isLt)
  have selected:=incoming_sixteen t.val R.val l.val n.val (low9 p.val q.val r.val s.val i.val)
    (Nat.le_of_lt_succ R.isLt) (Nat.le_of_lt_succ l.isLt) (Nat.le_of_lt_succ n.isLt)
    lowb old.tcase old.cut10 ((old_image_value rows base k j i p q r s t R l n old).trans value16)
  have rs : R.val=9 ∨ R.val=18 := by
    rcases selected with h | h
    · exact Or.inl h.2.1
    · exact Or.inr h.1
  obtain ⟨S,P,hw,ext⟩ := twelfth_actual width rows hc base hb hw11 k j i p q r s t R l n old rs
  have value:=(take_value _ _ 11 10 (by decide) ext.q13).symm
  rw [image11_value,←ext.cut11] at value
  have ports : (R.val=9 ∧ n.val=0) ∨ R.val=18 := by
    rcases selected with h | h
    · exact Or.inl ⟨h.2.1,h.2.2.2⟩
    · exact Or.inr h.1
  have lower:=sixteen_incoming_lower R.val n.val
    ((S.val+(R.val+(t.val+low9 p.val q.val r.val s.val i.val)/10)/10)%10)
    (Nat.le_of_lt_succ n.isLt) ports
  rw [value] at lower
  omega



private theorem phases_sixteen (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+16)-1=base+15 ∧
    ((base+15)+1)%240=base+16 ∧ ((base+16)+1)%240=base+17 ∧
    clock ((base+16)-1)=0 ∧ advance ((base+16)-1)≠1 ∧
    clock (base+16)=1 ∧ advance (base+16)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem low_fifteen (l : Nat) (hl : l≤1) :
    (norm [8,11,6,10,13,6,9,9,0,6,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem low_sixteen (l : Nat) (hl : l≤1) :
    (norm [17,2,14,1,7,13,18,18,0,13,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem high_dead_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 11≤width)
    (q15 : (rows.getD (base+15) []).take 11=[8,11,6,10,13,6,9,9,0,6,9])
    (q16 : (rows.getD (base+16) []).take 11=[17,2,14,1,7,13,18,18,0,13,9])
    (a : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1)
    (b : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11=1)
    (c : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1) : False := by
  rcases phases_sixteen base hb with ⟨prev,next15,next16,cl15,ad15,cl16,ad16⟩
  have ea:=actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide))
  have eb:=actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide))
  rw [next15] at ea
  rw [next16] at eb
  have ea' : edgeB width ((base+16)-1) (rows.getD (base+15) []) (rows.getD (base+16) [])=true := by
    simpa only [prev] using ea
  have la : lowCarryAt (rows.getD (base+15) []) (leftLow (base+15) (cut (base+15))) 11=0 := by
    change (norm ((rows.getD (base+15) []).take 11) _).2=0
    rw [q15]
    exact low_fifteen _ (leftLow_le_one _ _)
  have lb : lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 11=1 := by
    change (norm ((rows.getD (base+16) []).take 11) _).2=1
    rw [q16]
    exact low_sixteen _ (leftLow_le_one _ _)
  have value16 : (rows.getD (base+16) []).getD 10 0=9 :=
    take_value _ _ 11 10 (by decide) q16
  have previous : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 := by
    rw [highDigitAt_eq _ _ 10 (by rw [row_length width rows hc base 16 hb (by decide)]; omega),
      value16,b]
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+16)
    (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])
    ea' eb cl15 ad15 cl16 ad16 11 (by decide) hw
    (by simpa only [prev] using la) (by simpa only [prev] using a)
    lb b (by simpa only [next16] using c) previous

private theorem phases_fourteen (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+14)-1=base+13 ∧
    ((base+13)+1)%240=base+14 ∧ ((base+14)+1)%240=base+15 ∧
    clock ((base+14)-1)=0 ∧ advance ((base+14)-1)≠1 ∧
    clock (base+14)=1 ∧ advance (base+14)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem low_fourteen (l : Nat) (hl : l≤1) :
    (norm [17,12,12,16,15,0,18,9,9,15,8,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem shifted_fourteen_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 12≤width)
    (q14 : (rows.getD (base+14) []).take 12=[17,12,12,16,15,0,18,9,9,15,8,9])
    (b : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12=1)
    (c : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12=1) : False := by
  rcases phases_fourteen base hb with ⟨prev,next13,next14,cl13,ad13,cl14,ad14⟩
  have ea:=actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide))
  have eb:=actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide))
  rw [next13] at ea
  rw [next14] at eb
  have ea' : edgeB width ((base+14)-1) (rows.getD (base+13) []) (rows.getD (base+14) [])=true := by
    simpa only [prev] using ea
  have lo : lowCarryAt (rows.getD (base+14) []) (leftLow (base+14) (cut (base+14))) 12=0 := by
    change (norm ((rows.getD (base+14) []).take 12) _).2=0
    rw [q14]
    exact low_fourteen _ (leftLow_le_one _ _)
  have value14 : (rows.getD (base+14) []).getD 11 0=9 :=
    take_value _ _ 12 11 (by decide) q14
  have previous : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 11=0 := by
    rw [highDigitAt_eq _ _ 11 (by rw [row_length width rows hc base 14 hb (by decide)]; omega),
      value14,b]
  exact ShiftedColumnTrap.shifted_no_trap width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    ea' eb cl13 ad13 cl14 ad14 12 (by decide) hw lo b
    (by simpa only [next14] using c) previous



private theorem two_cases : ∀ m : Fin 2, m=0 ∨ m=1 := by decide +kernel

private theorem high_fourteen_actual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 12≤width)
    (m : Fin 2)
    (old14 : (rows.getD (base+14) []).take 11=q14 17 (8+9*m.val))
    (old15 : (rows.getD (base+15) []).take 11=q15 17 14)
    (old16 : (rows.getD (base+16) []).take 11=q16 17 9)
    (old15cut : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1)
    (old16cut : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11=1)
    (old17cut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1) : False := by
  let u : Fin 19 := ⟨(rows.getD (base+14) []).getD 11 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 14 hb (by decide) 11 (by omega))⟩
  have uval : u.val=(rows.getD (base+14) []).getD 11 0 := rfl
  have new14 : (rows.getD (base+14) []).take 12=q14 17 (8+9*m.val) ++ [u.val] :=
    append_value width rows hc base 14 hb (by decide) 11 (by omega) _ _ old14 uval.symm
  obtain ⟨b,bcut,out14⟩ := forward_value width rows hc base 14 hb (by decide)
    12 12 11 (by decide) hw (by decide) (by decide) _ new14
  let v : Fin 19 := ⟨(rows.getD (base+15) []).getD 11 0,
    Nat.lt_succ_of_le (coefficient_bound width rows hc base 15 hb (by decide) 11 (by omega))⟩
  have vval : v.val=(rows.getD (base+15) []).getD 11 0 := rfl
  have vexpr : v.val=last14 m.val u.val b.val := vval.trans (out14.trans (high14_value m u.val b.val))
  have new15 : (rows.getD (base+15) []).take 12=q15 17 14 ++ [v.val] :=
    append_value width rows hc base 15 hb (by decide) 11 (by omega) _ _ old15 vval.symm
  obtain ⟨c,ccut,out15⟩ := forward_value width rows hc base 15 hb (by decide)
    12 12 11 (by decide) hw (by decide) (by decide) _ new15
  have wval : (rows.getD (base+16) []).getD 11 0=last15 v.val c.val :=
    out15.trans (high15_value v.val c.val)
  have new16 : (rows.getD (base+16) []).take 12=q16 17 9 ++ [last15 v.val c.val] :=
    append_value width rows hc base 16 hb (by decide) 11 (by omega) _ _ old16 wval
  obtain ⟨d,dcut,out16⟩ := forward_value width rows hc base 16 hb (by decide)
    12 11 10 (by decide) hw (by decide) (by decide) _ new16
  have tval : (rows.getD (base+17) []).getD 10 0=last16 (last15 v.val c.val) d.val :=
    out16.trans (high16_value (last15 v.val c.val) d.val)
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11,
    Nat.lt_succ_of_le (carry_bound width rows hc base 17 hb (by decide) 11)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11 := rfl
  have g15 : (v.val+c.val)/10=1 := by
    have h:=carry_rec width rows hc base 15 hb (by decide) 11 (by omega)
    rw [←vval,←ccut] at h
    exact h.symm.trans old15cut
  have g16 : (last15 v.val c.val+d.val)/10=1 := by
    have h:=carry_rec width rows hc base 16 hb (by decide) 11 (by omega)
    rw [wval,←dcut] at h
    exact h.symm.trans old16cut
  have g17 : (last16 (last15 v.val c.val) d.val+e.val)/10=1 := by
    have h:=carry_rec width rows hc base 17 hb (by decide) 10 (by omega)
    rw [tval,←ecut] at h
    exact h.symm.trans old17cut
  have selected:=high_target v c d e g15 g16 g17
  rcases two_cases m with rfl | rfl
  · have middle : last14 0 u.val b.val=18 := vexpr.symm.trans selected.1
    have forced:=high_middle_zero u b middle
    have literal : (rows.getD (base+14) []).take 12=[17,12,12,16,15,0,18,9,9,15,8,9] := by
      simpa only [forced.1] using new14
    exact shifted_fourteen_actual width rows hc base hb hw literal
      (bcut.symm.trans forced.2) (ccut.symm.trans selected.2)
  · have upper:=high_middle_one u b
    have equal : last14 1 u.val b.val=18 := vexpr.symm.trans selected.1
    omega



private theorem source_seventeen_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (prior : Terminal13SevenTenThirteenEighteenIncoming.ActualProfile width rows base k11)
    (z y r t : Fin 19) (a b c d A B C : Fin 2)
    (src : SourceProfile rows base z y a b c d)
    (late : LateProfile rows base r t A B C) : z.val=17 := by
  have ports:=prior.correlated
  rw [←src.zval,←late.rval] at ports
  rcases src.zcase with z15 | z16 | z17
  · have h15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0 := by
      rcases ports with h | h | h <;> omega
    have r4 : r.val=4 := by rcases ports with h | h | h <;> omega
    have t4 : t.val=4 := by rcases late.selected.1 with h | h <;> omega
    have gate : (V 15 (U y.val a.val) b.val+c.val)/10=0 := by
      simpa only [z15] using src.gate15.trans h15
    have target : T 15 (W (V 15 (U y.val a.val) b.val) c.val) d.val=4 := by
      simpa only [z15] using src.value17.symm.trans (late.tval.symm.trans t4)
    exact False.elim (fifteen_excluded y a b c d src.gate13 gate target)
  · have h15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 := by
      rcases ports with h | h | h <;> omega
    have h16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 := by
      rcases ports with h | h | h <;> omega
    have gate15 : (V 16 (U y.val a.val) b.val+c.val)/10=1 := by
      simpa only [z16] using src.gate15.trans h15
    have gate16 : (W (V 16 (U y.val a.val) b.val) c.val+d.val)/10=0 := by
      simpa only [z16] using src.gate16.trans h16
    have lower:=sixteen_lower (W (V 16 (U y.val a.val) b.val) c.val) d.val gate16
    have value : t.val=T 16 (W (V 16 (U y.val a.val) b.val) c.val) d.val := by
      simpa only [z16] using late.tval.trans src.value17
    rw [←value] at lower
    have t9 : t.val=9 := by
      rcases late.selected.1 with h | h
      · omega
      · rcases h.2.1 with h4 | h9 <;> omega
    have target : T 16 (W (V 16 (U y.val a.val) b.val) c.val) d.val=9 :=
      value.symm.trans t9
    have selected:=sixteen_cases y a b c d src.gate13 gate15 gate16 target
    have upper : (rows.getD (base+13) []).getD 10 0≤7 := by
      rw [←src.yval]
      rcases selected.1 with h | h <;> omega
    obtain ⟨j,i,p,q,s0,s1,s2,R,l,n,old⟩ := prior.incoming
    exact False.elim (sixteen_actual_excluded width rows hc base hb prior.width_eleven
      k11 j i p q s0 s1 s2 R l n old (src.zval.symm.trans z16) upper)
  · exact z17

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenEighteenIncoming.ActualProfile width rows base k11
  width_twelve : 12≤width
  late : ∃ r t : Fin 19, ∃ a b c : Fin 2, LateProfile rows base r t a b c
  source : ∃ z y : Fin 19, ∃ a b c d : Fin 2, SourceProfile rows base z y a b c d
  incoming : ∃ j i : Fin 2, ∃ p q r s t R S : Fin 19, ∃ l n P : Fin 2,
    TwelfthProfile rows base k11 j i p q r s t R S l n P
  tenth13 : (rows.getD (base+13) []).getD 9 0=17
  source_pairs :
    ((rows.getD (base+13) []).getD 10 0=1 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 ∧
      (rows.getD (base+12) []).getD 11 0=11) ∨
    ((rows.getD (base+13) []).getD 10 0=6 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 ∧
      (rows.getD (base+12) []).getD 11 0=16)
  q15 : (rows.getD (base+15) []).take 11=[8,11,6,10,13,6,9,9,0,6,10]
  q16 : (rows.getD (base+16) []).take 11=[17,2,14,1,7,13,18,18,0,13,0]
  cut15_eleven : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0
  cut16_ten : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0
  tenth17 : (rows.getD (base+17) []).getD 9 0=4
  cut17_ten : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1
  q18 : (rows.getD (base+18) []).take 10=[1,15,12,17,3,8,17,9,9,9]
  q19 : (rows.getD (base+19) []).take 10=[6,7,9,11,11,11,16,7,9,9]
  cut18_ten : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10=0
  cut19_ten : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0
  tenth12 : (rows.getD (base+12) []).getD 9 0=7
  eleventh12 : (rows.getD (base+12) []).getD 10 0=9
  cut12_ten : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=1
  cut12_eleven : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=1



private theorem refine_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (prior : Terminal13SevenTenThirteenEighteenIncoming.ActualProfile width rows base k11) :
    ActualProfile width rows base k11 := by
  obtain ⟨r,t,A,B,C,late⟩ := late_actual width rows hc base hb k11 prior
  obtain ⟨z,y,a,b,c,d,src⟩ := prepare_source width rows hc base hb k11 prior
  have z17:=source_seventeen_actual width rows hc base hb k11 prior z y r t a b c d A B C src late
  have ports:=prior.correlated
  rw [←src.zval,←late.rval] at ports
  have cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 := by
    rcases ports with h | h | h <;> omega
  have r4 : r.val=4 := by rcases ports with h | h | h <;> omega
  have t4 : t.val=4 := by rcases late.selected.1 with h | h <;> omega
  have A1 : A.val=1 := by rcases late.selected.1 with h | h <;> omega
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1 :=
    late.acut.symm.trans A1
  have gate15 : (V 17 (U y.val a.val) b.val+c.val)/10=1 := by
    simpa only [z17] using src.gate15.trans cut15
  have target : T 17 (W (V 17 (U y.val a.val) b.val) c.val) d.val=4 := by
    simpa only [z17] using src.value17.symm.trans (late.tval.symm.trans t4)
  have chosen:=seventeen_cases y a b c d src.gate13 gate15 target
  obtain ⟨j,i,p,q,r0,s0,t0,R,l,n,old⟩ := prior.incoming
  have lowb:=low9_bound p.val q.val r0.val s0.val i.val
    (Nat.le_of_lt_succ p.isLt) (Nat.le_of_lt_succ q.isLt) (Nat.le_of_lt_succ r0.isLt)
    (Nat.le_of_lt_succ s0.isLt) (Nat.le_of_lt_succ i.isLt)
  have inv:=incoming_seventeen t0.val R.val l.val n.val (low9 p.val q.val r0.val s0.val i.val)
    (Nat.le_of_lt_succ R.isLt) (Nat.le_of_lt_succ l.isLt) (Nat.le_of_lt_succ n.isLt)
    lowb old.tcase old.cut10
    ((old_image_value rows base k11 j i p q r0 s0 t0 R l n old).trans (src.zval.symm.trans z17))
  obtain ⟨S,P,hw12,ext⟩ := twelfth_actual width rows hc base hb prior.width_eleven
    k11 j i p q r0 s0 t0 R l n old (Or.inl inv.2.1)
  have survived :
      ((y.val=1 ∧ a.val=1) ∨ (y.val=6 ∧ a.val=0)) ∧ c.val=0 ∧
      V 17 (U y.val a.val) b.val=10 ∧ W (V 17 (U y.val a.val) b.val) c.val=0 := by
    rcases chosen with bad | bad | good
    · have p15 : (rows.getD (base+15) []).take 11=[8,11,6,10,13,6,9,9,0,6,9] := by
        simpa only [z17,bad.2.2.2.1] using src.q15
      have p16 : (rows.getD (base+16) []).take 11=[17,2,14,1,7,13,18,18,0,13,9] := by
        simpa only [z17,bad.2.2.2.2] using src.q16
      exact False.elim (high_dead_actual width rows hc base hb prior.width_eleven p15 p16
        (src.ccut.symm.trans bad.2.1) (src.dcut.symm.trans bad.2.2.1) cut17)
    · have p15 : (rows.getD (base+15) []).take 11=q15 17 14 := by
        simpa only [z17,bad.2.2.2.1] using src.q15
      have p16 : (rows.getD (base+16) []).take 11=q16 17 9 := by
        simpa only [z17,bad.2.2.2.2] using src.q16
      rcases bad.1 with h3 | h8
      · have p14 : (rows.getD (base+14) []).take 11=q14 17 (8+9*(0 : Fin 2).val) := by
          simpa only [z17,h3.1,h3.2] using src.q14
        exact False.elim (high_fourteen_actual_excluded width rows hc base hb hw12 0 p14 p15 p16
          (src.ccut.symm.trans bad.2.1) (src.dcut.symm.trans bad.2.2.1) cut17)
      · have p14 : (rows.getD (base+14) []).take 11=q14 17 (8+9*(1 : Fin 2).val) := by
          simpa only [z17,h8.1,h8.2] using src.q14
        exact False.elim (high_fourteen_actual_excluded width rows hc base hb hw12 1 p14 p15 p16
          (src.ccut.symm.trans bad.2.1) (src.dcut.symm.trans bad.2.2.1) cut17)
    · exact good
  have p15 : (rows.getD (base+15) []).take 11=[8,11,6,10,13,6,9,9,0,6,10] := by
    simpa only [z17,survived.2.2.1] using src.q15
  have p16 : (rows.getD (base+16) []).take 11=[17,2,14,1,7,13,18,18,0,13,0] := by
    simpa only [z17,survived.2.2.2] using src.q16
  have zero16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 := by
    have gate:=src.gate16
    rw [z17,survived.2.2.2] at gate
    have db:=d.isLt
    omega
  have value := (take_value _ _ 11 10 (by decide) ext.q13).symm.trans src.yval.symm
  rw [image11_value,←ext.cut11,inv.1,inv.2.1,inv.2.2.2] at value
  have ys : y.val=1 ∨ y.val=6 := by
    rcases survived.1 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have pairs:=seventeen_incoming_pairs S.val P.val y.val (low9 p.val q.val r0.val s0.val i.val)
    (Nat.le_of_lt_succ S.isLt) (Nat.le_of_lt_succ P.isLt) lowb
    (ext.cut11.symm.trans inv.2.2.2) value ys
  have actual_pairs :
      ((rows.getD (base+13) []).getD 10 0=1 ∧
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 ∧
        (rows.getD (base+12) []).getD 11 0=11) ∨
      ((rows.getD (base+13) []).getD 10 0=6 ∧
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 ∧
        (rows.getD (base+12) []).getD 11 0=16) := by
    rcases pairs with h1 | h6
    · have bit : a.val=1 := by rcases survived.1 with h | h <;> omega
      exact Or.inl ⟨src.yval.symm.trans h1.1,src.acut.symm.trans bit,ext.sval.symm.trans h1.2⟩
    · have bit : a.val=0 := by rcases survived.1 with h | h <;> omega
      exact Or.inr ⟨src.yval.symm.trans h6.1,src.acut.symm.trans bit,ext.sval.symm.trans h6.2⟩
  have p18 : (rows.getD (base+18) []).take 10=[1,15,12,17,3,8,17,9,9,9] := by
    simpa only [late.selected.2.2.2.1] using late.q18
  have p19 : (rows.getD (base+19) []).take 10=[6,7,9,11,11,11,16,7,9,9] := by
    simpa only [late.selected.2.2.2.2] using late.q19
  exact {
    prior := prior
    width_twelve := hw12
    late := ⟨r,t,A,B,C,late⟩
    source := ⟨z,y,a,b,c,d,src⟩
    incoming := ⟨j,i,p,q,r0,s0,t0,R,S,l,n,P,ext⟩
    tenth13 := src.zval.symm.trans z17
    source_pairs := actual_pairs
    q15 := p15
    q16 := p16
    cut15_eleven := src.ccut.symm.trans survived.2.1
    cut16_ten := zero16
    tenth17 := late.tval.symm.trans t4
    cut17_ten := cut17
    q18 := p18
    q19 := p19
    cut18_ten := late.bcut.symm.trans late.selected.2.1
    cut19_ten := late.ccut.symm.trans late.selected.2.2.1
    tenth12 := old.tval.symm.trans inv.1
    eleventh12 := old.zval.symm.trans inv.2.1
    cut12_ten := old.lcut.symm.trans inv.2.2.1
    cut12_eleven := old.ncut.symm.trans inv.2.2.2 }



theorem caps_low11_phase13_seven_ten_thirteen_eighteen_seventeen_profile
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
  have prior:=Terminal13SevenTenThirteenEighteenIncoming.caps_low11_phase13_seven_ten_thirteen_eighteen_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  exact refine_actual width rows hc base hb k11 prior

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_seventeen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    12≤width ∧ (rows.getD (base+13) []).getD 9 0=17 ∧
    ((rows.getD (base+13) []).getD 10 0=1 ∨ (rows.getD (base+13) []).getD 10 0=6) ∧
    (rows.getD (base+15) []).take 11=[8,11,6,10,13,6,9,9,0,6,10] ∧
    (rows.getD (base+16) []).take 11=[17,2,14,1,7,13,18,18,0,13,0] ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0 ∧
    highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 ∧
    (rows.getD (base+17) []).getD 9 0=4 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1 ∧
    (rows.getD (base+18) []).take 10=[1,15,12,17,3,8,17,9,9,9] ∧
    (rows.getD (base+19) []).take 10=[6,7,9,11,11,11,16,7,9,9] ∧
    highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10=0 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0 ∧
    (rows.getD (base+12) []).getD 9 0=7 ∧
    (rows.getD (base+12) []).getD 10 0=9 ∧
    highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=1 ∧
    highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=1 := by
  have p:=caps_low11_phase13_seven_ten_thirteen_eighteen_seventeen_profile width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  have choices : (rows.getD (base+13) []).getD 10 0=1 ∨
      (rows.getD (base+13) []).getD 10 0=6 := by
    rcases p.source_pairs with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  exact ⟨p.width_twelve,p.tenth13,choices,p.q15,p.q16,p.cut15_eleven,p.cut16_ten,
    p.tenth17,p.cut17_ten,p.q18,p.q19,p.cut18_ten,p.cut19_ten,
    p.tenth12,p.eleventh12,p.cut12_ten,p.cut12_eleven⟩

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_eleventh_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ((rows.getD (base+13) []).getD 10 0=1 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 ∧
      (rows.getD (base+12) []).getD 11 0=11) ∨
    ((rows.getD (base+13) []).getD 10 0=6 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 ∧
      (rows.getD (base+12) []).getD 11 0=16) := by
  exact (caps_low11_phase13_seven_ten_thirteen_eighteen_seventeen_profile width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen).source_pairs

#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_seventeen_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_seventeen_ports
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_eleventh_pairs
end W20ScalarT240.Terminal13SevenTenThirteenEighteenSeventeen
