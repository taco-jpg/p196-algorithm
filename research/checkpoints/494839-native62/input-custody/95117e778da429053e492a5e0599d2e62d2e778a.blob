import P196.W20ScalarT240.Terminal61EightTwelveFourteenThirteenSixthAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenElevenClosedActual

namespace W20ScalarT240.Terminal61EightTwelveFourteenThirteenSixth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev take_value := p196FiveSeventeenIncomingValue

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤78) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

theorem caps_phase60_eight_sixth61_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 7≤width) (entry : (Q rows base 60).take 6=[11,14,3,18,5,8]) :
    8≤(Q rows base 61).getD 5 0 := by
  have ports := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have len60 : (Q rows base 60).length=width := ports.1
  let t := (Q rows base 60).getD 6 0
  have raw60 : (Q rows base 60).take 7=[11,14,3,18,5,8,t] := by
    simpa only [entry,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 60) 6
        (by rw [len60]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw))
  have tb : t≤18 := ports.2.2.1 t
    (List.mem_of_mem_take (by rw [raw60]; simp))
  obtain ⟨d,dcut,out60⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 60 (by decide) (by decide)
      7 (by decide) hw 6 (by decide)
  have forward : (Q rows base 61).take 6=
      (step 60 [11,14,3,18,5,8,t] d.val).take 6 := by
    simpa only [raw60] using out60
  have image := (image_value _ _ 6 5 (by decide) forward).trans
    (incoming60_image t d.val)
  rw [image]
  exact incoming60_lower t d.val tb (Nat.le_of_lt_succ d.isLt)

private theorem next_third (r a z : Nat)
    (ports : (r,a,z)∈[(12,0,1),(12,1,3),(13,0,5),(13,1,7)])
    (selection : r=12 ∨ (r=13 ∧ a=1)) : z∈[1,3,7] := by
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at ports ⊢
  rcases selection with low | high <;> omega

private theorem high_quotient (q l : Nat)
    (lower : 16≤q) (upper : q≤18) (bit : l≤1) : (q+l)/10=1 := by
  omega

/-- Full prior61/65/69 history, four distinct new cut6 inlets, all actual
forward images, and the old cut5 links are retained together. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 16) (a b c d : Fin 2)
    (y u v w q : Nat) (E F G J : Fin 2) : Prop where
  prior : Terminal61EightTwelveFourteenFifth.ActualProfile rows base x a b c d
  x_thirteen : x.val=13
  yval : y=(Q rows base 61).getD 5 0
  uval : u=(Q rows base 62).getD 5 0
  vval : v=(Q rows base 63).getD 5 0
  wval : w=(Q rows base 64).getD 5 0
  qval : q=(Q rows base 65).getD 4 0
  lower : 8≤y
  bounds : y≤18 ∧ u≤18 ∧ v≤18 ∧ w≤18 ∧ q≤18
  Ecut : E.val=H rows base 61 6
  Fcut : F.val=H rows base 62 6
  Gcut : G.val=H rows base 63 6
  Jcut : J.val=H rows base 64 6
  q61 : (Q rows base 61).take 6=[7,8,12,14,13,y]
  q62 : (Q rows base 62).take 6=Terminal61EightTwelveFourteenFifth.row62 x a++[u]
  q63 : (Q rows base 63).take 6=Terminal61EightTwelveFourteenFifth.row63 x a b++[v]
  q64 : (Q rows base 64).take 6=Terminal61EightTwelveFourteenFifth.row64 x a b c++[w]
  q65 : (Q rows base 65).take 5=Terminal61EightTwelveFourteenFifth.row65 x a b c d++[q]
  forward61 : (Q rows base 62).take 6=(step 61 ((Q rows base 61).take 6) E.val).take 6
  forward62 : (Q rows base 63).take 6=(step 62 ((Q rows base 62).take 6) F.val).take 6
  forward63 : (Q rows base 64).take 6=(step 63 ((Q rows base 63).take 6) G.val).take 6
  forward64 : (Q rows base 65).take 5=(step 64 ((Q rows base 64).take 6) J.val).take 5
  source_link : (y+E.val)/10=a.val
  middle_link : (v+G.val)/10=c.val
  last_link : (w+J.val)/10=d.val
  ports :
    (a.val=0 ∧ c.val=1 ∧ (Q rows base 65).getD 3 0=12 ∧
      LowPort y E.val F.val G.val u v w q) ∨
    (a.val=1 ∧ c.val=0 ∧ (Q rows base 65).getD 3 0=13 ∧
      HighPort y E.val G.val u v ∧ q=w)
  sixth61_values : y∈[8,9,10,14]
  cut64five_one : H rows base 64 5=1
  fifth65 :
    (a.val=0 ∧ 9≤q ∧ q≤14) ∨
    (a.val=1 ∧ 16≤q ∧ q≤18 ∧ H rows base 65 4=1)
  third69_values : (Q rows base 69).getD 2 0∈[1,3,7]

theorem profile_next
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x : Fin 16) (a b c d : Fin 2)
    (old : Terminal61EightTwelveFourteenFifth.ActualProfile rows base x a b c d)
    (hx : x.val=13) (lower : 8≤(Q rows base 61).getD 5 0) :
    ∃ y u v w q : Nat, ∃ E F G J : Fin 2,
      ActualProfile rows base x a b c d y u v w q E F G J := by
  have p61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have p62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc _ (phase_lt base 62 hb (by decide)))
  have p63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc _ (phase_lt base 63 hb (by decide)))
  have p64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc _ (phase_lt base 64 hb (by decide)))
  have p65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have len61 : (Q rows base 61).length=width := p61.1
  have len62 : (Q rows base 62).length=width := p62.1
  have len63 : (Q rows base 63).length=width := p63.1
  have len64 : (Q rows base 64).length=width := p64.1
  have len65 : (Q rows base 65).length=width := p65.1
  let y := (Q rows base 61).getD 5 0
  let u := (Q rows base 62).getD 5 0
  let v := (Q rows base 63).getD 5 0
  let w := (Q rows base 64).getD 5 0
  let q := (Q rows base 65).getD 4 0
  have entry61 : (Q rows base 61).take 5=[7,8,12,14,13] := by
    simpa only [hx] using old.q61
  have raw61 : (Q rows base 61).take 6=[7,8,12,14,13,y] := by
    simpa only [entry61,List.cons_append,List.nil_append] using
      (take_succ_getD (Q rows base 61) 5
        (by rw [len61]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw))
  have raw62 : (Q rows base 62).take 6=
      Terminal61EightTwelveFourteenFifth.row62 x a++[u] := by
    simpa only [old.q62] using
      (take_succ_getD (Q rows base 62) 5
        (by rw [len62]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw))
  have raw63 : (Q rows base 63).take 6=
      Terminal61EightTwelveFourteenFifth.row63 x a b++[v] := by
    simpa only [old.q63] using
      (take_succ_getD (Q rows base 63) 5
        (by rw [len63]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw))
  have raw64 : (Q rows base 64).take 6=
      Terminal61EightTwelveFourteenFifth.row64 x a b c++[w] := by
    simpa only [old.q64] using
      (take_succ_getD (Q rows base 64) 5
        (by rw [len64]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw))
  have raw65 : (Q rows base 65).take 5=
      Terminal61EightTwelveFourteenFifth.row65 x a b c d++[q] := by
    simpa only [old.q65] using
      (take_succ_getD (Q rows base 65) 4
        (by rw [len65]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw))
  have yb : y≤18 := p61.2.2.1 y (List.mem_of_mem_take (by rw [raw61]; simp))
  have ub : u≤18 := p62.2.2.1 u (List.mem_of_mem_take (by rw [raw62]; simp))
  have vb : v≤18 := p63.2.2.1 v (List.mem_of_mem_take (by rw [raw63]; simp))
  have wb : w≤18 := p64.2.2.1 w (List.mem_of_mem_take (by rw [raw64]; simp))
  have qb : q≤18 := p65.2.2.1 q (List.mem_of_mem_take (by rw [raw65]; simp))
  obtain ⟨E,Ecut,out61⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 61 (by decide) (by decide)
      6 (by decide) hw 6 (by decide)
  obtain ⟨F,Fcut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide)
      6 (by decide) hw 6 (by decide)
  obtain ⟨G,Gcut,out63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide)
      6 (by decide) hw 6 (by decide)
  obtain ⟨J,Jcut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide)
      6 (by decide) hw 5 (by decide)
  have forward61 : (Q rows base 62).take 6=
      (step 61 [7,8,12,14,13,y] E.val).take 6 := by
    simpa only [raw61] using out61
  have ueq : u=U y E.val :=
    (image_value _ _ 6 5 (by decide) forward61).trans (image61 y E.val)
  have link61 := highCarryAt_eq (Q rows base 61) (scalarCarry (base+61)) 5
    (by rw [len61]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [←Ecut] at link61
  have source : (y+E.val)/10=a.val := link61.symm.trans old.acut.symm
  have link63 := highCarryAt_eq (Q rows base 63) (scalarCarry (base+63)) 5
    (by rw [len63]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [←Gcut] at link63
  have middle : (v+G.val)/10=c.val := link63.symm.trans old.ccut.symm
  have link64 := highCarryAt_eq (Q rows base 64) (scalarCarry (base+64)) 5
    (by rw [len64]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rw [←Jcut] at link64
  have last : (w+J.val)/10=d.val := link64.symm.trans old.dcut.symm
  have selected13 : Terminal61EightTwelveFourteenFifth.Selected 13 a.val c.val
      ((Q rows base 65).getD 3 0) := by
    simpa only [hx] using old.selected
  have oldPorts := old_selected a.val c.val ((Q rows base 65).getD 3 0) selected13
  have xx : x=13 := Fin.ext hx
  have Ebound := Nat.le_of_lt_succ E.isLt
  have Fbound := Nat.le_of_lt_succ F.isLt
  have Gbound := Nat.le_of_lt_succ G.isLt
  have Jbound := Nat.le_of_lt_succ J.isLt
  have result :
      (((a.val=0 ∧ c.val=1 ∧ (Q rows base 65).getD 3 0=12 ∧
          LowPort y E.val F.val G.val u v w q) ∨
        (a.val=1 ∧ c.val=0 ∧ (Q rows base 65).getD 3 0=13 ∧
          HighPort y E.val G.val u v ∧ q=w)) ∧
        y∈[8,9,10,14] ∧ d.val=1 ∧
        ((a.val=0 ∧ 9≤q ∧ q≤14) ∨
          (a.val=1 ∧ 16≤q ∧ q≤18 ∧ H rows base 65 4=1)) ∧
        (Q rows base 69).getD 2 0∈[1,3,7]) := by
    rcases oldPorts with ⟨az,co,r12⟩ | ⟨ao,cz,r13⟩
    · have aa : a=0 := Fin.ext az
      have cc : c=1 := Fin.ext co
      have models := rows_low b d
      have model62 : Terminal61EightTwelveFourteenFifth.row62 x a=[15,17,5,10,7] := by
        simpa only [xx,aa] using models.1
      have model63 : Terminal61EightTwelveFourteenFifth.row63 x a b=[7,14,13,6,8] := by
        simpa only [xx,aa] using models.2.1
      have model64 : Terminal61EightTwelveFourteenFifth.row64 x a b c=[15,9,7,13,17] := by
        simpa only [xx,aa,cc] using models.2.2.1
      have forward62 : (Q rows base 63).take 6=
          (step 62 [15,17,5,10,7,u] F.val).take 6 := by
        simpa only [raw62,model62,List.cons_append,List.nil_append] using out62
      have veq : v=V0 u F.val :=
        (image_value _ _ 6 5 (by decide) forward62).trans (image62_low u F.val)
      have forward63 : (Q rows base 64).take 6=
          (step 63 [7,14,13,6,8,v] G.val).take 6 := by
        simpa only [raw63,model63,List.cons_append,List.nil_append] using out63
      have weq : w=W v G.val :=
        (image_value _ _ 6 5 (by decide) forward63).trans (image63_low v G.val)
      have forward64 : (Q rows base 65).take 5=
          (step 64 [15,9,7,13,17,w] J.val).take 5 := by
        simpa only [raw64,model64,List.cons_append,List.nil_append] using out64
      have qeq : q=X0 w J.val :=
        (image_value _ _ 5 4 (by decide) forward64).trans (image64_low w J.val)
      have first : (y+E.val)/10=0 := source.trans az
      have port : LowPort y E.val F.val G.val u v w q := by
        simpa only [ueq,veq,weq,qeq] using
          (low_selected y E.val F.val G.val J.val
            Ebound Fbound Gbound Jbound lower first)
      have bounded := low_bounds y E.val F.val G.val u v w q J.val
        Ebound Fbound Gbound Jbound port
      have ys : y∈[8,9,10,14] := by
        rcases bounded.1 with hy | hy <;> simp [hy]
      have dOne : d.val=1 := last.symm.trans bounded.2.2.2.1
      have future := next_third ((Q rows base 65).getD 3 0)
        (H rows base 65 4) ((Q rows base 69).getD 2 0)
        old.ports69 (Or.inl r12)
      exact ⟨Or.inl ⟨az,co,r12,port⟩,ys,dOne,
        Or.inl ⟨az,bounded.2.2.2.2.1,bounded.2.2.2.2.2⟩,future⟩
    · have aa : a=1 := Fin.ext ao
      have cc : c=0 := Fin.ext cz
      have models := rows_high b d
      have model62 : Terminal61EightTwelveFourteenFifth.row62 x a=[15,17,5,10,8] := by
        simpa only [xx,aa] using models.1
      have model63 : Terminal61EightTwelveFourteenFifth.row63 x a b=[7,14,13,6,9] := by
        simpa only [xx,aa] using models.2.1
      have model64 : Terminal61EightTwelveFourteenFifth.row64 x a b c=[15,9,7,13,18] := by
        simpa only [xx,aa,cc] using models.2.2.1
      have forward62 : (Q rows base 63).take 6=
          (step 62 [15,17,5,10,8,u] F.val).take 6 := by
        simpa only [raw62,model62,List.cons_append,List.nil_append] using out62
      have veq : v=V1 u F.val :=
        (image_value _ _ 6 5 (by decide) forward62).trans (image62_high u F.val)
      have forward63 : (Q rows base 64).take 6=
          (step 63 [7,14,13,6,9,v] G.val).take 6 := by
        simpa only [raw63,model63,List.cons_append,List.nil_append] using out63
      have weq : w=W v G.val :=
        (image_value _ _ 6 5 (by decide) forward63).trans (image63_high v G.val)
      have forward64 : (Q rows base 65).take 5=
          (step 64 [15,9,7,13,18,w] J.val).take 5 := by
        simpa only [raw64,model64,List.cons_append,List.nil_append] using out64
      have qeq : q=X1 w J.val :=
        (image_value _ _ 5 4 (by decide) forward64).trans (image64_high w J.val)
      have first : (y+E.val)/10=1 := source.trans ao
      have middleZero : (V1 (U y E.val) F.val+G.val)/10=0 := by
        simpa only [ueq,veq] using middle.trans cz
      have port : HighPort y E.val G.val u v := by
        simpa only [ueq,veq] using
          (high_selected y E.val F.val G.val yb Ebound Fbound Gbound first middleZero)
      have bounded := high_bounds y E.val G.val u v J.val Gbound Jbound port
      have ys : y∈[8,9,10,14] := by
        rcases bounded.1 with hy | hy | hy <;> simp [hy]
      have wlower : 16≤w := by simpa only [←weq] using bounded.2.1
      have wupper : w≤18 := by simpa only [←weq] using bounded.2.2.1
      have dOne : d.val=1 := last.symm.trans (by
        simpa only [←weq] using bounded.2.2.2.1)
      have qeqw : q=w := by
        calc
          q = X1 w J.val := qeq
          _ = X1 (W v G.val) J.val := congrArg (fun s : Nat => X1 s J.val) weq
          _ = W v G.val := bounded.2.2.2.2
          _ = w := weq.symm
      have qlower : 16≤q := by simpa only [qeqw] using wlower
      have qupper : q≤18 := by simpa only [qeqw] using wupper
      have index65 : 4<(Q rows base 65).length := by
        rw [len65]
        exact Nat.lt_of_lt_of_le (by decide : 4<6) hw
      have link65 := highCarryAt_eq (Q rows base 65) (scalarCarry (base+65)) 4 index65
      change H rows base 65 4=(q+H rows base 65 5)/10 at link65
      have high65 : H rows base 65 4=1 :=
        link65.trans (high_quotient q (H rows base 65 5) qlower qupper (p65.2.2.2.2.1 5))
      have future := next_third ((Q rows base 65).getD 3 0)
        (H rows base 65 4) ((Q rows base 69).getD 2 0)
        old.ports69 (Or.inr ⟨r13,high65⟩)
      exact ⟨Or.inr ⟨ao,cz,r13,port,qeqw⟩,ys,dOne,
        Or.inr ⟨ao,qlower,qupper,high65⟩,future⟩
  exact ⟨y,u,v,w,q,E,F,G,J,{
    prior := old
    x_thirteen := hx
    yval := rfl
    uval := rfl
    vval := rfl
    wval := rfl
    qval := rfl
    lower := lower
    bounds := ⟨yb,ub,vb,wb,qb⟩
    Ecut := Ecut
    Fcut := Fcut
    Gcut := Gcut
    Jcut := Jcut
    q61 := raw61
    q62 := raw62
    q63 := raw63
    q64 := raw64
    q65 := raw65
    forward61 := out61
    forward62 := out62
    forward63 := out63
    forward64 := out64
    source_link := source
    middle_link := middle
    last_link := last
    ports := result.1
    sixth61_values := result.2.1
    cut64five_one := old.dcut.symm.trans result.2.2.1
    fifth65 := result.2.2.2.1
    third69_values := result.2.2.2.2 }⟩

theorem profile_low65_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x : Fin 16) (a b c d : Fin 2)
    (y u v w q : Nat) (E F G J : Fin 2)
    (p : ActualProfile rows base x a b c d y u v w q E F G J)
    (zero : H rows base 65 4=0) :
    y=8 ∧ E.val=0 ∧ G.val=0 ∧ u=17 ∧ v=15 ∧ w=10 ∧
      (Q rows base 65).take 5=[5,17,11,12,9] ∧ H rows base 65 5=0 := by
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have len65 : (Q rows base 65).length=width := ports65.1
  have low : a.val=0 ∧ 9≤q ∧ q≤14 := by
    rcases p.fifth65 with low | high
    · exact low
    · have bad : (0 : Nat)=1 := zero.symm.trans high.2.2.2
      cases bad
  have oldPort : c.val=1 ∧ LowPort y E.val F.val G.val u v w q := by
    rcases p.ports with oldLow | oldHigh
    · exact ⟨oldLow.2.1,oldLow.2.2.2⟩
    · have bad : (0 : Nat)=1 := low.1.symm.trans oldHigh.1
      cases bad
  have link := highCarryAt_eq (Q rows base 65) (scalarCarry (base+65)) 4
    (by rw [len65]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw)
  change H rows base 65 4=((Q rows base 65).getD 4 0+H rows base 65 5)/10 at link
  rw [←p.qval] at link
  have forced := low_zero65 q (H rows base 65 5) low.2.1 (ports65.2.2.2.2.1 5)
    (link.symm.trans zero)
  have earlier := low_nine_source y E.val F.val G.val u v w q
    (Nat.le_of_lt_succ E.isLt) (Nat.le_of_lt_succ F.isLt)
    (Nat.le_of_lt_succ G.isLt) oldPort.2 forced.1
  have xx : x=13 := Fin.ext p.x_thirteen
  have aa : a=0 := Fin.ext low.1
  have cc : c=1 := Fin.ext oldPort.1
  have model65 : Terminal61EightTwelveFourteenFifth.row65 x a b c d=[5,17,11,12] := by
    simpa only [xx,aa,cc] using (rows_low b d).2.2.2
  have literal65 : (Q rows base 65).take 5=[5,17,11,12,9] := by
    simpa only [model65,forced.1,List.cons_append,List.nil_append] using p.q65
  exact ⟨earlier.1,earlier.2.1,earlier.2.2.1,earlier.2.2.2.1,
    earlier.2.2.2.2.1,earlier.2.2.2.2.2,literal65,forced.2⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenFifthSeventeenElevenClosed.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  column : ∃ x : Fin 16, ∃ a61 b62 c63 d64 : Fin 2,
    ∃ y61 u62 v63 w64 q65 : Nat, ∃ E F G J : Fin 2,
      ActualProfile rows base x a61 b62 c63 d64 y61 u62 v63 w64 q65 E F G J

theorem caps_phase57_five_seventeen_fifth_seventeen_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    Terminal57FiveSeventeenFifthSeventeenElevenClosed.caps_phase57_five_seventeen_fifth_seventeen_eleven_closed_profile
      width rows hc base hb hfive hseventeen hfifth
  have tail := p.prior.prior
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := incoming.prior.width_eight
  have kports : (k.val=3 ∧ gamma.val=0) ∨ (k.val=7 ∧ gamma.val=1) := by
    rcases p.ports with six | eight
    · exact Or.inl ⟨six.2.2.1,six.2.2.2⟩
    · exact Or.inr ⟨eight.2.2.1,eight.2.2.2⟩
  have gOne : g.val=1 := tail.gcut.trans tail.cut59six_one
  have wEight := tail_sixty_eight k.val gamma.val f.val g.val
    (Nat.le_of_lt_succ f.isLt) gOne kports
  have source60 : (Q rows base 60).take 6=[11,14,3,18,5,8] := by
    simpa only [wEight] using tail.q60
  have lower := caps_phase60_eight_sixth61_lower width rows hc base hb
    (Nat.le_trans (by decide : 7≤8) hw8) source60
  obtain ⟨x,a61,b62,c63,d64,old⟩ := tail.prior.forward
  have xThirteen : x.val=13 := old.xval.trans p.fifth61_thirteen
  obtain ⟨y61,u62,v63,w64,q65,E,F,G,J,column⟩ :=
    profile_next width rows hc base hb (Nat.le_trans (by decide : 6≤8) hw8)
      x a61 b62 c63 d64 old xThirteen lower
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    ⟨p,⟨x,a61,b62,c63,d64,y61,u62,v63,w64,q65,E,F,G,J,column⟩⟩⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_sixth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    (Q rows base 61).getD 4 0=13 ∧
      (Q rows base 61).getD 5 0∈[8,9,10,14] ∧ H rows base 64 5=1 ∧
      (Q rows base 69).getD 2 0∈[1,3,7] ∧
      ((H rows base 61 5=0 ∧ 9≤(Q rows base 65).getD 4 0 ∧
          (Q rows base 65).getD 4 0≤14) ∨
        (H rows base 61 5=1 ∧ 16≤(Q rows base 65).getD 4 0 ∧
          (Q rows base 65).getD 4 0≤18 ∧ H rows base 65 4=1)) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_sixth_profile
      width rows hc base hb hfive hseventeen hfifth
  obtain ⟨x,a61,b62,c63,d64,y61,u62,v63,w64,q65,E,F,G,J,column⟩ := p.column
  exact ⟨p.prior.fifth61_thirteen,
    by simpa only [column.yval] using column.sixth61_values,
    column.cut64five_one,column.third69_values,
    by simpa only [column.prior.acut,column.qval] using column.fifth65⟩

#print axioms caps_phase60_eight_sixth61_lower
#print axioms profile_next
#print axioms profile_low65_zero
#print axioms caps_phase57_five_seventeen_fifth_seventeen_sixth_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_sixth_ports
end W20ScalarT240.Terminal61EightTwelveFourteenThirteenSixth
