import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOneAlgebra
import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextFifteenActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_succ_getD := p196LateLowerTakeSucc

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤78) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤78) (hw : n+1≤width)
    (model : List Nat) (entry : (Q rows base s).take n=model) :
    (Q rows base s).take (n+1)=model++[(Q rows base s).getD n 0] ∧
      (Q rows base s).getD n 0≤18 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have length : (Q rows base s).length=width := ports.1
  have raw : (Q rows base s).take (n+1)=model++[(Q rows base s).getD n 0] :=
    (take_succ_getD (Q rows base s) n (by rw [length]; omega)).trans
      (congrArg (fun xs : List Nat => xs++[(Q rows base s).getD n 0]) entry)
  have bound := ports.2.2.1 ((Q rows base s).getD n 0)
    (List.mem_of_mem_take (by rw [raw]; simp))
  exact ⟨raw,bound⟩

private theorem actual_link
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤78) (hw : n+1≤width) :
    H rows base s n=((Q rows base s).getD n 0+H rows base s (n+1))/10 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have length : (Q rows base s).length=width := ports.1
  exact highCarryAt_eq (Q rows base s) (scalarCarry (base+s)) n
    (by rw [length]; omega)

private theorem phase70_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (entry : (Q rows base 70).take 6=[5,1,3,5,2,9])
    (high70 : H rows base 70 6=1) (high71 : H rows base 71 6=1) : False := by
  have low : lowCarryAt (Q rows base 70) (leftLow (base+70) (cut (base+70))) 6=0 := by
    change (norm ((Q rows base 70).take 6) (leftLow (base+70) (cut (base+70)))).2=0
    rw [entry]
    exact low70_six_zero _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+70) _ _
    (actual_edge width rows hc _ (phase_lt base 70 hb (by decide)))
  have length : (Q rows base 70).length=width := ports.1
  have value : (Q rows base 70).getD 5 0=9 := take_value _ _ 6 5 (by decide) entry
  have digit := highDigitAt_eq (Q rows base 70) (scalarCarry (base+70)) 5
    (by rw [length]; omega)
  change highDigitAt (Q rows base 70) (scalarCarry (base+70)) 5=
    ((Q rows base 70).getD 5 0+H rows base 70 6)%10 at digit
  rw [value] at digit
  have previous : highDigitAt (Q rows base 70) (scalarCarry (base+70)) (6-1)=0 := by
    simpa only [high70] using digit
  have prev : base+70-1=base+69 := by omega
  have next69 : (base+69+1)%240=base+70 := by omega
  have next70 : (base+70+1)%240=base+71 := by omega
  have edge69 : edgeB width (base+70-1) (Q rows base 69) (Q rows base 70)=true := by
    simpa only [Q,prev,next69] using
      actual_edge width rows hc (base+69) (phase_lt base 69 hb (by decide))
  have edge70 : edgeB width (base+70) (Q rows base 70) (Q rows base 71)=true := by
    simpa only [Q,next70] using
      actual_edge width rows hc (base+70) (phase_lt base 70 hb (by decide))
  exact ShiftedColumnTrap.shifted_no_trap width (base+70)
    (Q rows base 69) (Q rows base 70) (Q rows base 71) edge69 edge70
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw low high70
    (by simpa only [H,next70] using high71) previous

structure ColumnProfile (rows : List (List Nat)) (base : Nat)
    (s u v w : Nat) (a b c d : Fin 2) : Prop where
  sval : s=(Q rows base 69).getD 5 0
  uval : u=(Q rows base 70).getD 5 0
  vval : v=(Q rows base 71).getD 5 0
  wval : w=(Q rows base 72).getD 5 0
  bounds : s≤18 ∧ u≤18 ∧ v≤18 ∧ w≤18
  acut : a.val=H rows base 69 6
  bcut : b.val=H rows base 70 6
  ccut : c.val=H rows base 71 6
  dcut : d.val=H rows base 72 6
  q69 : (Q rows base 69).take 6=[12,10,1,2,11,s]
  q70 : (Q rows base 70).take 6=[5,1,3,5,2,u]
  q71 : (Q rows base 71).take 6=[13,6,4,8,7,v]
  q72 : (Q rows base 72).take 6=[7,13,8,16,15,w]
  forward69 : (Q rows base 70).take 6=(step 69 ((Q rows base 69).take 6) a.val).take 6
  forward70 : (Q rows base 71).take 6=(step 70 ((Q rows base 70).take 6) b.val).take 6
  forward71 : (Q rows base 72).take 6=(step 71 ((Q rows base 71).take 6) c.val).take 6
  forward72 : (Q rows base 73).take 5=(step 72 ((Q rows base 72).take 6) d.val).take 5
  images : u=(s+1)%10+(s+a.val)%10 ∧
    v=u%10+2+(u+b.val)/10 ∧
    w=v%10+(v+c.val)%10 ∧
    (Q rows base 73).getD 4 0=(w+1)%10+5+(w+d.val)/10
  source_link : (s+a.val)/10=0
  middle_link : (v+c.val)/10=1
  selected : (s=4 ∨ s=9) ∧ a.val=0 ∧ u=9 ∧ b.val=1 ∧
    v=12 ∧ c.val=0 ∧ w=4
  fifth73_ten : (Q rows base 73).getD 4 0=10
  cut72five_zero : H rows base 72 5=0
  sixth65_eight : (Q rows base 65).getD 5 0=8
  cut65six_one : H rows base 65 6=1
  sixth66_eighteen : (Q rows base 66).getD 5 0=18
  sixth67_eight : (Q rows base 67).getD 5 0=8
  cut67six_one : H rows base 67 6=1
  sixth68_eighteen : (Q rows base 68).getD 5 0=18

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (y65 n66 l67 z68 q69 : Nat) (e65 f66 g67 h68 : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineSixth.TwoColumnProfile
      rows base y65 n66 l67 z68 q69 e65 f66 g67 h68)
    (incoming : Terminal73FifteenThirteenFifth.IncomingHistory width rows base)
    (lower73 : 10≤(Q rows base 73).getD 4 0) :
    ∃ s u v w : Nat, ∃ a b c d : Fin 2,
      ColumnProfile rows base s u v w a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤6) hw
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have entry69four : (Q rows base 69).take 4=[12,10,1,2] := by
    have cropped := congrArg (List.take 4) old.q69
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)] using cropped
  obtain ⟨A69,A69cut,out69four⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have entry70four : (Q rows base 70).take 4=[5,1,3,4+A69.val] := by
    rw [entry69four] at out69four
    exact out69four.trans (image69_four A69)
  obtain ⟨u69,z69,a69,b70,c71,d72,w72,x72,p70,y70,f71,t71,a4,a5,h70,j70,e71,k71,inc⟩ :=
    incoming
  have second70 : 1=1+9*u69.val :=
    (take_value _ _ 4 1 (by decide) entry70four).symm.trans
      (take_value _ _ 4 1 (by decide) inc.q70four)
  have third70 : 3=3+9*a69.val+4*c71.val :=
    (take_value _ _ 4 2 (by decide) entry70four).symm.trans
      (take_value _ _ 4 2 (by decide) inc.q70four)
  have u0 : u69.val=0 := by omega
  have a0 : a69.val=0 := by omega
  have c0 : c71.val=0 := by omega
  have chosen : f71.val=8 ∧ t71.val=7 ∧ e71.val=0 ∧
      k71.val=1 ∧ w72.val=16 ∧ x72.val=15 := by
    rcases inc.middle with ⟨_,f8,t7,e0,k1,w16,x15⟩ |
      ⟨c1,_,_,_,_,_,_⟩
    · exact ⟨f8,t7,e0,k1,w16,x15⟩
    · omega
  have p_image : p70.val=4+A69.val :=
    inc.pval.trans (take_value _ _ 4 3 (by decide) entry70four)
  have p_source := inc.source70fourth
  have A69b : A69.val≤1 := Nat.le_of_lt_succ A69.isLt
  have Aone : A69.val=1 := by omega
  have p5 : p70.val=5 := by omega
  have cut69four : H rows base 69 4=1 := A69cut.symm.trans Aone
  have y_source := inc.source70fifth
  have h70b : h70.val≤1 := Nat.le_of_lt_succ h70.isLt
  have ychoices : y70.val=2 ∨ y70.val=11 := by omega
  have entry70five : (Q rows base 70).take 5=[5,1,3,5,y70.val] := by
    simpa only [u0,a0,c0,p5,Nat.mul_zero,Nat.add_zero] using inc.q70five
  have entry71five : (Q rows base 71).take 5=[13,6,4,8,7] := by
    simpa only [c0,chosen.1,chosen.2.1,Nat.mul_zero,Nat.add_zero] using inc.q71five
  have entry72five : (Q rows base 72).take 5=[7,13,8,16,15] := by
    simpa only [c0,chosen.2.2.2.2.1,chosen.2.2.2.2.2,
      Nat.mul_zero,Nat.add_zero] using inc.prior.q72five
  have cut71five : H rows base 71 5=1 := inc.kcut.symm.trans chosen.2.2.2.1
  obtain ⟨in69,in69cut,out69five⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have image69 : y70.val=q69%10+(q69+in69.val)%10 :=
    inc.yval.trans
      ((image_value _ _ 5 4 (by decide)
        (by simpa only [old.q69] using out69five)).trans (image69_five q69 in69.val))
  have link69four := actual_link width rows hc base hb 69 4 (by decide) hw5
  rw [←old.qval,←in69cut] at link69four
  have upper69 : q69≤11 := by
    rw [old.images.2.2.2]
    exact fifth69_upper z68 h68.val old.bounds.2.2.2.1 (Nat.le_of_lt_succ h68.isLt)
  have image69choices : q69%10+(q69+in69.val)%10=2 ∨
      q69%10+(q69+in69.val)%10=11 := by
    rcases ychoices with y2 | y11
    · exact Or.inl (image69.symm.trans y2)
    · exact Or.inr (image69.symm.trans y11)
  have qchoice := fifth69_selected q69 in69.val upper69
    (Nat.le_of_lt_succ in69.isLt) (link69four.symm.trans cut69four) image69choices
  have q11 : q69=11 := qchoice.1
  have in69zero : in69.val=0 := qchoice.2
  have y2 : y70.val=2 := by
    simpa only [q11,in69zero] using image69
  have cut69five : H rows base 69 5=0 := in69cut.symm.trans in69zero
  have q69five : (Q rows base 69).take 5=[12,10,1,2,11] := by
    simpa only [q11] using old.q69
  have q70five : (Q rows base 70).take 5=[5,1,3,5,2] := by
    simpa only [y2] using entry70five
  have earlier := incoming65_eight y65 n66 l67 z68 q69 e65.val f66.val g67.val h68.val
    old.bounds.1 old.bounds.2.1 old.bounds.2.2.1 old.bounds.2.2.2.1
    (Nat.le_of_lt_succ e65.isLt) (Nat.le_of_lt_succ f66.isLt)
    (Nat.le_of_lt_succ g67.isLt) (Nat.le_of_lt_succ h68.isLt)
    old.images.1 old.images.2.1 old.images.2.2.1 old.images.2.2.2
    old.source_link old.first_link old.middle_link q11
  let s := (Q rows base 69).getD 5 0
  let u := (Q rows base 70).getD 5 0
  let v := (Q rows base 71).getD 5 0
  let w := (Q rows base 72).getD 5 0
  have ext69 := actual_extend width rows hc base hb 69 5 (by decide) hw _ q69five
  have ext70 := actual_extend width rows hc base hb 70 5 (by decide) hw _ q70five
  have ext71 := actual_extend width rows hc base hb 71 5 (by decide) hw _ entry71five
  have ext72 := actual_extend width rows hc base hb 72 5 (by decide) hw _ entry72five
  have raw69 : (Q rows base 69).take 6=[12,10,1,2,11,s] := ext69.1
  have raw70 : (Q rows base 70).take 6=[5,1,3,5,2,u] := ext70.1
  have raw71 : (Q rows base 71).take 6=[13,6,4,8,7,v] := ext71.1
  have raw72 : (Q rows base 72).take 6=[7,13,8,16,15,w] := ext72.1
  obtain ⟨a,acut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨b,bcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨c,ccut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨d,dcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide) 6 (by decide) hw 5 (by decide)
  have ue : u=(s+1)%10+(s+a.val)%10 :=
    (image_value _ _ 6 5 (by decide) (by simpa only [raw69] using out69)).trans
      (image69_six s a.val)
  have ve : v=u%10+2+(u+b.val)/10 :=
    (image_value _ _ 6 5 (by decide) (by simpa only [raw70] using out70)).trans
      (image70_six u b.val ext70.2 (Nat.le_of_lt_succ b.isLt))
  have we : w=v%10+(v+c.val)%10 :=
    (image_value _ _ 6 5 (by decide) (by simpa only [raw71] using out71)).trans
      (image71_six v c.val)
  have xe : (Q rows base 73).getD 4 0=(w+1)%10+5+(w+d.val)/10 :=
    (image_value _ _ 5 4 (by decide) (by simpa only [raw72] using out72)).trans
      (image72_five w d.val ext72.2 (Nat.le_of_lt_succ d.isLt))
  have rec69 := actual_link width rows hc base hb 69 5 (by decide) hw
  change H rows base 69 5=(s+H rows base 69 6)/10 at rec69
  rw [←acut] at rec69
  have rec71 := actual_link width rows hc base hb 71 5 (by decide) hw
  change H rows base 71 5=(v+H rows base 71 6)/10 at rec71
  rw [←ccut] at rec71
  have selected := late_selected s u v w ((Q rows base 73).getD 4 0)
    a.val b.val c.val d.val ext69.2 ext70.2
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
    ue ve we xe (rec69.symm.trans cut69five) (rec71.symm.trans cut71five) lower73
  rcases selected with ⟨svalues,azero,u9,bone,v12,w_eq,x_eq⟩
  have czero : c.val=0 := by
    by_cases zero : c.val=0
    · exact zero
    · have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
      have cone : c.val=1 := by omega
      exact False.elim (phase70_trap width rows hc base hb hw
        (by simpa only [u9] using raw70) (bcut.symm.trans bone) (ccut.symm.trans cone))
  have w4 : w=4 := by simpa only [czero,Nat.add_zero] using w_eq
  have x10 : (Q rows base 73).getD 4 0=10 := by
    simpa only [czero,Nat.add_zero] using x_eq
  have rec72 := actual_link width rows hc base hb 72 5 (by decide) hw
  change H rows base 72 5=(w+H rows base 72 6)/10 at rec72
  rw [←dcut] at rec72
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have small72 : 4+d.val<10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left db 4) (by decide : 5<10)
  have quotient72 : (w+d.val)/10=0 := by
    rw [w4]
    exact Nat.div_eq_of_lt small72
  have zero72 : H rows base 72 5=0 := rec72.trans quotient72
  exact ⟨s,u,v,w,a,b,c,d,{
    sval := rfl
    uval := rfl
    vval := rfl
    wval := rfl
    bounds := ⟨ext69.2,ext70.2,ext71.2,ext72.2⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := raw69
    q70 := raw70
    q71 := raw71
    q72 := raw72
    forward69 := out69
    forward70 := out70
    forward71 := out71
    forward72 := out72
    images := ⟨ue,ve,we,xe⟩
    source_link := rec69.symm.trans cut69five
    middle_link := rec71.symm.trans cut71five
    selected := ⟨svalues,azero,u9,bone,v12,czero,w4⟩
    fifth73_ten := x10
    cut72five_zero := zero72
    sixth65_eight := old.yval.symm.trans earlier.1
    cut65six_one := old.ecut.symm.trans earlier.2.1
    sixth66_eighteen := old.nval.symm.trans earlier.2.2.1
    sixth67_eight := old.lval.symm.trans earlier.2.2.2.1
    cut67six_one := old.gcut.symm.trans earlier.2.2.2.2.1
    sixth68_eighteen := old.zval.symm.trans earlier.2.2.2.2.2 }⟩

/-- The complete wrapped history is retained. The final new cut72 witness is
identified with its earlier actual cut6 witness by Fin.ext. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNineNextFifteen.OriginalProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
        x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  columns : ColumnProfile rows base s69 u70 v71 w72 A69 B70 C71 D72
  cut72_join : D72=a72
  fifth73_ten : x73.val=10
  a73_one : a73.val=1
  c75_zero : c75.val=0
  r77_five : r77=5
  e77_one : e77.val=1
  g79_zero : g79.val=0
  next_one : t0=1
  q73 : (Q rows base 73).take 5=[11,12,15,13,10]
  next_row : (rows.getD (nextBase base) []).take 4=[17,3,6,1]

theorem profile_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineNextFifteen.OriginalProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h
        x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10) :
    ∃ s69 u70 v71 w72 : Nat, ∃ A69 B70 C71 D72 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h
        x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        s69 u70 v71 w72 A69 B70 C71 D72 := by
  have hw : 6≤width := Nat.le_trans (by decide : 6≤8) old.prior.prior.width_eight
  obtain ⟨y65,n66,l67,z68,q69,e65,f66,g67,h68,two⟩ :=
    old.prior.prior.two_column old.four69_two
  have lower73 : 10≤(Q rows base 73).getD 4 0 := by
    rw [←old.late.prior.prior.xval]
    exact old.late.prior.prior.fifth_lower
  obtain ⟨s69,u70,v71,w72,A69,B70,C71,D72,columns⟩ :=
    profile_columns width rows hc base hb hw y65 n66 l67 z68 q69 e65 f66 g67 h68
      two old.late.prior.prior.incoming lower73
  have join72 : D72=a72 :=
    Fin.ext (columns.dcut.trans old.late.prior.prior.a72cut.symm)
  have x10 : x73.val=10 := old.late.prior.prior.xval.trans columns.fifth73_ten
  have port : Terminal73FifteenLateRefined.SourcePort 10 a73.val c75.val r77 := by
    simpa only [x10] using old.late.source_port
  have source := source73_ten a73.val c75.val r77 port
  have selected := next_one r77 y78 z79 t0 e77.val g79.val
    (Nat.le_of_lt_succ e77.isLt) (Nat.le_of_lt_succ g79.isLt)
    source.2.2 old.late.image77 old.late.image78 old.late.image79 old.next_fourth
  have literal73 : (Q rows base 73).take 5=[11,12,15,13,10] := by
    simpa only [x10] using old.late.prior.prior.q73
  have nextrow : (rows.getD (nextBase base) []).take 4=[17,3,6,1] := by
    simpa only [selected.2.2] using old.next_row
  exact ⟨s69,u70,v71,w72,A69,B70,C71,D72,{
    prior := old
    columns := columns
    cut72_join := join72
    fifth73_ten := x10
    a73_one := source.1
    c75_zero := source.2.1
    r77_five := source.2.2
    e77_one := selected.1
    g79_zero := selected.2.1
    next_one := selected.2.2
    q73 := literal73
    next_row := nextrow }⟩

theorem caps_phase57_five_seventeen_four69two_next_one_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
    ∃ x73 u72 : Fin 19,
    ∃ B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u74 v75 w76 r77 y78 z79 t0 p2 : Nat,
    ∃ j0 j1 j2 j3 j4 : Fin 2,
    ∃ b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
    ∃ s69 u70 v71 w72 : Nat, ∃ A69 B70 C71 D72 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h
        x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        s69 u70 v71 w72 A69 B70 C71 D72 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
    u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,
    b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,old⟩ :=
    Terminal65SeventeenElevenTwelveNineNextFifteen.caps_phase57_five_seventeen_four69two_next_fifteen_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨s69,u70,v71,w72,A69,B70,C71,D72,profile⟩ :=
    profile_one width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h
        x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
    u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,
    b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,profile⟩

theorem caps_phase57_five_seventeen_four69two_next_one_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (rows.getD ((base+80)%240) []).take 4=[17,3,6,1] ∧
    (Q rows base 73).take 5=[11,12,15,13,10] ∧
    (Q rows base 69).take 5=[12,10,1,2,11] ∧
    (Q rows base 65).getD 5 0=8 ∧ H rows base 65 6=1 ∧
    (∃ p : Nat, p∈[4,5,6,13,14,15] ∧
      (rows.getD ((base+82)%240) []).take 4=[3,9,15,p]) ∧
    (∃ t : Nat, t∈[3,6,8] ∧
      (rows.getD ((base+85)%240) []).take 3=[7,10,t]) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,
    u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,
    b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,profile⟩ :=
    caps_phase57_five_seventeen_four69two_next_one_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have q69five : (Q rows base 69).take 5=[12,10,1,2,11] := by
    have cropped := congrArg (List.take 5) profile.columns.q69
    simpa only [List.take_take,Nat.min_eq_left (by decide : 5≤6)] using cropped
  refine ⟨profile.next_row,profile.q73,q69five,profile.columns.sixth65_eight,
    profile.columns.cut65six_one,⟨p2,profile.prior.phase2_fourth,?_⟩,?_⟩
  · rw [profile.prior.time2]
    exact profile.prior.incoming.incoming.source_four
  · refine ⟨_,profile.prior.incoming.phase5_values,?_⟩
    rw [profile.prior.time5]
    exact profile.prior.incoming.incoming.q5

#print axioms profile_columns
#print axioms profile_one
#print axioms caps_phase57_five_seventeen_four69two_next_one_profile
#print axioms caps_phase57_five_seventeen_four69two_next_one_values

end W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne
