import P196.W20ScalarT240.Terminal73FifteenThirteenIncomingAlgebra
import P196.W20ScalarT240.Terminal73FifteenEighteenClosedActual

namespace W20ScalarT240.Terminal73FifteenThirteenIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
private abbrev take_value := p196FifteenEighteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

private theorem extend_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs0 : 53≤s) (hs1 : s≤78) (hw5 : 5≤width)
    (front : List Nat) (entry : (Q rows base s).take 3=front) :
    ∃ p y : Fin 19,
      p.val=(Q rows base s).getD 3 0 ∧
      y.val=(Q rows base s).getD 4 0 ∧
      (Q rows base s).take 4=front++[p.val] ∧
      (Q rows base s).take 5=front++[p.val,y.val] := by
  have ht : base+s<240 := by omega
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc (base+s) ht)
  let p0 := (Q rows base s).getD 3 0
  have raw4 : (Q rows base s).take 4=front++[p0] := by
    calc
      _ = (Q rows base s).take 3++[p0] :=
        take_succ_getD _ 3 (by rw [ports.1]; omega)
      _ = front++[p0] := congrArg (fun q : List Nat => q++[p0]) entry
  have pb : p0≤18 := ports.2.2.1 p0
    (List.mem_of_mem_take (by rw [raw4]; simp))
  let p : Fin 19 := ⟨p0,Nat.lt_succ_of_le pb⟩
  let y0 := (Q rows base s).getD 4 0
  have raw5 : (Q rows base s).take 5=front++[p0,y0] := by
    calc
      _ = (Q rows base s).take 4++[y0] :=
        take_succ_getD _ 4 (by rw [ports.1]; omega)
      _ = front++[p0,y0] := by
        simpa only [List.append_assoc] using
          congrArg (fun q : List Nat => q++[y0]) raw4
  have yb : y0≤18 := ports.2.2.1 y0
    (List.mem_of_mem_take (by rw [raw5]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  exact ⟨p,y,rfl,rfl,raw4,raw5⟩

private theorem coefficient_transport (q model : List Nat) (r i : Nat)
    (hi : i<r) (image : q.take r=model.take r) :
    q.getD i 0=model.getD i 0 := by
  have actual := take_value q (model.take r) r i hi image
  have modeled := take_value model (model.take r) r i hi rfl
  exact actual.trans modeled.symm

/-- The complete prior69/72 history is retained. The new70 and71 cut4/cut5
witnesses are independent of the old69..72 cut3s and the retained72 cut4/cut5s. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (w x p y f t : Fin 19) (a4 a5 h j e k : Fin 2) : Prop where
  prior : Terminal73FifteenEighteenClosed.IncomingProfile
    width rows base u z a b c d w x a4 a5
  entry73 : (Q rows base 73).take 4=[11,12,15,13]
  pval : p.val=(Q rows base 70).getD 3 0
  yval : y.val=(Q rows base 70).getD 4 0
  fval : f.val=(Q rows base 71).getD 3 0
  tval : t.val=(Q rows base 71).getD 4 0
  hcut : h.val=highCarryAt (Q rows base 70) (scalarCarry (base+70)) 4
  jcut : j.val=highCarryAt (Q rows base 70) (scalarCarry (base+70)) 5
  ecut : e.val=highCarryAt (Q rows base 71) (scalarCarry (base+71)) 4
  kcut : k.val=highCarryAt (Q rows base 71) (scalarCarry (base+71)) 5
  q70four : (Q rows base 70).take 4=[5,1+9*u.val,3+9*a.val+4*c.val,p.val]
  q70five : (Q rows base 70).take 5=[5,1+9*u.val,3+9*a.val+4*c.val,p.val,y.val]
  q71four : (Q rows base 71).take 4=[13,6,4+4*c.val,f.val]
  q71five : (Q rows base 71).take 5=[13,6,4+4*c.val,f.val,t.val]
  image70four : (Q rows base 71).take 4=
    (step 70 [5,1+9*u.val,3+9*a.val+4*c.val,p.val] h.val).take 4
  image70five : (Q rows base 71).take 5=
    (step 70 [5,1+9*u.val,3+9*a.val+4*c.val,p.val,y.val] j.val).take 5
  image71four : (Q rows base 72).take 4=
    (step 71 [13,6,4+4*c.val,f.val] e.val).take 4
  image71five : (Q rows base 72).take 5=
    (step 71 [13,6,4+4*c.val,f.val,t.val] k.val).take 5
  link70three : b.val=(p.val+h.val)/10
  link70four : h.val=(y.val+j.val)/10
  link71three : c.val=(f.val+e.val)/10
  link71four : e.val=(t.val+k.val)/10
  fifth72 : x.val=6 ∨ x.val=15
  fourth71 : FourthPorts c.val f.val e.val w.val
  middle : MiddlePorts c.val f.val t.val e.val k.val w.val x.val
  source70fourth : p.val=5+c.val+9*b.val
  source70fifth : y.val=2+4*c.val+9*h.val
  cut71five : k.val=1
  cut72four : c.val+a4.val=1
  cut72three : d.val=a4.val

theorem caps_phase73_fifteen_thirteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,15,13]) :
    ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ∃ w x p y f t : Fin 19, ∃ a4 a5 h j e k : Fin 2,
        ActualProfile width rows base u z a b c d w x p y f t a4 a5 h j e k := by
  have entry3 : (Q rows base 73).take 3=[11,12,15] := by
    have cropped := congrArg (List.take 3) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using cropped
  obtain ⟨u,z,a,b,c,d,w,x,a4,a5,prior⟩ :=
    Terminal73FifteenEighteenClosed.caps_phase73_fifteen_incoming_profile
      width rows hc base hb entry3
  have hw5 := prior.width5
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have xb : x.val≤18 := Nat.le_of_lt_succ x.isLt
  have a5b : a5.val≤1 := Nat.le_of_lt_succ a5.isLt
  have fourth73 : (Q rows base 73).getD 3 0=13 :=
    take_value _ _ 4 3 (by decide) entry
  have fifthImage := coefficient_transport _ _ 4 3 (by decide) prior.image5
  rw [fourth73,coordinate72] at fifthImage
  have fifth72 := fifth72_inverse c.val w.val x.val a5.val cb xb a5b
    prior.fourth72 fifthImage
  obtain ⟨p,y,pval,yval,raw70four,raw70five⟩ :=
    extend_actual width rows hc base hb 70 (by decide) (by decide) hw5
      [5,1+9*u.val,3+9*a.val+4*c.val] prior.prior.literal70
  have q70four : (Q rows base 70).take 4=[5,1+9*u.val,3+9*a.val+4*c.val,p.val] :=
    raw70four
  have q70five : (Q rows base 70).take 5=[5,1+9*u.val,3+9*a.val+4*c.val,p.val,y.val] :=
    raw70five
  obtain ⟨f,t,fval,tval,raw71four,raw71five⟩ :=
    extend_actual width rows hc base hb 71 (by decide) (by decide) hw5
      [13,6,4+4*c.val] prior.prior.literal71
  have q71four : (Q rows base 71).take 4=[13,6,4+4*c.val,f.val] := raw71four
  have q71five : (Q rows base 71).take 5=[13,6,4+4*c.val,f.val,t.val] := raw71five
  obtain ⟨h,hcut,out70four⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  obtain ⟨j,jcut,out70five⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨e,ecut,out71four⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  obtain ⟨k,kcut,out71five⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have image70four : (Q rows base 71).take 4=
      (step 70 [5,1+9*u.val,3+9*a.val+4*c.val,p.val] h.val).take 4 := by
    simpa only [q70four] using out70four
  have image70five : (Q rows base 71).take 5=
      (step 70 [5,1+9*u.val,3+9*a.val+4*c.val,p.val,y.val] j.val).take 5 := by
    simpa only [q70five] using out70five
  have image71four : (Q rows base 72).take 4=
      (step 71 [13,6,4+4*c.val,f.val] e.val).take 4 := by
    simpa only [q71four] using out71four
  have image71five : (Q rows base 72).take 5=
      (step 71 [13,6,4+4*c.val,f.val,t.val] k.val).take 5 := by
    simpa only [q71five] using out71five
  have ht70 : base+70<240 := by omega
  have ht71 : base+71<240 := by omega
  have rec70three := actual_cut width rows hc (base+70) ht70 3 hw4 _ q70four h hcut
  change highCarryAt (Q rows base 70) (scalarCarry (base+70)) 3=
    (p.val+h.val)/10 at rec70three
  rw [←prior.prior.bcut] at rec70three
  have rec70four := actual_cut width rows hc (base+70) ht70 4 hw5 _ q70five j jcut
  change highCarryAt (Q rows base 70) (scalarCarry (base+70)) 4=
    (y.val+j.val)/10 at rec70four
  rw [←hcut] at rec70four
  have rec71three := actual_cut width rows hc (base+71) ht71 3 hw4 _ q71four e ecut
  change highCarryAt (Q rows base 71) (scalarCarry (base+71)) 3=
    (f.val+e.val)/10 at rec71three
  rw [←prior.prior.ccut] at rec71three
  have rec71four := actual_cut width rows hc (base+71) ht71 4 hw5 _ q71five k kcut
  change highCarryAt (Q rows base 71) (scalarCarry (base+71)) 4=
    (t.val+k.val)/10 at rec71four
  rw [←ecut] at rec71four
  have scalar71four := coefficient_transport _ _ 4 3 (by decide) image71four
  rw [←prior.wval,coordinate71_fourth] at scalar71four
  have fb : f.val≤18 := Nat.le_of_lt_succ f.isLt
  have tb : t.val≤18 := Nat.le_of_lt_succ t.isLt
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have kb : k.val≤1 := Nat.le_of_lt_succ k.isLt
  have fourth71 := fourth71_inverse c.val f.val e.val w.val cb fb eb
    rec71three.symm scalar71four prior.fourth72
  have fdiv : f.val/10=c.val := by
    rcases fourth71 with leftPort | rightPort
    · exact leftPort.2.2.2
    · exact rightPort.2.2.2
  have scalar71five := coefficient_transport _ _ 5 4 (by decide) image71five
  rw [←prior.xval,coordinate71_fifth,fdiv] at scalar71five
  have scalar70four := coefficient_transport _ _ 4 3 (by decide) image70four
  rw [←fval,coordinate70_fourth] at scalar70four
  have scalar70five := coefficient_transport _ _ 5 4 (by decide) image70five
  rw [←tval,coordinate70_fifth,←rec70four] at scalar70five
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have pb : p.val≤18 := Nat.le_of_lt_succ p.isLt
  have yb : y.val≤18 := Nat.le_of_lt_succ y.isLt
  have hb70 : h.val≤1 := Nat.le_of_lt_succ h.isLt
  have jb70 : j.val≤1 := Nat.le_of_lt_succ j.isLt
  have middle := middle_selected c.val f.val t.val e.val k.val w.val x.val
    a.val p.val y.val h.val cb tb eb kb ab pb hb70 fourth71
    rec71four.symm scalar71five fifth72 scalar70four scalar70five
  have source70 := source70_selected c.val f.val t.val e.val k.val w.val x.val
    a.val p.val y.val h.val j.val b.val ab pb yb hb70 jb70
    rec70three rec70four middle scalar70four scalar70five
  have cuts := common_cuts c.val f.val t.val e.val k.val w.val x.val
    d.val a4.val a5.val a5b middle prior.link72three prior.link72four
  exact ⟨u,z,a,b,c,d,w,x,p,y,f,t,a4,a5,h,j,e,k,{
    prior := prior
    entry73 := entry
    pval := pval
    yval := yval
    fval := fval
    tval := tval
    hcut := hcut
    jcut := jcut
    ecut := ecut
    kcut := kcut
    q70four := q70four
    q70five := q70five
    q71four := q71four
    q71five := q71five
    image70four := image70four
    image70five := image70five
    image71four := image71four
    image71five := image71five
    link70three := rec70three
    link70four := rec70four
    link71three := rec71three
    link71four := rec71four
    fifth72 := fifth72
    fourth71 := fourth71
    middle := middle
    source70fourth := source70.1
    source70fifth := source70.2
    cut71five := cuts.1
    cut72four := cuts.2.1
    cut72three := cuts.2.2 }⟩

theorem caps_phase73_fifteen_thirteen_incoming_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,15,13]) :
    ((Q rows base 71).take 5=[13,6,4,8,7] ∧
      (Q rows base 72).take 5=[7,13,8,16,15]) ∨
    ((Q rows base 71).take 5=[13,6,8,13,12] ∧
      (Q rows base 72).take 5=[7,13,17,7,6]) := by
  obtain ⟨u,z,a,b,c,d,w,x,p,y,f,t,a4,a5,h,j,e,k,profile⟩ :=
    caps_phase73_fifteen_thirteen_incoming_profile width rows hc base hb entry
  rcases profile.middle with ⟨c0,f8,t7,e0,k1,w16,x15⟩ |
    ⟨c1,f13,t12,e1,k1,w7,x6⟩
  · left
    constructor
    · simpa only [c0,f8,t7,Nat.mul_zero,Nat.add_zero] using profile.q71five
    · simpa only [c0,w16,x15,Nat.mul_zero,Nat.add_zero] using profile.prior.q72five
  · right
    constructor
    · simpa only [c1,f13,t12,Nat.mul_one] using profile.q71five
    · simpa only [c1,w7,x6,Nat.mul_one] using profile.prior.q72five

theorem caps_phase73_fifteen_thirteen_incoming_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 4=[11,12,15,13]) :
    highCarryAt (Q rows base 71) (scalarCarry (base+71)) 5=1 ∧
    highCarryAt (Q rows base 72) (scalarCarry (base+72)) 3=
      highCarryAt (Q rows base 72) (scalarCarry (base+72)) 4 ∧
    highCarryAt (Q rows base 71) (scalarCarry (base+71)) 3+
      highCarryAt (Q rows base 72) (scalarCarry (base+72)) 4=1 := by
  obtain ⟨u,z,a,b,c,d,w,x,p,y,f,t,a4,a5,h,j,e,k,profile⟩ :=
    caps_phase73_fifteen_thirteen_incoming_profile width rows hc base hb entry
  refine ⟨profile.kcut.symm.trans profile.cut71five,?_,?_⟩
  · exact profile.prior.prior.dcut.symm.trans
      (profile.cut72three.trans profile.prior.a4cut)
  · rw [←profile.prior.prior.ccut,←profile.prior.a4cut]
    exact profile.cut72four

#print axioms caps_phase73_fifteen_thirteen_incoming_profile
#print axioms caps_phase73_fifteen_thirteen_incoming_rows
#print axioms caps_phase73_fifteen_thirteen_incoming_cuts
end W20ScalarT240.Terminal73FifteenThirteenIncoming
