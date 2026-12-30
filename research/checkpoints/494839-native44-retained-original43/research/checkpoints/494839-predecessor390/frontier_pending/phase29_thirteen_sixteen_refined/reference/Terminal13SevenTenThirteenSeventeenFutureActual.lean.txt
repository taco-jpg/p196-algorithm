import P196.W20ScalarT240.Terminal13SevenTenThirteenSeventeenFutureAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenSeventeenActual
import P196.W20ScalarT240.Terminal29FourthActual
import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal13SevenTenThirteenSeventeenFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤37) : base+t<240 := by omega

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

private theorem phases_twenty_six (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+26)-1=base+25 ∧
    ((base+25)+1)%240=base+26 ∧ ((base+26)+1)%240=base+27 ∧
    clock ((base+26)-1)=0 ∧ advance ((base+26)-1)≠1 ∧
    clock (base+26)=1 ∧ advance (base+26)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem low_twenty_five (l : Nat) (hl : l≤1) :
    (norm [8,12,14,13,9] l).2=1 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

private theorem low_twenty_six (l : Nat) (hl : l≤1) :
    (norm [17,5,10,7,9] l).2=0 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem caps_phase26_nine_opposite_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,9])
    (q26 : (rows.getD (base+26) []).take 5=[17,5,10,7,9])
    (h25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=0) :
    highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5+
      highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=1 := by
  rcases phases_twenty_six base hb with ⟨prev,next25,next26,cl25,ad25,cl26,ad26⟩
  have ea:=actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide))
  have eb:=actual_edge width rows hc (base+26) (phase_lt base 26 hb (by decide))
  rw [next25] at ea
  rw [next26] at eb
  have ea' : edgeB width ((base+26)-1) (rows.getD (base+25) []) (rows.getD (base+26) [])=true := by
    simpa only [prev] using ea
  have pa:=edge_ports width (base+26) _ _ eb
  have pc:=edge_ports width (base+27) _ _
    (actual_edge width rows hc (base+27) (phase_lt base 27 hb (by decide)))
  have bb:=pa.2.2.2.2.1 5
  have cb:=pc.2.2.2.2.1 5
  have la : lowCarryAt (rows.getD (base+25) []) (leftLow (base+25) (cut (base+25))) 5=1 := by
    change (norm ((rows.getD (base+25) []).take 5) _).2=1
    rw [q25]
    exact low_twenty_five _ (leftLow_le_one _ _)
  have lb : lowCarryAt (rows.getD (base+26) []) (leftLow (base+26) (cut (base+26))) 5=0 := by
    change (norm ((rows.getD (base+26) []).take 5) _).2=0
    rw [q26]
    exact low_twenty_six _ (leftLow_le_one _ _)
  have value26 : (rows.getD (base+26) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q26
  have previous : highDigitAt (rows.getD (base+26) []) (scalarCarry (base+26)) 4=
      (9+highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5)%10 := by
    rw [highDigitAt_eq _ _ 4 (by rw [pa.1]; omega),value26]
  have bs : highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5=0 ∨
      highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5=1 := by omega
  have cs : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=0 ∨
      highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=1 := by omega
  rcases bs with b0 | b1 <;> rcases cs with c0 | c1
  · have dead:=ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+26)
      (rows.getD (base+25) []) (rows.getD (base+26) []) (rows.getD (base+27) [])
      ea' eb cl25 ad25 cl26 ad26 5 (by decide) hw
      (by simpa only [prev] using la) (by simpa only [prev] using h25)
      lb b0 (by simpa only [next26] using c0)
      (by rw [previous,b0])
    exact False.elim dead
  · omega
  · omega
  · have trapped:=ShiftedColumnTrap.shifted_no_trap width (base+26)
      (rows.getD (base+25) []) (rows.getD (base+26) []) (rows.getD (base+27) [])
      ea' eb cl25 ad25 cl26 ad26 5 (by decide) hw lb b1
      (by simpa only [next26] using c1) (by rw [previous,b1])
    exact False.elim trapped

theorem caps_phase29_thirteen_seventeen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q29 : (rows.getD (base+29) []).take 4=[17,11,13,17]) : False := by
  obtain ⟨i,x,a,b,c,d,u,v,p⟩ :=
    Terminal29Fourth.caps_phase29_fourth_profile width rows hc base hb
  have value2 : (rows.getD (base+29) []).getD 2 0=13 :=
    take_value _ _ 4 2 (by decide) q29
  have old2 : (rows.getD (base+29) []).getD 2 0=12+i.val :=
    take_value _ _ 4 2 (by decide) p.q29
  have iv : i.val=1 := by omega
  have xv : x.val=17 :=
    p.xval.trans (take_value _ _ 4 3 (by decide) q29)
  have ieq : i=(1 : Fin 2) := Fin.ext iv
  have xeq : x=(17 : Fin 19) := Fin.ext xv
  have uv : u.val=1 := p.reduced.1.trans iv
  have vv : v.val=1 := by
    have vr:=p.reduced.2.1
    have ab:=a.isLt
    rw [xv] at vr
    omega
  have value33 : (rows.getD (base+33) []).getD 2 0=
      (Terminal29Fourth.row33 i x a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) p.q33
  have cover:=Terminal33TripleFuture.caps_phase33_third_cover width rows hc base hb
  rw [←p.ucut,←p.vcut,uv,vv,value33,ieq,xeq] at cover
  apply Terminal29Fourth.caps_phase33_bad_cases_excluded width rows hc base hb
  rw [←p.ucut,←p.vcut,uv,vv,value33,ieq,xeq]
  exact seventeen_bad a b c d cover

structure FutureProfile (rows : List (List Nat)) (base : Nat)
    (g i z p a b c d : Fin 2) : Prop where
  retained : Terminal13SevenTenThirteenSeventeen.ReturnProfile rows base g i z p a b c
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5
  q28 : (rows.getD (base+28) []).take 5=
    row28 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val
  q29 : (rows.getD (base+29) []).take 4=
    row29 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val d.val
  refined : Refined (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val)
    p.val a.val b.val c.val ((rows.getD (base+29) []).take 4)
  prior29 : ∃ j : Fin 2, ∃ x : Fin 19, ∃ A B C D U V : Fin 2,
    Terminal29Fourth.ActualProfile rows base j x A B C D U V
  prior33 : ∃ U V : Fin 2, ∃ x : Fin 19, ∃ A B C D H : Fin 2,
    Terminal33TripleFuture.ActualProfile rows base U V x A B C D H
  cut33_two : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=p.val
  cut35_two : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1
  pair33 : (rows.getD (base+33) []).take 2=[10,3+4*p.val]

private theorem future_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (g i z p a b c : Fin 2)
    (r : Terminal13SevenTenThirteenSeventeen.ReturnProfile rows base g i z p a b c) :
    ∃ d : Fin 2, FutureProfile rows base g i z p a b c d := by
  have q27 : (rows.getD (base+27) []).take 5=
      row27 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val := r.q27
  obtain ⟨c',craw,e27⟩:=caps_forward_prefix width rows hc base hb
    27 (by decide) 5 (by decide) hw 5 (by decide)
  have same_c : c'.val=c.val := craw.trans r.zcut.symm
  have q28 : (rows.getD (base+28) []).take 5=
      row28 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val := by
    change (rows.getD (base+28) []).take 5=
      (step 27 ((rows.getD (base+27) []).take 5) c'.val).take 5 at e27
    simpa only [q27,same_c,row28] using e27
  obtain ⟨d,dc,e28⟩:=caps_forward_prefix width rows hc base hb
    28 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 5 := dc
  have q29 : (rows.getD (base+29) []).take 4=
      row29 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val d.val := by
    change (rows.getD (base+29) []).take 4=
      (step 28 ((rows.getD (base+28) []).take 5) d.val).take 4 at e28
    simpa only [q28,row29] using e28
  have selected : Refined (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val)
      p.val a.val b.val c.val ((rows.getD (base+29) []).take 4) := by
    rcases r.selected with h | h | h | h
    · obtain ⟨hg,hi,hz,hp,ha⟩:=h
      have ss : Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val=9 := by
        simp only [Terminal13SevenTenThirteenSeventeen.fifth25,hg,hi,hz]
      have fixed25 : (rows.getD (base+25) []).take 5=[8,12,14,13,9] := by
        simpa only [ss] using r.q25
      have fixed26 : (rows.getD (base+26) []).take 5=[17,5,10,7,9] := by
        calc
          _ = row26 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val := r.q26
          _ = row26 9 0 := by rw [ss,ha]
          _ = [17,5,10,7,9] := (trace_nine_zero b c d).1
      have sum_actual:=caps_phase26_nine_opposite_cuts width rows hc base hb hw
        fixed25 fixed26 (r.acut.symm.trans ha)
      have sum : b.val+c.val=1 := by
        simpa only [←r.bcut,←r.zcut] using sum_actual
      have fixed29 : (rows.getD (base+29) []).take 4=[17,11,12,12+b.val] := by
        calc
          _ = row29 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val d.val := q29
          _ = row29 9 0 b.val c.val d.val := by rw [ss,ha]
          _ = [17,11,12,11+2*b.val+c.val] := (trace_nine_zero b c d).2.2.2
          _ = [17,11,12,12+b.val] := congrArg (fun t : Nat => [17,11,12,t]) (by omega)
      exact Or.inl ⟨ss,hp,ha,sum,fixed29⟩
    · obtain ⟨hg,hi,hz,hp,ha⟩:=h
      have ss : Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val=9 := by
        simp only [Terminal13SevenTenThirteenSeventeen.fifth25,hg,hi,hz]
      have raw29 : (rows.getD (base+29) []).take 4=[17,11,13,16+c.val] := by
        calc
          _ = row29 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val d.val := q29
          _ = row29 9 1 b.val c.val d.val := by rw [ss,ha]
          _ = [17,11,13,16+c.val] := (trace_nine_one b c d).2.2.2
      have cc : c.val=0 := by
        have choices : c.val=0 ∨ c.val=1 := by omega
        rcases choices with c0 | c1
        · exact c0
        · exact False.elim (caps_phase29_thirteen_seventeen_excluded width rows hc base hb
            (by simpa only [c1] using raw29))
      have fixed29 : (rows.getD (base+29) []).take 4=[17,11,13,16] := by
        simpa only [cc] using raw29
      exact Or.inr (Or.inl ⟨ss,hp,ha,cc,fixed29⟩)
    · obtain ⟨hg,hi,hz,hp,ha,hc0⟩:=h
      have ss : Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val=10 := by
        simp only [Terminal13SevenTenThirteenSeventeen.fifth25,hg,hi,hz]
      have fixed29 : (rows.getD (base+29) []).take 4=[17,11,13,18] := by
        calc
          _ = row29 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val d.val := q29
          _ = row29 10 0 b.val 0 d.val := by rw [ss,ha,hc0]
          _ = [17,11,13,18] := (trace_ten b d).2.2.2
      exact Or.inr (Or.inr (Or.inl ⟨ss,hp,ha,hc0,fixed29⟩))
    · obtain ⟨hg,hi,hz,hp,ha,hc0⟩:=h
      have ss : Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val=14 := by
        simp only [Terminal13SevenTenThirteenSeventeen.fifth25,hg,hi,hz]
      have fixed29 : (rows.getD (base+29) []).take 4=[17,11,13,18] := by
        calc
          _ = row29 (Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val z.val) a.val b.val c.val d.val := q29
          _ = row29 14 1 b.val 0 d.val := by rw [ss,ha,hc0]
          _ = [17,11,13,18] := (trace_fourteen b d).2.2.2
      exact Or.inr (Or.inr (Or.inr ⟨ss,hp,ha,hc0,fixed29⟩))
  have ports:=refined_ports _ _ _ _ _ _ (Nat.le_of_lt_succ b.isLt) selected
  have third29 : (rows.getD (base+29) []).getD 2 0=12+p.val := by
    simpa only [take_getD _ 4 2 (by decide)] using ports.1
  have fourth29 : (rows.getD (base+29) []).getD 3 0=12 ∨
      (rows.getD (base+29) []).getD 3 0=13 ∨
      (rows.getD (base+29) []).getD 3 0=16 ∨
      (rows.getD (base+29) []).getD 3 0=18 := by
    simpa only [take_getD _ 4 3 (by decide)] using ports.2
  obtain ⟨j,x,A,B,C,D,U,V,old⟩:=
    Terminal29Fourth.caps_phase29_fourth_profile width rows hc base hb
  have old_third : (rows.getD (base+29) []).getD 2 0=12+j.val :=
    take_value _ _ 4 2 (by decide) old.q29
  have jp : j.val=p.val := by omega
  have cut33_two : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=p.val :=
    old.ucut.symm.trans (old.reduced.1.trans jp)
  have V1 : V.val=1 := by
    have xv:=old.xval
    have vr:=old.reduced.2.1
    have boundA:=A.isLt
    omega
  have cut35_two : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1 :=
    old.vcut.symm.trans V1
  obtain ⟨uu,vv,xx,aa,bb,cc,dd,hh,full33⟩:=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have pair_raw : (rows.getD (base+33) []).take 2=[10,1+4*uu.val+2*vv.val] := by
    have h:=congrArg (List.take 2) full33.q33
    simpa only [List.take_take] using h
  have uuval : uu.val=p.val := full33.ucut.trans cut33_two
  have vvval : vv.val=1 := full33.vcut.trans cut35_two
  have pair33 : (rows.getD (base+33) []).take 2=[10,3+4*p.val] := by
    exact pair_raw.trans (congrArg (fun t : Nat => [10,t]) (by omega))
  refine ⟨d,?_⟩
  exact { retained:=r, dcut:=dcut, q28:=q28, q29:=q29, refined:=selected
          prior29:=⟨j,x,A,B,C,D,U,V,old⟩
          prior33:=⟨uu,vv,xx,aa,bb,cc,dd,hh,full33⟩
          cut33_two:=cut33_two, cut35_two:=cut35_two, pair33:=pair33 }

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenSeventeen.ActualProfile width rows base k11
  future : ∃ g i z p a b c d : Fin 2, FutureProfile rows base g i z p a b c d
  width_ten : 10≤width
  fourth29 : (rows.getD (base+29) []).getD 3 0=12 ∨
    (rows.getD (base+29) []).getD 3 0=13 ∨
    (rows.getD (base+29) []).getD 3 0=16 ∨
    (rows.getD (base+29) []).getD 3 0=18
  cut35_two : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1
  cut33_cut25 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4
  pair33 : (rows.getD (base+33) []).take 2=
    [10,3+4*highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4]

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ActualProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenSeventeen.caps_low11_phase13_seven_ten_thirteen_seventeen_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨g,_seed,_early,rest⟩:=prior.joint
  obtain ⟨i,_j,z,_k,p,a,b,c,_middle,retained⟩:=rest
  obtain ⟨d,future⟩:=future_actual width rows hc base hb
    (by have h:=prior.width_ten; omega) g i z p a b c retained
  have ports:=refined_ports _ _ _ _ _ _ (Nat.le_of_lt_succ b.isLt) future.refined
  have fourth29 : (rows.getD (base+29) []).getD 3 0=12 ∨
      (rows.getD (base+29) []).getD 3 0=13 ∨
      (rows.getD (base+29) []).getD 3 0=16 ∨
      (rows.getD (base+29) []).getD 3 0=18 := by
    simpa only [take_getD _ 4 3 (by decide)] using ports.2
  exact { prior:=prior, future:=⟨g,i,z,p,a,b,c,d,future⟩
          width_ten:=prior.width_ten, fourth29:=fourth29
          cut35_two:=future.cut35_two
          cut33_cut25:=future.cut33_two.trans retained.pcut
          pair33:=by simpa only [retained.pcut] using future.pair33 }

theorem caps_low11_phase13_seven_ten_thirteen_seventeen_future_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    10≤width ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1 ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4 ∧
    (rows.getD (base+33) []).take 2=
      [10,3+4*highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4] ∧
    ((rows.getD (base+29) []).getD 3 0=12 ∨
      (rows.getD (base+29) []).getD 3 0=13 ∨
      (rows.getD (base+29) []).getD 3 0=16 ∨
      (rows.getD (base+29) []).getD 3 0=18) := by
  have p:=caps_low11_phase13_seven_ten_thirteen_seventeen_future_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  exact ⟨p.width_ten,p.cut35_two,p.cut33_cut25,p.pair33,p.fourth29⟩

#print axioms caps_phase26_nine_opposite_cuts
#print axioms caps_phase29_thirteen_seventeen_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_future_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_seventeen_future_ports
end W20ScalarT240.Terminal13SevenTenThirteenSeventeenFuture
