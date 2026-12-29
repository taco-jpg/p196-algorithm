import P196.W20ScalarT240.Terminal55SevenEighthAlgebra
import P196.W20ScalarT240.Terminal57FiveHighWidthEight
import P196.W20ScalarT240.Terminal55SevenNineActual

namespace W20ScalarT240.Terminal55SevenEighth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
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

private theorem actual_cut6
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 7≤width)
    (p : List Nat) (hp : (rows.getD t []).take 7=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 7) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=(p.getD 6 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 6<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 6 =
        ((rows.getD t []).getD 6 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 7)/10 :=
      highCarryAt_eq _ _ 6 hi
    _ = (p.getD 6 0+e.val)/10 := by
      rw [take_value _ _ 7 6 (by decide) hp,←he]

private theorem seed_values (m y v h : Nat)
    (p : Terminal55SevenSixth.SourceSeed m y v h) :
    (m=9 ∨ m=14) ∧ (y=11 ∨ y=13) ∧ (v=3 ∨ v=7) := by
  have hm : m=9 ∨ m=14 := by
    rcases p.1 with ⟨hm,_⟩ | ⟨hm,_⟩
    · exact Or.inl hm
    · exact Or.inr hm
  rcases p.2 with ⟨hy,hv⟩ | ⟨hy,hv⟩
  · exact ⟨hm,Or.inl hy,Or.inl hv⟩
  · exact ⟨hm,Or.inr hy,Or.inr hv⟩

private theorem actual_cut7
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 8≤width)
    (q : List Nat) (hp : (rows.getD t []).take 8=q)
    (delta : Fin 2) (he : delta.val=highCarryAt (rows.getD t []) (scalarCarry t) 8) :
    highCarryAt (rows.getD t []) (scalarCarry t) 7=(q.getD 7 0+delta.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 7<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 7 =
        ((rows.getD t []).getD 7 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 8)/10 :=
      highCarryAt_eq _ _ 7 hi
    _ = (q.getD 7 0+delta.val)/10 := by
      rw [take_value _ _ 8 7 (by decide) hp,←he]

private theorem zero_bound (z u r alpha beta gamma : Nat)
    (ports : Terminal55SevenNine.NinePorts z u r alpha beta gamma)
    (hb : beta=0) (hg : gamma=0) : u≤9 := by
  by_cases hu : 10≤u
  · have other := ports.dual hu hb
    omega
  · omega

private theorem one_bound (z u r alpha beta gamma : Nat)
    (ports : Terminal55SevenNine.NinePorts z u r alpha beta gamma)
    (hb : beta=1) (hg : gamma=1) : 10≤u := by
  by_cases hu : u≤9
  · have other := ports.ordinary hu hb
    omega
  · omega

/-- Three new actual suffixes extend the complete accepted width-eight
profile. The old beta/gamma ports and the new epsilon/zeta ports are distinct. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2) : Prop where
  prior : Terminal57FiveHighWidthEight.ActualProfile width rows base m y v z u r s k
    A B a b e alpha beta gamma
  xval : x.val=(rows.getD (base+55) []).getD 7 0
  tval : t.val=(rows.getD (base+56) []).getD 7 0
  lval : l.val=(rows.getD (base+57) []).getD 6 0
  delta_cut : delta.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8
  epsilon_cut : epsilon.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8
  zeta_cut : zeta.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7
  q55 : (rows.getD (base+55) []).take 8=[7,6,7,m.val,y.val,z.val,r.val,x.val]
  q56 : (rows.getD (base+56) []).take 8=[14,12,15,9,v.val,u.val,s.val,t.val]
  q57 : (rows.getD (base+57) []).take 7=
    [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val,l.val]
  t_eq : t.val=eighth56 z.val r.val x.val delta.val
  l_eq : l.val=seventh57 u.val s.val t.val epsilon.val
  l_same_cut : l.val=(t.val+(s.val+u.val/10)/10)%10+(s.val+beta.val)%10
  cut55_link : (x.val+delta.val)/10=alpha.val
  cut56_link : (t.val+epsilon.val)/10=beta.val
  cut57_link : (l.val+zeta.val)/10=gamma.val
  nine_ports : s.val=9 → Terminal55SevenNine.NinePorts z.val u.val r.val
    alpha.val beta.val gamma.val
  equal_zero : s.val=9 → beta.val=0 → gamma.val=0 →
    u.val≤9 ∧ t.val=0 ∧ l.val=9 ∧ zeta.val=0
  equal_one : s.val=9 → beta.val=1 → gamma.val=1 →
    10≤u.val ∧ t.val=18 ∧ l.val=9 ∧ zeta.val=1

theorem caps_phase57_five_incoming_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k x t l : Fin 19,
    ∃ A B a b e alpha beta gamma delta epsilon zeta : Fin 2,
      ActualProfile width rows base m y v z u r s k x t l
        A B a b e alpha beta gamma delta epsilon zeta := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,widthp⟩ :=
    Terminal57FiveHighWidthEight.caps_phase57_five_high_width_eight_profile
      width rows hc base hb hfive hfourth
  let old := widthp.prior.prior
  have hw8 : 8≤width := widthp.width_eight
  have choices := seed_values m.val y.val v.val A.val old.prior.prior.seed
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let x0 := (rows.getD (base+55) []).getD 7 0
  have q55raw : (rows.getD (base+55) []).take 8=[7,6,7,m.val,y.val,z.val,r.val,x0] := by
    calc
      _ = (rows.getD (base+55) []).take 7 ++ [x0] :=
        take_succ_getD _ 7 (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      _ = [7,6,7,m.val,y.val,z.val,r.val,x0] :=
        congrArg (fun q : List Nat => q ++ [x0]) old.q55
  have xb : x0≤18 := ports55.2.2.1 x0
    (List.mem_of_mem_take (by rw [q55raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q55 : (rows.getD (base+55) []).take 8=[7,6,7,m.val,y.val,z.val,r.val,x.val] := q55raw
  obtain ⟨delta,delta_cut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+56) []).take 8=
    (step 55 ((rows.getD (base+55) []).take 8) delta.val).take 8 at out55
  rw [q55] at out55
  have last55 := (take_value _ _ 8 7 (by decide) out55).trans
    (source_eighth m.val y.val z.val r.val x.val delta.val choices.1 choices.2.1)
  let t : Fin 19 :=
    ⟨eighth56 z.val r.val x.val delta.val,Nat.lt_succ_of_le (eighth56_bound _ _ _ _)⟩
  have tval : t.val=(rows.getD (base+56) []).getD 7 0 := last55.symm
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  have q56 : (rows.getD (base+56) []).take 8=[14,12,15,9,v.val,u.val,s.val,t.val] := by
    calc
      _ = (rows.getD (base+56) []).take 7 ++ [(rows.getD (base+56) []).getD 7 0] :=
        take_succ_getD _ 7 (by rw [ports56.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      _ = (rows.getD (base+56) []).take 7 ++ [t.val] :=
        congrArg (fun n : Nat => (rows.getD (base+56) []).take 7 ++ [n]) tval.symm
      _ = [14,12,15,9,v.val,u.val,s.val,t.val] :=
        congrArg (fun q : List Nat => q ++ [t.val]) old.q56
  obtain ⟨epsilon,epsilon_cut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+57) []).take 7=
    (step 56 ((rows.getD (base+56) []).take 8) epsilon.val).take 7 at out56
  rw [q56] at out56
  have last56 := (take_value _ _ 7 6 (by decide) out56).trans
    (moving_eighth v.val u.val s.val t.val epsilon.val choices.2.2)
  let l : Fin 19 :=
    ⟨seventh57 u.val s.val t.val epsilon.val,Nat.lt_succ_of_le (seventh57_bound _ _ _ _)⟩
  have lval : l.val=(rows.getD (base+57) []).getD 6 0 := last56.symm
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have q57 : (rows.getD (base+57) []).take 7=
      [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val,l.val] := by
    calc
      _ = (rows.getD (base+57) []).take 6 ++ [(rows.getD (base+57) []).getD 6 0] :=
        take_succ_getD _ 6 (by rw [ports57.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      _ = (rows.getD (base+57) []).take 6 ++ [l.val] :=
        congrArg (fun n : Nat => (rows.getD (base+57) []).take 6 ++ [n]) lval.symm
      _ = [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val,l.val] :=
        congrArg (fun q : List Nat => q ++ [l.val]) old.q57
  have link55 := actual_cut7 width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) hw8 _ q55 delta delta_cut
  have first : (x.val+delta.val)/10=alpha.val := link55.symm.trans old.alpha_cut.symm
  have link56 := actual_cut7 width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) hw8 _ q56 epsilon epsilon_cut
  have second : (t.val+epsilon.val)/10=beta.val := link56.symm.trans old.beta_cut.symm
  let zeta : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7,
      Nat.lt_succ_of_le (ports57.2.2.2.2.1 7)⟩
  have zeta_cut : zeta.val=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7 := rfl
  have link57 := actual_cut6 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw7 _ q57 zeta zeta_cut
  have third : (l.val+zeta.val)/10=gamma.val := link57.symm.trans old.gamma_cut.symm
  have l_eq : l.val=seventh57 u.val s.val t.val epsilon.val := rfl
  have same_cut : l.val=(t.val+(s.val+u.val/10)/10)%10+(s.val+beta.val)%10 := by
    change (t.val+(s.val+u.val/10)/10)%10+(s.val+(t.val+epsilon.val)/10)%10=
      (t.val+(s.val+u.val/10)/10)%10+(s.val+beta.val)%10
    rw [second]
  have nine_ports : s.val=9 → Terminal55SevenNine.NinePorts
      z.val u.val r.val alpha.val beta.val gamma.val := by
    intro hs
    have actualNine : (rows.getD (base+56) []).getD 6 0=9 := old.sval.symm.trans hs
    have ports := Terminal55SevenNine.caps_phase57_five_incoming_nine_ports
      width rows hc base hb hfive hfourth actualNine
    simpa only [old.prior.prior.zval,old.prior.prior.uval,old.rval,
      old.alpha_cut,old.beta_cut,old.gamma_cut] using ports
  have equal_zero : s.val=9 → beta.val=0 → gamma.val=0 →
      u.val≤9 ∧ t.val=0 ∧ l.val=9 ∧ zeta.val=0 := by
    intro hs hb0 hg0
    have small := zero_bound z.val u.val r.val alpha.val beta.val gamma.val
      (nine_ports hs) hb0 hg0
    have value : l.val=seventh57 u.val 9 t.val epsilon.val := by
      simpa only [hs] using l_eq
    have refined := nine_equal_zero u.val t.val l.val epsilon.val zeta.val small
      (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ epsilon.isLt)
      (Nat.le_of_lt_succ zeta.isLt) (second.trans hb0) value (third.trans hg0)
    exact ⟨small,refined⟩
  have equal_one : s.val=9 → beta.val=1 → gamma.val=1 →
      10≤u.val ∧ t.val=18 ∧ l.val=9 ∧ zeta.val=1 := by
    intro hs hb1 hg1
    have large := one_bound z.val u.val r.val alpha.val beta.val gamma.val
      (nine_ports hs) hb1 hg1
    have value : l.val=seventh57 u.val 9 t.val epsilon.val := by
      simpa only [hs] using l_eq
    have refined := nine_equal_one u.val t.val l.val epsilon.val zeta.val large
      (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ t.isLt)
      (Nat.le_of_lt_succ epsilon.isLt) (Nat.le_of_lt_succ zeta.isLt)
      (second.trans hb1) value (third.trans hg1)
    exact ⟨large,refined⟩
  exact ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,{
    prior := widthp
    xval := rfl
    tval := tval
    lval := lval
    delta_cut := delta_cut
    epsilon_cut := epsilon_cut
    zeta_cut := zeta_cut
    q55 := q55
    q56 := q56
    q57 := q57
    t_eq := rfl
    l_eq := l_eq
    l_same_cut := same_cut
    cut55_link := first
    cut56_link := second
    cut57_link := third
    nine_ports := nine_ports
    equal_zero := equal_zero
    equal_one := equal_one }⟩

theorem caps_phase57_five_incoming_eighth_equations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    (rows.getD (base+56) []).getD 7 0=
      eighth56 ((rows.getD (base+55) []).getD 5 0)
        ((rows.getD (base+55) []).getD 6 0) ((rows.getD (base+55) []).getD 7 0)
        (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8) ∧
    (rows.getD (base+57) []).getD 6 0=
      (((rows.getD (base+56) []).getD 7 0+
        ((rows.getD (base+56) []).getD 6 0+(rows.getD (base+56) []).getD 5 0/10)/10)%10+
      ((rows.getD (base+56) []).getD 6 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)%10) ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=
      ((rows.getD (base+55) []).getD 7 0+
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8)/10 ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      ((rows.getD (base+56) []).getD 7 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8)/10 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=
      ((rows.getD (base+57) []).getD 6 0+
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7)/10 := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_eighth_profile width rows hc base hb hfive hfourth
  let old := p.prior.prior.prior
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [p.tval,old.prior.prior.zval,old.rval,p.xval,p.delta_cut] using p.t_eq
  · simpa only [p.lval,p.tval,old.sval,old.prior.prior.uval,old.beta_cut] using p.l_same_cut
  · simpa only [old.alpha_cut,p.xval,p.delta_cut] using p.cut55_link.symm
  · simpa only [old.beta_cut,p.tval,p.epsilon_cut] using p.cut56_link.symm
  · simpa only [old.gamma_cut,p.lval,p.zeta_cut] using p.cut57_link.symm

theorem caps_phase57_five_incoming_nine_equal_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (hbeta : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0)
    (hgamma : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0) :
    (rows.getD (base+56) []).getD 5 0≤9 ∧
    (rows.getD (base+56) []).getD 7 0=0 ∧
    (rows.getD (base+57) []).getD 6 0=9 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_eighth_profile width rows hc base hb hfive hfourth
  let old := p.prior.prior.prior
  have answer := p.equal_zero (old.sval.trans hs) (old.beta_cut.trans hbeta)
    (old.gamma_cut.trans hgamma)
  simpa only [old.prior.prior.uval,p.tval,p.lval,p.zeta_cut] using answer

theorem caps_phase57_five_incoming_nine_equal_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (hbeta : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1)
    (hgamma : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1) :
    10≤(rows.getD (base+56) []).getD 5 0 ∧
    (rows.getD (base+56) []).getD 7 0=18 ∧
    (rows.getD (base+57) []).getD 6 0=9 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_eighth_profile width rows hc base hb hfive hfourth
  let old := p.prior.prior.prior
  have answer := p.equal_one (old.sval.trans hs) (old.beta_cut.trans hbeta)
    (old.gamma_cut.trans hgamma)
  simpa only [old.prior.prior.uval,p.tval,p.lval,p.zeta_cut] using answer

#print axioms caps_phase57_five_incoming_eighth_profile
#print axioms caps_phase57_five_incoming_eighth_equations
#print axioms caps_phase57_five_incoming_nine_equal_zero
#print axioms caps_phase57_five_incoming_nine_equal_one
end W20ScalarT240.Terminal55SevenEighth
