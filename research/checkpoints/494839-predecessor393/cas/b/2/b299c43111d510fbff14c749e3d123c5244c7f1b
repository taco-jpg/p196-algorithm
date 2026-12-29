import P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenWidthEight
import P196.W20ScalarT240.Terminal52OneElevenHighExcluded
import P196.W20ScalarT240.Terminal53IncomingBoundsActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenSource
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal53IncomingBounds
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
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
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

private theorem small_low (z c : Nat) (hz : z=1 ∨ z=6) (hc : c≤1) :
    (z+c)/10=0 := by rcases hz with rfl | rfl <;> omega

private theorem coordinate_eleven (x z : Nat)
    (h : (x=11 ∧ z=1) ∨ (x=16 ∧ z=6)) (hx : x=11) : z=1 := by omega

private theorem coordinate_sixteen (x z : Nat)
    (h : (x=11 ∧ z=1) ∨ (x=16 ∧ z=6)) (hx : x=16) : z=6 := by omega

structure NineProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (s t u v w z r y : Fin 19) (f D A : Fin 2) : Prop where
  prior : ExtendedProfile rows base s t u v w z f
  width_eight : 8≤width
  entry : (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
    (rows.getD (base+53) []).take 5=[12,14,10,11,6]
  xval : x.val=(rows.getD (base+53) []).getD 5 0
  rval : r.val=(rows.getD (base+52) []).getD 7 0
  yval : y.val=(rows.getD (base+53) []).getD 6 0
  Dcut : D.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8
  Acut : A.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7
  source_cut : (x.val=11 ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) ∨
    (x.val=16 ∧ highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0)
  fifth52 : v.val=12 ∨ v.val=16
  sixth52 : w.val=9
  cut52_six : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0
  seventh52 : (x.val=11 ∧ z.val=1) ∨ (x.val=16 ∧ z.val=6)
  f_link : f.val=(r.val+D.val)/10
  q52 : (rows.getD (base+52) []).take 8=
    [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val]
  q53 : (rows.getD (base+53) []).take 7=
    row53wide s.val t.val u.val v.val w.val z.val f.val ++ [y.val]
  image52 : (rows.getD (base+53) []).take 7=
    (step 52 [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val] D.val).take 7
  cell_image : y.val=r.val%10+(z.val+(r.val+D.val)/10)%10
  selected :
    (x.val=11 ∧ z.val=1 ∧ 9≤y.val ∧ y.val≤11 ∧ (y.val=11 → A.val=0)) ∨
    (x.val=16 ∧ z.val=6 ∧ 6≤y.val ∧ y.val≤9 ∧ (y.val=9 → A.val=0))

private theorem attach_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (x : Fin 19) (xval : x.val=(rows.getD (base+53) []).getD 5 0)
    (entry : (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
      (rows.getD (base+53) []).take 5=[12,14,10,11,6])
    (port : (x.val=11 ∧
        highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) ∨
      (x.val=16 ∧ highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0)) :
    ∃ (s t u v w z r y : Fin 19) (f D A : Fin 2),
      NineProfile width rows base x s t u v w z r y f D A := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  obtain ⟨s,t,u,v,w,z,f,p⟩ :=
    caps_phase52_incoming53_extended_profile width rows hc base hb hw7
  have small : (rows.getD (base+53) []).take 5=
      (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5 := by
    simpa only [List.take_take] using congrArg (List.take 5) p.q53
  have entryWide : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
      [12,10,5,6,2] ∨
      (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=[12,14,10,11,6] :=
    entry.elim (fun h => Or.inl (small.symm.trans h)) (fun h => Or.inr (small.symm.trans h))
  have valuesX : x.val=11 ∨ x.val=16 :=
    port.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have valueWide : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=x.val :=
    (take_value _ _ 6 5 (by decide) p.q53).symm.trans xval.symm
  have coordinates := incoming_sixth_coordinates
    s.val t.val u.val v.val w.val z.val f.val x.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
    (Nat.le_of_lt_succ f.isLt) entryWide valuesX valueWide
  have he52 := actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide))
  have ports52 := edge_ports width (base+52) _ _ he52
  have he53 := actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide))
  have ports53 := edge_ports width (base+53) _ _ he53
  let r : Fin 19 := ⟨(rows.getD (base+52) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports52.2.2.1)⟩
  let y : Fin 19 := ⟨(rows.getD (base+53) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports53.2.2.1)⟩
  let A : Fin 2 := ⟨highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7,
    Nat.lt_succ_of_le (ports53.2.2.2.2.1 7)⟩
  have index7 : 7<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  have index6 : 6<(rows.getD (base+52) []).length :=
    Nat.lt_trans (by decide : 6<7) index7
  have index53 : 6<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8
  have q52 : (rows.getD (base+52) []).take 8=
      [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val] := by
    simpa only [p.q52] using take_succ_getD (rows.getD (base+52) []) 7 index7
  have q53 : (rows.getD (base+53) []).take 7=
      row53wide s.val t.val u.val v.val w.val z.val f.val ++ [y.val] := by
    simpa only [p.q53] using take_succ_getD (rows.getD (base+53) []) 6 index53
  obtain ⟨D,Dcut,out52⟩ := actual_forward width rows hc base hb
    52 (by decide) 8 (by decide) hw8 7 (by decide)
  have image52 : (rows.getD (base+53) []).take 7=
      (step 52 [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val] D.val).take 7 := by
    simpa only [forwardPrefix,q52] using out52
  have fLink : f.val=(r.val+D.val)/10 := by
    simpa only [←p.fcut,←Dcut] using
      highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 7 index7
  have smallZ : z.val=1 ∨ z.val=6 :=
    coordinates.2.2.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have low7 : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7=0 := by
    calc
      _=((rows.getD (base+52) []).getD 6 0+
          lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 :=
        lowCarryAt_succ _ _ 6 index6
      _=(z.val+lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 :=
        congrArg (fun n => (n+
          lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10) p.zval.symm
      _=0 := small_low _ _ smallZ (ports52.2.2.2.1 6)
  have facts := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by simpa only [facts.2.1] using he52
  have clock52 : clock (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have cell := moving_cell width (base+52) _ _ edge52 clock52 advance52 6
    (Nat.lt_of_lt_of_le (by decide : 6+1<8) hw8)
  have cellImage : y.val=r.val%10+(z.val+(r.val+D.val)/10)%10 := by
    rw [lowDigitAt_eq _ _ 7 index7,highDigitAt_eq _ _ 6 index6,
      low7,←p.zval,←p.fcut,fLink] at cell
    simpa only [Nat.add_zero] using cell
  have link53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=
      (y.val+A.val)/10 := by
    simpa only [] using
      highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 6 index53
  have selected :
      (x.val=11 ∧ z.val=1 ∧ 9≤y.val ∧ y.val≤11 ∧ (y.val=11 → A.val=0)) ∨
      (x.val=16 ∧ z.val=6 ∧ 6≤y.val ∧ y.val≤9 ∧ (y.val=9 → A.val=0)) := by
    rcases port with ⟨hx,cut6⟩ | ⟨hx,cut6⟩
    · have hz := coordinate_eleven _ _ coordinates.2.2.2 hx
      have cellOne := cellImage
      rw [hz] at cellOne
      have bounds := one_tail_bounds r.val D.val A.val y.val
        (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ D.isLt)
        (Nat.le_of_lt_succ A.isLt) cellOne (link53.symm.trans cut6)
      refine Or.inl ⟨hx,hz,bounds.1,bounds.2,?_⟩
      intro hy
      exact Terminal52OneElevenHighExcluded.caps_phase52_one_phase53_eleven_cut53_zero
        width rows hc base hb hw8 (p.zval.symm.trans hz) hy
    · have hz := coordinate_sixteen _ _ coordinates.2.2.2 hx
      have cellSix := cellImage
      rw [hz] at cellSix
      have bounds := six_tail_bounds r.val D.val A.val y.val
        (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ D.isLt)
        (Nat.le_of_lt_succ A.isLt) cellSix (link53.symm.trans cut6)
      exact Or.inr ⟨hx,hz,bounds.1,bounds.2.1,bounds.2.2⟩
  exact ⟨s,t,u,v,w,z,r,y,f,D,A,{
    prior := p
    width_eight := hw8
    entry := entry
    xval := xval
    rval := rfl
    yval := rfl
    Dcut := Dcut
    Acut := rfl
    source_cut := port
    fifth52 := coordinates.1
    sixth52 := coordinates.2.1
    cut52_six := p.cut6.trans coordinates.2.2.1
    seventh52 := coordinates.2.2.2
    f_link := fLink
    q52 := q52
    q53 := q53
    image52 := image52
    cell_image := cellImage
    selected := selected }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  boundary : ∃ (p s k : Fin 19) (C D E : Fin 2),
    Terminal56SixSixteenSixteenWidthEight.WidthProfile width rows base p s k C D E
  source : ∃ (j : Fin 3) (x : Fin 19) (a b c : Fin 2),
    Terminal56SixSixteenSixthSource.ActualProfile width rows base j x a b c ∧
      ((j.val=1 ∧ ((x.val=1 ∧ a.val=1) ∨ (x.val=6 ∧ a.val=0))) ∨
       ((j.val=0 ∨ j.val=2) ∧ ∃ (s t u v w z r y : Fin 19) (f D A : Fin 2),
         NineProfile width rows base x s t u v w z r y f D A))

theorem caps_phase56_six_sixteen_sixteen_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    OriginalProfile width rows base := by
  obtain ⟨p0,s0,k0,C0,D0,E0,boundary⟩ :=
    Terminal56SixSixteenSixteenWidthEight.caps_phase56_six_sixteen_sixteen_width_profile
      width rows hc base hb h56 h16 hSixteen
  obtain ⟨j,x,a,b,c,prior⟩ := boundary.incoming.prior
  have value56 := take_value _ _ 6 5 (by decide) prior.q56
  have w16 := value56.symm.trans hSixteen
  have selected : Terminal56SixSixteenSixthSource.Selection j.val x.val a.val 16 := by
    simpa only [hSixteen] using prior.selection
  have projected := source_sixteen j.val x.val a.val selected
  have outer (hj : j.val=0 ∨ j.val=2)
      (pair : (x.val=11 ∧ a.val=1) ∨ (x.val=16 ∧ a.val=0)) :
      ∃ (s t u v w z r y : Fin 19) (f D A : Fin 2),
        NineProfile width rows base x s t u v w z r y f D A := by
    have entry : (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
        (rows.getD (base+53) []).take 5=[12,14,10,11,6] := by
      rcases hj with h0 | h2
      · have ej : j=(0 : Fin 3) := Fin.ext h0
        exact Or.inl (by
          simpa [Terminal56SixSixteenSixthSource.source53,ej] using prior.five53)
      · have ej : j=(2 : Fin 3) := Fin.ext h2
        exact Or.inr (by
          simpa [Terminal56SixSixteenSixthSource.source53,ej] using prior.five53)
    have port : (x.val=11 ∧
        highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) ∨
        (x.val=16 ∧ highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0) := by
      rcases pair with ⟨hx,ha⟩ | ⟨hx,ha⟩
      · exact Or.inl ⟨hx,prior.acut.symm.trans ha⟩
      · exact Or.inr ⟨hx,prior.acut.symm.trans ha⟩
    exact attach_nine width rows hc base hb boundary.width_eight x prior.xval entry port
  refine {
    boundary := ⟨p0,s0,k0,C0,D0,E0,boundary⟩
    source := ⟨j,x,a,b,c,prior,?_⟩ }
  rcases projected with ⟨hj,pair⟩ | ⟨hj,pair⟩ | ⟨hj,pair⟩
  · exact Or.inr ⟨Or.inl hj,outer (Or.inl hj) pair⟩
  · exact Or.inl ⟨hj,pair⟩
  · exact Or.inr ⟨Or.inr hj,outer (Or.inr hj) pair⟩

private theorem forget_seventh52 (x z y a : Nat)
    (selected :
      (x=11 ∧ z=1 ∧ 9≤y ∧ y≤11 ∧ (y=11 → a=0)) ∨
      (x=16 ∧ z=6 ∧ 6≤y ∧ y≤9 ∧ (y=9 → a=0))) :
    (x=11 ∧ 9≤y ∧ y≤11 ∧ (y=11 → a=0)) ∨
    (x=16 ∧ 6≤y ∧ y≤9 ∧ (y=9 → a=0)) := by
  rcases selected with ⟨hx,_,hlo,hhi,hzero⟩ | ⟨hx,_,hlo,hhi,hzero⟩
  · exact Or.inl ⟨hx,hlo,hhi,hzero⟩
  · exact Or.inr ⟨hx,hlo,hhi,hzero⟩

theorem caps_phase56_six_sixteen_sixteen_source_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+53) []).take 5=[12,10,5,6,7] ∨
    (((rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
      (rows.getD (base+53) []).take 5=[12,14,10,11,6]) ∧
      (((rows.getD (base+53) []).getD 5 0=11 ∧
        9≤(rows.getD (base+53) []).getD 6 0 ∧
        (rows.getD (base+53) []).getD 6 0≤11 ∧
        ((rows.getD (base+53) []).getD 6 0=11 →
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0)) ∨
       ((rows.getD (base+53) []).getD 5 0=16 ∧
        6≤(rows.getD (base+53) []).getD 6 0 ∧
        (rows.getD (base+53) []).getD 6 0≤9 ∧
        ((rows.getD (base+53) []).getD 6 0=9 →
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0)))) := by
  have p := caps_phase56_six_sixteen_sixteen_source_profile
    width rows hc base hb h56 h16 hSixteen
  obtain ⟨j,x,a,b,c,prior,choice⟩ := p.source
  rcases choice with ⟨hj,_⟩ | ⟨_,s,t,u,v,w,z,r,y,f,D,A,q⟩
  · have ej : j=(1 : Fin 3) := Fin.ext hj
    exact Or.inl (by
      simpa [Terminal56SixSixteenSixthSource.source53,ej] using prior.five53)
  · refine Or.inr ⟨q.entry,?_⟩
    have selected := forget_seventh52 x.val z.val y.val A.val q.selected
    simpa only [q.xval,q.yval,q.Acut] using selected

private theorem middle_not_eleven (x a : Nat)
    (h : (x=1 ∧ a=1) ∨ (x=6 ∧ a=0)) (hx : x=11) : False := by omega

private theorem selected_eleven_zero (x z y a : Nat)
    (selected :
      (x=11 ∧ z=1 ∧ 9≤y ∧ y≤11 ∧ (y=11 → a=0)) ∨
      (x=16 ∧ z=6 ∧ 6≤y ∧ y≤9 ∧ (y=9 → a=0)))
    (hx : x=11) (hy : y=11) : a=0 := by
  rcases selected with ⟨_,_,_,_,hzero⟩ | ⟨h16,_,_,_,_⟩
  · exact hzero hy
  · omega

theorem caps_phase56_six_sixteen_sixteen_eleven_cut53_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (sixth53 : (rows.getD (base+53) []).getD 5 0=11)
    (seventh53 : (rows.getD (base+53) []).getD 6 0=11) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0 := by
  have p := caps_phase56_six_sixteen_sixteen_source_profile
    width rows hc base hb h56 h16 hSixteen
  obtain ⟨j,x,a,b,c,prior,choice⟩ := p.source
  rcases choice with ⟨_,middle⟩ | ⟨_,s,t,u,v,w,z,r,y,f,D,A,q⟩
  · exact False.elim (middle_not_eleven x.val a.val middle (prior.xval.trans sixth53))
  · have zero := selected_eleven_zero x.val z.val y.val A.val q.selected
      (q.xval.trans sixth53) (q.yval.trans seventh53)
    exact q.Acut.symm.trans zero

#print axioms caps_phase56_six_sixteen_sixteen_source_profile
#print axioms caps_phase56_six_sixteen_sixteen_source_seventh
#print axioms caps_phase56_six_sixteen_sixteen_eleven_cut53_zero
end W20ScalarT240.Terminal56SixSixteenSixteenSource
