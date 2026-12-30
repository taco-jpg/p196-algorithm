import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceActual
import P196.W20ScalarT240.Terminal53FiveSixSevenIncomingActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenSeventh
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

private theorem quotient_zero_upper (x c : Nat) (cut : (x+c)/10=0) : x≤9 := by omega

private theorem add_lower (l h y : Nat) (lower : 1≤h) (image : y=l+h) :
    1≤y := by omega

private theorem middle_source (x a : Nat) (lower : 3≤x)
    (casesX : (x=1 ∧ a=1) ∨ (x=6 ∧ a=0)) : x=6 ∧ a=0 := by omega

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x y u t p s k : Fin 19)
    (a b c A B C D E : Fin 2) : Prop where
  original : Terminal56SixSixteenSixteenSource.OriginalProfile width rows base
  boundary : Terminal56SixSixteenSixteenWidthEight.WidthProfile width rows base p s k C D E
  source : Terminal56SixSixteenSixthSource.ActualProfile width rows base j x a b c
  yval : y.val=(rows.getD (base+53) []).getD 6 0
  uval : u.val=(rows.getD (base+54) []).getD 5 0
  tval : t.val=(rows.getD (base+54) []).getD 6 0
  Acut : A.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7
  Bcut : B.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
  link53 : a.val=(y.val+A.val)/10
  link54 : b.val=(t.val+B.val)/10
  q53 : (rows.getD (base+53) []).take 7=
    Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y.val]
  q54 : (rows.getD (base+54) []).take 7=
    Terminal56SixSixteenSixthSource.source54 j ++ [u.val,t.val]
  image53 : (rows.getD (base+54) []).take 7=next54 j x.val y.val A.val
  image54 : (rows.getD (base+55) []).take 7=next55 j u.val t.val B.val
  q58 : (rows.getD (base+58) []).take 6=
    (step 57 [8,9,7,8,14,k.val] E.val).take 6
  sixth54 : u.val=x.val%10+(x.val+a.val)%10
  seventh54 : t.val=(y.val+x.val/10)%10+(y.val+A.val)%10
  seventh55 : p.val=(t.val+(u.val+low54five j)/10)%10+(u.val+b.val)%10
  future : 9≤k.val ∧ k.val≤14 ∧ (k.val=9 → E.val=1) ∧ (k.val=14 → E.val=0)
  source_band : (2≤s.val ∧ s.val≤7) ∨ (11≤s.val ∧ s.val≤16)
  ports55 : Seventh55Ports p.val C.val

private theorem attach_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (original : Terminal56SixSixteenSixteenSource.OriginalProfile width rows base)
    (j : Fin 3) (x p s k : Fin 19) (a b c C D E : Fin 2)
    (source : Terminal56SixSixteenSixthSource.ActualProfile width rows base j x a b c)
    (boundary : Terminal56SixSixteenSixteenWidthEight.WidthProfile width rows base p s k C D E) :
    ∃ (y u t : Fin 19) (A B : Fin 2),
      ColumnProfile width rows base j x y u t p s k a b c A B C D E := by
  have hw8 := boundary.width_eight
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (phase_lt base 54 hb (by decide)))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide)))
  let y : Fin 19 := ⟨(rows.getD (base+53) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports53.2.2.1)⟩
  let u : Fin 19 := ⟨(rows.getD (base+54) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports54.2.2.1)⟩
  let t : Fin 19 := ⟨(rows.getD (base+54) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports54.2.2.1)⟩
  have index53 : 6<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8
  have index54 : 6<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8
  have index54five : 5<(rows.getD (base+54) []).length :=
    Nat.lt_trans (by decide : 5<6) index54
  have q53 : (rows.getD (base+53) []).take 7=
      Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y.val] := by
    simpa only [source.q53,List.append_assoc] using
      take_succ_getD (rows.getD (base+53) []) 6 index53
  have q54six : (rows.getD (base+54) []).take 6=
      Terminal56SixSixteenSixthSource.source54 j ++ [u.val] := by
    simpa only [source.five54] using
      take_succ_getD (rows.getD (base+54) []) 5 index54five
  have q54 : (rows.getD (base+54) []).take 7=
      Terminal56SixSixteenSixthSource.source54 j ++ [u.val,t.val] := by
    simpa only [q54six,List.append_assoc] using
      take_succ_getD (rows.getD (base+54) []) 6 index54
  obtain ⟨A,Acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 7 (by decide) hw7 7 (by decide)
  have image53 : (rows.getD (base+54) []).take 7=next54 j x.val y.val A.val := by
    simpa only [forwardPrefix,q53,next54] using out53
  obtain ⟨B,Bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) hw7 7 (by decide)
  have image54 : (rows.getD (base+55) []).take 7=next55 j u.val t.val B.val := by
    simpa only [forwardPrefix,q54,next55] using out54
  have link53 : a.val=(y.val+A.val)/10 := by
    calc
      _=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6 := source.acut
      _=(y.val+A.val)/10 := by
        simpa only [←Acut] using
          highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 6 index53
  have link54 : b.val=(t.val+B.val)/10 := by
    calc
      _=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6 := source.bcut
      _=(t.val+B.val)/10 := by
        simpa only [←Bcut] using
          highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 6 index54
  have valueU : u.val=x.val%10+(x.val+a.val)%10 :=
    (take_value _ _ 6 5 (by decide) source.q54).trans (sixth54_image j x a)
  have valueT : t.val=(y.val+x.val/10)%10+(y.val+A.val)%10 :=
    (take_value _ _ 7 6 (by decide) image53).trans (seventh54_image j x.val y.val A.val)
  have valueP : p.val=(t.val+(u.val+low54five j)/10)%10+(u.val+b.val)%10 := by
    have raw := boundary.incoming.pval.trans
      ((take_value _ _ 7 6 (by decide) image54).trans
        (seventh55_image j u.val t.val B.val))
    simpa only [←link54] using raw
  obtain ⟨E57,E57cut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have sameE : E57.val=E.val := E57cut.trans boundary.incoming.Ecut.symm
  have q58 : (rows.getD (base+58) []).take 6=
      (step 57 [8,9,7,8,14,k.val] E.val).take 6 := by
    simpa only [forwardPrefix,boundary.incoming.q57,sameE] using out57
  have index58 : 5<(rows.getD (base+58) []).length := by
    rw [ports58.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<8) hw8
  have upper58 : (rows.getD (base+58) []).getD 5 0≤9 :=
    quotient_zero_upper _ _
      ((highCarryAt_eq (rows.getD (base+58) []) (scalarCarry (base+58)) 5 index58).symm.trans
        boundary.cut58_zero)
  have value58 := (take_value _ _ 6 5 (by decide) q58).trans (sixth58_image k.val E.val)
  have nextUpper : (k.val+1)%10+(k.val+E.val)%10≤9 := by
    rw [←value58]
    exact upper58
  have future := future_ports k.val E.val boundary.incoming.upper57
    (Nat.le_of_lt_succ E.isLt) boundary.incoming.gate57 nextUpper
  have band := incoming_band s.val D.val k.val
    (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ D.isLt)
    boundary.incoming.formula57 ⟨future.1,future.2.1⟩
  have ports := seventh55_ports p.val C.val s.val
    (Nat.le_of_lt_succ C.isLt) boundary.incoming.incoming_image band
  exact ⟨y,u,t,A,B,{
    original := original
    boundary := boundary
    source := source
    yval := rfl
    uval := rfl
    tval := rfl
    Acut := Acut
    Bcut := Bcut
    link53 := link53
    link54 := link54
    q53 := q53
    q54 := q54
    image53 := image53
    image54 := image54
    q58 := q58
    sixth54 := valueU
    seventh54 := valueT
    seventh55 := valueP
    future := future
    source_band := band
    ports55 := ports }⟩

private theorem middle_seventh_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (middle : Terminal53FiveSixSevenIncoming.ActualProfile rows base)
    (sixth53 : (rows.getD (base+53) []).getD 5 0=6) :
    1≤(rows.getD (base+53) []).getD 6 0 := by
  obtain ⟨s,t,u,v,w,z,f,prior⟩ := middle.prior
  have facts := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by
    simpa only [facts.2.1] using
      actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide))
  have ports52 := edge_ports width (base+52) _ _ edge52
  have index7 : 7<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  have index6 : 6<(rows.getD (base+52) []).length :=
    Nat.lt_trans (by decide : 6<7) index7
  have index5 : 5<(rows.getD (base+52) []).length :=
    Nat.lt_trans (by decide : 5<6) index6
  have clock52 : clock (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have cell := moving_cell width (base+52) _ _ edge52 clock52 advance52 5
    (Nat.lt_of_lt_of_le (by decide : 5+1<8) hw8)
  have image := cell.symm.trans sixth53
  rw [lowDigitAt_eq _ _ 6 index6,highDigitAt_eq _ _ 5 index5,
    lowCarryAt_succ _ _ 5 index5,highCarryAt_eq _ _ 6 index6,
    ←prior.wval,←prior.zval,←prior.fcut] at image
  have choicesW : w.val=4 ∨ w.val=13 := by
    simpa only [prior.wval] using middle.sixth52
  have choicesZ := middle_preimage w.val z.val f.val
    (lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 5)
    choicesW (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ f.isLt)
    (ports52.2.2.2.1 5) image
  have high : 1≤highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6 := by
    rw [highDigitAt_eq _ _ 6 index6,←prior.zval,←prior.fcut]
    exact middle_high_digit z.val f.val choicesZ (Nat.le_of_lt_succ f.isLt)
  have nextCell := moving_cell width (base+52) _ _ edge52 clock52 advance52 6
    (Nat.lt_of_lt_of_le (by decide : 6+1<8) hw8)
  exact add_lower _ _ _ high nextCell

private theorem source_cut_one (x h : Nat)
    (port : (x=11 ∧ h=1) ∨ (x=16 ∧ h=0)) (hx : x=11) : h=1 := by omega

private theorem source_cut_zero (x h : Nat)
    (port : (x=11 ∧ h=1) ∨ (x=16 ∧ h=0)) (hx : x=16) : h=0 := by omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x y u t p s k : Fin 19)
    (a b c A B C D E : Fin 2) : Prop where
  columns : ColumnProfile width rows base j x y u t p s k a b c A B C D E
  selected :
    ((j.val=0 ∨ j.val=2) ∧
      ((x.val=11 ∧ OuterEleven y.val A.val b.val t.val p.val C.val) ∨
       (x.val=16 ∧ OuterSixteen y.val A.val b.val t.val p.val C.val))) ∨
    (j.val=1 ∧ x.val=6 ∧ Middle y.val A.val b.val t.val p.val C.val ∧
      Terminal53FiveSixSevenIncoming.ActualProfile rows base)

theorem caps_phase56_six_sixteen_sixteen_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    ∃ (j : Fin 3) (x y u t p s k : Fin 19) (a b c A B C D E : Fin 2),
      ActualProfile width rows base j x y u t p s k a b c A B C D E := by
  have original := Terminal56SixSixteenSixteenSource.caps_phase56_six_sixteen_sixteen_source_profile
    width rows hc base hb h56 h16 hSixteen
  obtain ⟨p,s,k,C,D,E,boundary⟩ := original.boundary
  obtain ⟨j,x,a,b,c,source,choice⟩ := original.source
  obtain ⟨y,u,t,A,B,columns⟩ := attach_columns width rows hc base hb
    original j x p s k a b c C D E source boundary
  refine ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,{ columns := columns, selected := ?_ }⟩
  rcases choice with ⟨hj,pair⟩ | ⟨hj,s2,t2,u2,v2,w2,z2,r2,y2,f2,D2,A2,earlier⟩
  · have ej : j=(1 : Fin 3) := Fin.ext hj
    have entry : (rows.getD (base+53) []).take 5=[12,10,5,6,7] := by
      simpa [Terminal56SixSixteenSixthSource.source53,ej] using source.five53
    have middle := Terminal53FiveSixSevenIncoming.caps_phase53_five_six_seven_incoming_profile
      width rows hc base hb
      (Nat.le_trans (by decide : 7≤8) boundary.width_eight) entry
    have lowerX : 3≤x.val := by simpa only [source.xval] using middle.lower53
    obtain ⟨hx,ha⟩ := middle_source x.val a.val lowerX pair
    have u12 : u.val=12 := by simpa only [hx,ha] using columns.sixth54
    have tImage := columns.seventh54
    rw [hx] at tImage
    change t.val=y.val%10+(y.val+A.val)%10 at tImage
    have pImage := columns.seventh55
    rw [low54six j u.val (Or.inr u12),u12] at pImage
    change p.val=(t.val+1)%10+(12+b.val)%10 at pImage
    have lowerY := middle_seventh_lower width rows hc base hb
      boundary.width_eight middle (source.xval.symm.trans hx)
    have lower : 1≤y.val := by simpa only [columns.yval] using lowerY
    have picked := middle_selection y.val A.val b.val B.val t.val p.val C.val
      (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ b.isLt)
      (Nat.le_of_lt_succ B.isLt) lower (columns.link53.symm.trans ha)
      tImage columns.link54 pImage columns.ports55
    exact Or.inr ⟨hj,hx,picked,middle⟩
  · have sameY : y2.val=y.val := earlier.yval.trans columns.yval.symm
    have sameA : A2.val=A.val := earlier.Acut.trans columns.Acut.symm
    rcases earlier.selected with ⟨hx,_,lower,upper,corner⟩ | ⟨hx,_,lower,upper,corner⟩
    · have high := source_cut_one x.val
        (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6)
        earlier.source_cut hx
      have ha : a.val=1 := source.acut.trans high
      have u3 : u.val=3 := by simpa only [hx,ha] using columns.sixth54
      have tImage := columns.seventh54
      rw [hx] at tImage
      change t.val=(y.val+1)%10+(y.val+A.val)%10 at tImage
      have pImage := columns.seventh55
      rw [low54six j u.val (Or.inl u3),u3] at pImage
      change p.val=t.val%10+(3+b.val)%10 at pImage
      have range : 9≤y.val ∧ y.val≤11 := by simpa only [sameY] using And.intro lower upper
      have zero : y.val=11 → A.val=0 := by simpa only [sameY,sameA] using corner
      have picked := outer_eleven y.val A.val b.val B.val t.val p.val C.val
        (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ b.isLt)
        (Nat.le_of_lt_succ B.isLt) range zero (columns.link53.symm.trans ha)
        tImage columns.link54 pImage columns.ports55
      exact Or.inl ⟨hj,Or.inl ⟨hx,picked⟩⟩
    · have low := source_cut_zero x.val
        (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6)
        earlier.source_cut hx
      have ha : a.val=0 := source.acut.trans low
      have u12 : u.val=12 := by simpa only [hx,ha] using columns.sixth54
      have tImage := columns.seventh54
      rw [hx] at tImage
      change t.val=(y.val+1)%10+(y.val+A.val)%10 at tImage
      have pImage := columns.seventh55
      rw [low54six j u.val (Or.inr u12),u12] at pImage
      change p.val=(t.val+1)%10+(12+b.val)%10 at pImage
      have range : 6≤y.val ∧ y.val≤9 := by simpa only [sameY] using And.intro lower upper
      have picked := outer_sixteen y.val A.val b.val B.val t.val p.val C.val
        (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ b.isLt)
        (Nat.le_of_lt_succ B.isLt) range (columns.link53.symm.trans ha)
        tImage columns.link54 pImage columns.ports55
      exact Or.inl ⟨hj,Or.inr ⟨hx,picked⟩⟩

theorem caps_phase56_six_sixteen_sixteen_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    ((((rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
       (rows.getD (base+53) []).take 5=[12,14,10,11,6])) ∧
      (((rows.getD (base+53) []).getD 5 0=11 ∧
        (rows.getD (base+53) []).getD 6 0∈[9,10,11] ∧
        highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=0) ∨
       ((rows.getD (base+53) []).getD 5 0=16 ∧
        ((rows.getD (base+53) []).getD 6 0=6 ∨
         (rows.getD (base+53) []).getD 6 0=9)))) ∨
    ((rows.getD (base+53) []).take 5=[12,10,5,6,7] ∧
      (rows.getD (base+53) []).getD 5 0=6 ∧
      (rows.getD (base+53) []).getD 6 0∈[1,2,4,5,6,7]) := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,profile⟩ :=
    caps_phase56_six_sixteen_sixteen_seventh_profile width rows hc base hb h56 h16 hSixteen
  rcases profile.selected with ⟨hj,selected⟩ | ⟨_,hx,selected,middle⟩
  · have entry : (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
        (rows.getD (base+53) []).take 5=[12,14,10,11,6] := by
      rcases hj with hj | hj
      · have ej : j=(0 : Fin 3) := Fin.ext hj
        exact Or.inl (by
          simpa [Terminal56SixSixteenSixthSource.source53,ej] using profile.columns.source.five53)
      · have ej : j=(2 : Fin 3) := Fin.ext hj
        exact Or.inr (by
          simpa [Terminal56SixSixteenSixthSource.source53,ej] using profile.columns.source.five53)
    refine Or.inl ⟨entry,?_⟩
    rcases selected with ⟨hx,picked⟩ | ⟨hx,picked⟩
    · have values := outer_eleven_values y.val A.val b.val t.val p.val C.val picked
      exact Or.inl ⟨profile.columns.source.xval.symm.trans hx,
        by simpa only [profile.columns.yval] using values.1,
        profile.columns.source.bcut.symm.trans values.2⟩
    · have values := outer_sixteen_values y.val A.val b.val t.val p.val C.val picked
      exact Or.inr ⟨profile.columns.source.xval.symm.trans hx,
        by simpa only [profile.columns.yval] using values⟩
  · exact Or.inr ⟨middle.entry,profile.columns.source.xval.symm.trans hx,
      by simpa only [profile.columns.yval] using
        middle_values y.val A.val b.val t.val p.val C.val selected⟩

theorem caps_phase56_six_sixteen_sixteen_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+55) []).getD 6 0∈[2,3,5,6,7,8] ∧
    9≤(rows.getD (base+57) []).getD 5 0 ∧
    (rows.getD (base+57) []).getD 5 0≤14 ∧
    ((rows.getD (base+57) []).getD 5 0=9 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1) ∧
    ((rows.getD (base+57) []).getD 5 0=14 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0) := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,profile⟩ :=
    caps_phase56_six_sixteen_sixteen_seventh_profile width rows hc base hb h56 h16 hSixteen
  have selected : OuterEleven y.val A.val b.val t.val p.val C.val ∨
      OuterSixteen y.val A.val b.val t.val p.val C.val ∨
      Middle y.val A.val b.val t.val p.val C.val := by
    rcases profile.selected with ⟨_,choice⟩ | ⟨_,_,picked,_⟩
    · rcases choice with ⟨_,picked⟩ | ⟨_,picked⟩
      · exact Or.inl picked
      · exact Or.inr (Or.inl picked)
    · exact Or.inr (Or.inr picked)
  have values := selected_values y.val A.val b.val t.val p.val C.val
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ b.isLt) selected
  refine ⟨?_,?_⟩
  · simpa only [profile.columns.boundary.incoming.pval] using values
  · simpa only [profile.columns.boundary.incoming.kval,
      profile.columns.boundary.incoming.Ecut] using profile.columns.future

#print axioms caps_phase56_six_sixteen_sixteen_seventh_profile
#print axioms caps_phase56_six_sixteen_sixteen_seventh_values
#print axioms caps_phase56_six_sixteen_sixteen_future_values
end W20ScalarT240.Terminal56SixSixteenSixteenSeventh
