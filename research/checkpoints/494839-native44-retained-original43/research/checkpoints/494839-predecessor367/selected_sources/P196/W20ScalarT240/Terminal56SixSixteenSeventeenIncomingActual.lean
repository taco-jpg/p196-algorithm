import P196.W20ScalarT240.Terminal56SixSixteenSeventeenIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceActual
import P196.W20ScalarT240.Terminal57EightHighCarryProjectionActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal56SixSixteenSeventeenIncoming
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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ v : Fin 19, v.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [v.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let v0 := (rows.getD t []).getD n 0
  have raw : (rows.getD t []).take (n+1)=p ++ [v0] := by
    calc
      _ = (rows.getD t []).take n ++ [v0] := take_succ_getD _ n (by
        rw [ports.1]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw)
      _ = p ++ [v0] := congrArg (fun q : List Nat => q ++ [v0]) hp
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [raw]; simp))
  exact ⟨⟨v0,Nat.lt_succ_of_le vb⟩,rfl,raw⟩

structure SourceState (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (u v : Fin 19) (r : Fin 2) : Prop where
  prior : ∃ (x : Fin 19) (a b c : Fin 2),
    Terminal56SixSixteenSixthSource.ActualProfile width rows base j x a b c
  future : ∃ (U Y : Fin 19) (T A B C D E F G H : Fin 2),
    Terminal57EightHighCarryProjection.ActualProfile width rows base U Y T A B C D E F G H
  width_seven : 7≤width
  sixth56 : (rows.getD (base+56) []).getD 5 0=17
  uval : u.val=(rows.getD (base+54) []).getD 5 0
  vval : v.val=(rows.getD (base+54) []).getD 6 0
  rcut : r.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
  q54six : (rows.getD (base+54) []).take 6=
    Terminal56SixSixteenSixthSource.source54 j ++ [u.val]
  q54 : (rows.getD (base+54) []).take 7=
    Terminal56SixSixteenSixthSource.source54 j ++ [u.val,v.val]
  image54 : (rows.getD (base+55) []).take 7=
    (step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val,v.val]) r.val).take 7
  uvalues : u.val=3 ∨ u.val=12
  q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,8,8]
  cut55six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1
  seventh55_upper : (rows.getD (base+55) []).getD 6 0≤13

/-- Original17 incoming source, with both complete earlier profiles retained. -/
theorem caps_phase56_six_sixteen_seventeen_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ∃ (j : Fin 3) (u v : Fin 19) (r : Fin 2),
      SourceState width rows base j u v r := by
  obtain ⟨j,x,a,b,c,p⟩ :=
    Terminal56SixSixteenSixthSource.caps_phase56_six_sixteen_source_sixth_profile
      width rows hc base hb h56 h16
  obtain ⟨U,Y,T,A,B,C,D,E,F,G,H,future⟩ :=
    Terminal57EightHighCarryProjection.caps_phase56_six_sixteen_high_carry_profile
      width rows hc base hb h56 h16
  have hw7 := future.prior.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨v55,v55val,raw55⟩ := actual_extend width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 5 hw6 _ p.five55
  have q55raw : (rows.getD (base+55) []).take 6=[7,6,3,5,8,v55.val] := raw55
  obtain ⟨c55,c55cut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have image55 : (rows.getD (base+56) []).take 6=
      (step 55 [7,6,3,5,8,v55.val] c55.val).take 6 := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) c55.val).take 6 at out55
    rw [q55raw] at out55
    exact out55
  have cut55 := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 5 hw6 _ q55raw c55 c55cut
  have gate55 : (v55.val+c55.val)/10=0 := cut55.symm.trans p.cut55_zero
  have value56 : ((step 55 [7,6,3,5,8,v55.val] c55.val).take 6).getD 5 0=17 :=
    (take_value _ _ 6 5 (by decide) image55).symm.trans h17
  have inverse55 := source55_sixth_inverse v55 c55 gate55 value56
  have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,8,8] := by
    simpa only [inverse55.1] using q55raw
  have cut55six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1 :=
    c55cut.symm.trans inverse55.2
  obtain ⟨u,uval,q54six⟩ := actual_extend width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 5 hw6 _ p.five54
  obtain ⟨b54,b54cut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw6 6 (by decide)
  have image54six : (rows.getD (base+55) []).take 6=
      (step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val]) b54.val).take 6 := by
    change (rows.getD (base+55) []).take 6=
      (step 54 ((rows.getD (base+54) []).take 6) b54.val).take 6 at out54
    rw [q54six] at out54
    exact out54
  have value55 : ((step 54
      (Terminal56SixSixteenSixthSource.source54 j ++ [u.val]) b54.val).take 6).getD 5 0=8 :=
    (take_value _ _ 6 5 (by decide) image54six).symm.trans
      (take_value _ _ 6 5 (by decide) q55six)
  have uvalues := source54_sixth_inverse j u b54 value55
  obtain ⟨v,vval,raw54⟩ := actual_extend width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 6 hw7 _ q54six
  have q54 : (rows.getD (base+54) []).take 7=
      Terminal56SixSixteenSixthSource.source54 j ++ [u.val,v.val] := by
    simpa only [List.append_assoc] using raw54
  obtain ⟨r,rcut,out54wide⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) hw7 7 (by decide)
  have image54 : (rows.getD (base+55) []).take 7=
      (step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val,v.val]) r.val).take 7 := by
    change (rows.getD (base+55) []).take 7=
      (step 54 ((rows.getD (base+54) []).take 7) r.val).take 7 at out54wide
    rw [q54] at out54wide
    exact out54wide
  have seventh55_upper : (rows.getD (base+55) []).getD 6 0≤13 := by
    rw [take_value _ _ 7 6 (by decide) image54]
    exact source55_seventh_upper j u v r uvalues
  exact ⟨j,u,v,r,{
    prior := ⟨x,a,b,c,p⟩
    future := ⟨U,Y,T,A,B,C,D,E,F,G,H,future⟩
    width_seven := hw7
    sixth56 := h17
    uval := uval
    vval := vval
    rcut := rcut
    q54six := q54six
    q54 := q54
    image54 := image54
    uvalues := uvalues
    q55six := q55six
    cut55six := cut55six
    seventh55_upper := seventh55_upper }⟩

structure Trace (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (u v : Fin 19) (r : Fin 2)
    (z : Fin 14) (a b c d e f : Fin 2) : Prop where
  source : SourceState width rows base j u v r
  zval : z.val=(rows.getD (base+55) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  ccut : c.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  dcut : d.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  ecut : e.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  fcut : f.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,z.val]
  q56 : (rows.getD (base+56) []).take 7=row56 z a
  q57 : (rows.getD (base+57) []).take 6=row57 z a b
  q58 : (rows.getD (base+58) []).take 6=row58 z a b c
  q59 : (rows.getD (base+59) []).take 6=row59 z a b c d
  q60 : (rows.getD (base+60) []).take 6=row60 z a b c d e
  q61 : (rows.getD (base+61) []).take 5=row61 z a b c d e f
  selected : Nine z.val a.val c.val d.val e.val
      (row56 z a) (row57 z a b) (row58 z a b c) (row59 z a b c d)
      (row60 z a b c d e) (row61 z a b c d e f) ∨
    Eight c.val e.val f.val (row57 z a b) (row58 z a b c)
      (row59 z a b c d) (row60 z a b c d e) (row61 z a b c d e f)

private theorem actual_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ∃ (j : Fin 3) (u v : Fin 19) (r : Fin 2)
      (z : Fin 14) (a b c d e f : Fin 2), Trace width rows base j u v r z a b c d e f := by
  obtain ⟨j,u,v,r,source⟩ :=
    caps_phase56_six_sixteen_seventeen_source width rows hc base hb h56 h16 h17
  have hw7 := source.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨z0,zval,raw55⟩ := actual_extend width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 6 hw7 _ source.q55six
  have zb : z0.val≤13 := by
    rw [zval]
    exact source.seventh55_upper
  let z : Fin 14 := ⟨z0.val,Nat.lt_succ_of_le zb⟩
  have q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,z.val] := raw55
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  have q56 : (rows.getD (base+56) []).take 7=row56 z a := by
    change (rows.getD (base+56) []).take 7=
      (step 55 ((rows.getD (base+55) []).take 7) a.val).take 7 at out55
    rw [q55] at out55
    exact out55
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57 : (rows.getD (base+57) []).take 6=row57 z a b := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) b.val).take 6 at out56
    rw [q56] at out56
    exact out56
  obtain ⟨c,ccut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58 : (rows.getD (base+58) []).take 6=row58 z a b c := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) c.val).take 6 at out57
    rw [q57] at out57
    exact out57
  obtain ⟨d,dcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 z a b c d := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) d.val).take 6 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨e,ecut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60 : (rows.getD (base+60) []).take 6=row60 z a b c d e := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) e.val).take 6 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=row61 z a b c d e f := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) f.val).take 5 at out60
    rw [q60] at out60
    exact out60
  obtain ⟨U,Y,T,A,B,C,D,E,F,G,H,future⟩ := source.future
  have cuts := future.seventeen h17
  have rec55 := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 6 hw7 _ q55 a acut
  have gate55 : (z.val+a.val)/10=1 := rec55.symm.trans source.cut55six
  have rec57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ q57 c ccut
  have gate57 : ((row57 z a b).getD 5 0+c.val)/10=0 := rec57.symm.trans cuts.1
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 e ecut
  have gate59 : ((row59 z a b c d).getD 5 0+e.val)/10=0 := rec59.symm.trans cuts.2.1
  have rec60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 5 hw6 _ q60 f fcut
  have gate60 : ((row60 z a b c d e).getD 5 0+f.val)/10=0 := rec60.symm.trans cuts.2.2.1
  have selected := certificate z a b c d e f gate55 gate57 gate59 gate60
  exact ⟨j,u,v,r,z,a,b,c,d,e,f,{
    source := source
    zval := zval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    selected := selected }⟩

private theorem moving60_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+60-1=base+59 ∧ (base+60+1)%240=base+61 ∧
    clock (base+60-1)=0 ∧ advance (base+60-1)≠1 ∧
    clock (base+60)=1 ∧ advance (base+60)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- The same59/60 low-dead port forces the actual61 inlet used by the
already retained high61 trace. No later inlet is selected independently. -/
private theorem eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (later : ∃ (w x : Fin 19) (A B C D K : Fin 2),
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K)
    (q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,9,9])
    (q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,9,9])
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,18])
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0)
    (h60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0) :
    False := by
  obtain ⟨w,x,A,B,C,D,K,p⟩ := later
  rcases moving60_phases base hb with ⟨previous,next,clockA,advanceA,clockB,advanceB⟩
  have edgeA := actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide))
  have next59 : (base+59+1)%240=base+60 := (phase_facts base 59 hb (by decide)).2.1
  rw [next59] at edgeA
  have edgeB' := actual_edge width rows hc (base+60) (phase_lt base 60 hb (by decide))
  rw [next] at edgeB'
  let l59 : Fin 2 := ⟨leftLow (base+59) (cut (base+59)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  let l60 : Fin 2 := ⟨leftLow (base+60) (cut (base+60)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low59 : lowCarryAt (rows.getD (base+59) [])
      (leftLow (base+59) (cut (base+59))) 6=1 := by
    change (norm ((rows.getD (base+59) []).take 6) l59.val).2=1
    rw [q59]
    exact low59_one l59
  have low60 : lowCarryAt (rows.getD (base+60) [])
      (leftLow (base+60) (cut (base+60))) 6=0 := by
    change (norm ((rows.getD (base+60) []).take 6) l60.val).2=0
    rw [q60]
    exact low60_zero l60
  have ports60 := edge_ports width (base+60) _ _ edgeB'
  have index60 : 5<(rows.getD (base+60) []).length := by
    rw [ports60.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have value60 : (rows.getD (base+60) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q60
  have prev : highDigitAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 index60,value60,h60]
  have Aone : A.val=1 := by
    by_cases ha : A.val=1
    · exact ha
    · have Ab := A.isLt
      have Azero : A.val=0 := by omega
      have cut61zero : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 :=
        p.acut.symm.trans Azero
      exact (MovingColumnDeadEnds.moving_no_low_dead_end width (base+60)
        (rows.getD (base+59) []) (rows.getD (base+60) []) (rows.getD (base+61) [])
        (by simpa only [previous] using edgeA) edgeB'
        clockA advanceA clockB advanceB 6 (by decide) hw6
        (by simpa only [previous] using low59)
        (by simpa only [previous] using h59) low60 h60
        (by simpa only [next] using cut61zero) prev).elim
  have w16 : w.val=16 := p.wval.trans (take_value _ _ 5 3 (by decide) q61)
  have x18 : x.val=18 := p.xval.trans (take_value _ _ 5 4 (by decide) q61)
  have ew : w=(16 : Fin 19) := Fin.ext w16
  have ex : x=(18 : Fin 19) := Fin.ext x18
  have ea : A=(1 : Fin 2) := Fin.ext Aone
  have image65 : (Terminal61EightHighFifth.row65 w x A B C D).getD 2 0=9 := by
    simpa only [ew,ex,ea] using high61_eighteen_one B C D
  have value65 : (rows.getD (base+65) []).getD 2 0=9 :=
    (take_value _ _ 4 2 (by decide) p.q65).trans image65
  have values := Terminal61EightHighFifth.selected_values _ _ _ p.selected
  have bad : 9∈([6,7,8] : List Nat) := by
    simpa only [value65] using values.2
  simpa using bad

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (u v : Fin 19) (r : Fin 2)
    (z : Fin 14) (a b c d e f : Fin 2) : Prop where
  trace : Trace width rows base j u v r z a b c d e f
  selected : Nine z.val a.val c.val d.val e.val
    ((rows.getD (base+56) []).take 7) ((rows.getD (base+57) []).take 6)
    ((rows.getD (base+58) []).take 6) ((rows.getD (base+59) []).take 6)
    ((rows.getD (base+60) []).take 6) ((rows.getD (base+61) []).take 5)
  cut56six : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0

theorem caps_phase56_six_sixteen_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ∃ (j : Fin 3) (u v : Fin 19) (r : Fin 2)
      (z : Fin 14) (a b c d e f : Fin 2),
      ActualProfile width rows base j u v r z a b c d e f := by
  obtain ⟨j,u,v,r,z,a,b,c,d,e,f,p⟩ := actual_transport width rows hc base hb h56 h16 h17
  rcases p.selected with nine | eight
  · have selected : Nine z.val a.val c.val d.val e.val
        ((rows.getD (base+56) []).take 7) ((rows.getD (base+57) []).take 6)
        ((rows.getD (base+58) []).take 6) ((rows.getD (base+59) []).take 6)
        ((rows.getD (base+60) []).take 6) ((rows.getD (base+61) []).take 5) := by
      simpa only [p.q56,p.q57,p.q58,p.q59,p.q60,p.q61] using nine
    have q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,17,1] :=
      selected.2.2.2.1
    have rec56 := actual_cut width rows hc (base+56)
      (phase_lt base 56 hb (by decide)) 6 p.source.width_seven _ q56 b p.bcut
    have cut56six : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0 := by
      rw [rec56]
      change (1+b.val)/10=0
      have hb := b.isLt
      omega
    exact ⟨j,u,v,r,z,a,b,c,d,e,f,{trace:=p,selected:=selected,cut56six:=cut56six}⟩
  · rcases eight with ⟨c0,e0,f0,q57,q58,q59,q60,q61⟩
    obtain ⟨U,Y,T,A,B,C,D,E,F,G,H,future⟩ := p.source.future
    exact (eight_excluded width rows hc base hb
      (Nat.le_trans (by decide : 6≤7) p.source.width_seven)
      future.high_history (p.q59.trans q59) (p.q60.trans q60) (p.q61.trans q61)
      (p.ecut.symm.trans e0) (p.fcut.symm.trans f0)).elim

/-- All omitted inlets remain in the profile; only the same actual equalities
proved by the new incoming column and moving60 obstruction are projected. -/
theorem caps_phase56_six_sixteen_seventeen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,10] ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1 ∧
    (rows.getD (base+56) []).take 7=[14,12,6,10,16,17,1] ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0 ∧
    (rows.getD (base+57) []).take 6=[8,9,7,8,15,9] ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0 ∧
    (rows.getD (base+58) []).take 6=[16,18,14,17,10,9] := by
  obtain ⟨j,u,v,r,z,a,b,c,d,e,f,p⟩ :=
    caps_phase56_six_sixteen_seventeen_profile width rows hc base hb h56 h16 h17
  rcases p.selected with ⟨z10,a1,c0,q56,q57,q58,q59,q60,q61⟩
  have q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,10] := by
    simpa only [z10] using p.trace.q55
  exact ⟨q55,p.trace.acut.symm.trans a1,q56,p.cut56six,q57,p.trace.ccut.symm.trans c0,q58⟩

#print axioms caps_phase56_six_sixteen_seventeen_source
#print axioms caps_phase56_six_sixteen_seventeen_profile
#print axioms caps_phase56_six_sixteen_seventeen_ports
end W20ScalarT240.Terminal56SixSixteenSeventeenIncoming
