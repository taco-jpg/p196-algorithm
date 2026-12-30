import P196.W20ScalarT240.Terminal56SixSixteenSeventeenEighthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSeventeenIncomingActual
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenFifthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixteenSeventeenEighth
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


private theorem width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,17,1]) :
    8≤width := by
  by_cases hw8 : 8≤width
  · exact hw8
  · have hw : width=7 := by omega
    subst width
    have tail := caps_scalar_tail 7 rows hc (base+56)
      (phase_lt base 56 hb (by decide))
    change (rows.getD (base+56) []).getD 6 0=scalar (base+56) at tail
    have value : (rows.getD (base+56) []).getD 6 0=1 :=
      take_value _ _ 7 6 (by decide) q56
    have bad : 1=scalar (base+56) := value.symm.trans tail
    rcases hb with rfl | rfl | rfl <;> simp [scalar] at bad

private theorem shifted58_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+58-1=base+57 ∧ (base+58+1)%240=base+59 ∧
    clock (base+58-1)=0 ∧ advance (base+58-1)≠1 ∧
    clock (base+58)=1 ∧ advance (base+58)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem no_zero_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,10,9])
    (h58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0)
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0) :
    False := by
  rcases shifted58_phases base hb with ⟨previous,next,clockA,advanceA,clockB,advanceB⟩
  have edgeA := actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide))
  have next57 : (base+57+1)%240=base+58 := (phase_facts base 57 hb (by decide)).2.1
  rw [next57] at edgeA
  have edgeB' := actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide))
  rw [next] at edgeB'
  let l : Fin 2 := ⟨leftLow (base+58) (cut (base+58)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low : lowCarryAt (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 6=1 := by
    change (norm ((rows.getD (base+58) []).take 6) l.val).2=1
    rw [q58]
    exact low58_one l
  have edgePorts := edge_ports width (base+58) _ _ edgeB'
  have index : 5<(rows.getD (base+58) []).length := by
    rw [edgePorts.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have value : (rows.getD (base+58) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q58
  have previousDigit : highDigitAt (rows.getD (base+58) [])
      (scalarCarry (base+58)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 index,value,h58]
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+58)
    (rows.getD (base+57) []) (rows.getD (base+58) []) (rows.getD (base+59) [])
    (by simpa only [previous] using edgeA) edgeB'
    clockA advanceA clockB advanceB 6 (by decide) hw6 low h58
    (by simpa only [next] using h59) previousDigit

structure PreProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) : Prop where
  prior : ∃ (j : Fin 3) (u v : Fin 19) (r : Fin 2)
    (z : Fin 14) (a b c d e f : Fin 2),
    Terminal56SixSixteenSeventeenIncoming.ActualProfile width rows base j u v r z a b c d e f
  high_history : ∃ (w x : Fin 19) (A B C D K : Fin 2),
    Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K
  width_eight : 8≤width
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,9,2+m.val]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,11+m.val]
  q65 : (rows.getD (base+65) []).take 4=[5,13,8,14]
  cut58six : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=m.val
  cut59six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1-m.val
  cut61five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1-m.val
  cut63five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=1-m.val
  cut64five : m.val=1 →
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0

theorem caps_phase56_six_sixteen_seventeen_preprofile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ∃ m : Fin 2, PreProfile width rows base m := by
  obtain ⟨j,u,v,r,z,a,b,c,d,e,f,p⟩ :=
    Terminal56SixSixteenSeventeenIncoming.caps_phase56_six_sixteen_seventeen_profile
      width rows hc base hb h56 h16 h17
  rcases p.selected with ⟨z10,a1,c0,q56,q57,q58,q59,q60,q61⟩
  have hw8 := width_eight width rows hc base hb p.trace.source.width_seven q56
  have positive : 1≤d.val+e.val := by
    by_cases hd : d.val=0
    · by_cases he : e.val=0
      · exact (no_zero_zero width rows hc base hb
          (Nat.le_trans (by decide : 6≤8) hw8) q58
          (p.trace.dcut.symm.trans hd) (p.trace.ecut.symm.trans he)).elim
      · omega
    · omega
  obtain ⟨U,Y,T,A0,B0,C0,D0,E0,F0,G0,H0,future⟩ := p.trace.source.future
  obtain ⟨w,x,A,B,C,D,K,high⟩ := future.high_history
  have w16 : w.val=16 := high.wval.trans (take_value _ _ 5 3 (by decide) q61)
  have xvalue : x.val=10+2*d.val+e.val :=
    high.xval.trans (take_value _ _ 5 4 (by decide) q61)
  have ew : w=(16 : Fin 19) := Fin.ext w16
  have ex : x=fifth61 d e := Fin.ext xvalue
  have cutfour : highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 4=1 := by
    rw [high.cut61four,xvalue]
    have hd:=d.isLt
    have he:=e.isLt
    have hA:=A.isLt
    omega
  have actualFourth : (rows.getD (base+61) []).getD 3 0=16 :=
    take_value _ _ 5 3 (by decide) q61
  have third65 : (rows.getD (base+65) []).getD 2 0=8 :=
    high61_third _ (by simpa only [actualFourth,cutfour] using high.selected)
  have thirdImage : (Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D).getD 2 0=8 := by
    have h := (take_value _ _ 4 2 (by decide) high.q65).symm.trans third65
    simpa only [ew,ex] using h
  have portImage : Terminal65ThirteenFourthPorts.Port 8
      ((Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D).getD 3 0) K.val := by
    have hp := high.later65.port
    rw [third65,take_value _ _ 4 3 (by decide) high.q65,←high.kcut] at hp
    simpa only [ew,ex] using hp
  have joint := ports d e A B C D K positive thirdImage portImage
  have actual65 : (rows.getD (base+65) []).take 4=[5,13,8,14] := by
    have image : (rows.getD (base+65) []).take 4=
        Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D := by
      simpa only [ew,ex] using high.q65
    exact image.trans joint.2.1
  rcases joint.1 with ⟨d0,e1,A1,C1⟩ | ⟨d1,e0,A0,C0,D0⟩
  · refine ⟨0,{
      prior := ⟨j,u,v,r,z,a,b,c,d,e,f,p⟩
      high_history := ⟨w,x,A,B,C,D,K,high⟩
      width_eight := hw8
      q60 := ?_
      q61 := ?_
      q65 := actual65
      cut58six := p.trace.dcut.symm.trans d0
      cut59six := p.trace.ecut.symm.trans e1
      cut61five := high.acut.symm.trans A1
      cut63five := high.ccut.symm.trans C1
      cut64five := ?_ }⟩
    · simpa only [d0,e1] using q60
    · simpa only [d0,e1] using q61
    · intro impossible
      have : (0 : Nat)=1 := impossible
      omega
  · refine ⟨1,{
      prior := ⟨j,u,v,r,z,a,b,c,d,e,f,p⟩
      high_history := ⟨w,x,A,B,C,D,K,high⟩
      width_eight := hw8
      q60 := ?_
      q61 := ?_
      q65 := actual65
      cut58six := p.trace.dcut.symm.trans d1
      cut59six := p.trace.ecut.symm.trans e0
      cut61five := high.acut.symm.trans A0
      cut63five := high.ccut.symm.trans C0
      cut64five := fun _ => high.dcut.symm.trans D0 }⟩
    · simpa only [d1,e0] using q60
    · simpa only [d1,e0] using q61

structure Trace (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m : Fin 2) (y : Fin 19) (a b c d : Fin 2) : Prop where
  prior : PreProfile width rows base m
  later65 : ∃ (w : Fin 19) (A B C D : Fin 2),
    Terminal65ThirteenEightFourteenFifth.ActualProfile rows base w A B C D
  incoming : ∃ (s : Fin 19) (k : Fin 2),
    s.val=(rows.getD (base+60) []).getD 6 0 ∧
    k.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7 ∧
    (rows.getD (base+60) []).take 7=source60 m s ∧
    (rows.getD (base+61) []).take 6=(step 60 (source60 m s) k.val).take 6
  yval : y.val=(rows.getD (base+61) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6
  q61 : (rows.getD (base+61) []).take 6=source61 m y
  q62 : (rows.getD (base+62) []).take 6=row62 m y a
  q63 : (rows.getD (base+63) []).take 6=row63 m y a b
  q64 : (rows.getD (base+64) []).take 6=row64 m y a b c
  q65 : (rows.getD (base+65) []).take 5=row65 m y a b c d
  selected : Result m.val y.val a.val c.val d.val
    (row62 m y a) (row63 m y a b) (row64 m y a b c) (row65 m y a b c d)

private theorem actual_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ∃ (m : Fin 2) (y : Fin 19) (a b c d : Fin 2),
      Trace width rows base m y a b c d := by
  obtain ⟨m,pre⟩ := caps_phase56_six_sixteen_seventeen_preprofile width rows hc base hb h56 h16 h17
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) pre.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) pre.width_eight
  obtain ⟨s,sval,raw60⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ pre.q60
  have q60 : (rows.getD (base+60) []).take 7=source60 m s := raw60
  obtain ⟨k,kcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  have image61 : (rows.getD (base+61) []).take 6=
      (step 60 (source60 m s) k.val).take 6 := by
    change (rows.getD (base+61) []).take 6=
      (step 60 ((rows.getD (base+60) []).take 7) k.val).take 6 at out60
    rw [q60] at out60
    exact out60
  have incomingValue := bounds60 m s k
  have value61 := take_value _ _ 6 5 (by decide) image61
  obtain ⟨y,yval,raw61⟩ := actual_extend width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ pre.q61
  have q61 : (rows.getD (base+61) []).take 6=source61 m y := raw61
  have incoming : if m.val=0 then y.val≤12 else 3≤y.val := by
    simpa only [yval,value61] using incomingValue
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  have q62 : (rows.getD (base+62) []).take 6=row62 m y a := by
    change (rows.getD (base+62) []).take 6=
      (step 61 ((rows.getD (base+61) []).take 6) a.val).take 6 at out61
    rw [q61] at out61
    exact out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  have q63 : (rows.getD (base+63) []).take 6=row63 m y a b := by
    change (rows.getD (base+63) []).take 6=
      (step 62 ((rows.getD (base+62) []).take 6) b.val).take 6 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  have q64 : (rows.getD (base+64) []).take 6=row64 m y a b c := by
    change (rows.getD (base+64) []).take 6=
      (step 63 ((rows.getD (base+63) []).take 6) c.val).take 6 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  have q65 : (rows.getD (base+65) []).take 5=row65 m y a b c d := by
    change (rows.getD (base+65) []).take 5=
      (step 64 ((rows.getD (base+64) []).take 6) d.val).take 5 at out64
    rw [q64] at out64
    exact out64
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ q61 a acut
  have first : (y.val+a.val)/10=1-m.val := rec61.symm.trans pre.cut61five
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63 c ccut
  have third : ((row63 m y a b).getD 5 0+c.val)/10=1-m.val :=
    rec63.symm.trans pre.cut63five
  have rec64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ q64 d dcut
  have fourth : m.val=1 → ((row64 m y a b c).getD 5 0+d.val)/10=0 :=
    fun hm => rec64.symm.trans (pre.cut64five hm)
  obtain ⟨w,A,B,C,D,later⟩ :=
    Terminal65ThirteenEightFourteenFifth.caps_phase65_thirteen_eight_fourteen_fifth_profile
      width rows hc base hb pre.q65
  have lower : 16≤(rows.getD (base+65) []).getD 4 0 := by
    have selected := later.selected
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rw [←later.wval]
    omega
  rw [take_value _ _ 5 4 (by decide) q65] at lower
  have selected := certificate m y a b c d incoming first third fourth lower
  exact ⟨m,y,a,b,c,d,{
    prior := pre
    later65 := ⟨w,A,B,C,D,later⟩
    incoming := ⟨s,k,sval,kcut,q60,image61⟩
    yval := yval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    selected := selected }⟩

private theorem moving64_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+64-1=base+63 ∧ (base+64+1)%240=base+65 ∧
    clock (base+64-1)=0 ∧ advance (base+64-1)≠1 ∧
    clock (base+64)=1 ∧ advance (base+64)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem cut65_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q63 : (rows.getD (base+63) []).take 6=[7,9,11,12,9,9])
    (q64 : (rows.getD (base+64) []).take 6=[15,9,3,5,9,9])
    (h63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0)
    (h64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0)
    (A : Fin 2) (acut : A.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 := by
  by_cases hA : A.val=1
  · exact acut.symm.trans hA
  · have Ab:=A.isLt
    have Azero : A.val=0 := by omega
    have h65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0 :=
      acut.symm.trans Azero
    rcases moving64_phases base hb with ⟨previous,next,clockA,advanceA,clockB,advanceB⟩
    have edgeA := actual_edge width rows hc (base+63) (phase_lt base 63 hb (by decide))
    have next63 : (base+63+1)%240=base+64 := (phase_facts base 63 hb (by decide)).2.1
    rw [next63] at edgeA
    have edgeB' := actual_edge width rows hc (base+64) (phase_lt base 64 hb (by decide))
    rw [next] at edgeB'
    let l63 : Fin 2 := ⟨leftLow (base+63) (cut (base+63)),Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
    let l64 : Fin 2 := ⟨leftLow (base+64) (cut (base+64)),Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
    have low63 : lowCarryAt (rows.getD (base+63) []) (leftLow (base+63) (cut (base+63))) 6=1 := by
      change (norm ((rows.getD (base+63) []).take 6) l63.val).2=1
      rw [q63]
      exact low63_one l63
    have low64 : lowCarryAt (rows.getD (base+64) []) (leftLow (base+64) (cut (base+64))) 6=0 := by
      change (norm ((rows.getD (base+64) []).take 6) l64.val).2=0
      rw [q64]
      exact low64_zero l64
    have edgePorts := edge_ports width (base+64) _ _ edgeB'
    have index : 5<(rows.getD (base+64) []).length := by
      rw [edgePorts.1]
      exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
    have value : (rows.getD (base+64) []).getD 5 0=9 :=
      take_value _ _ 6 5 (by decide) q64
    have previousDigit : highDigitAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=9 := by
      rw [highDigitAt_eq _ _ 5 index,value,h64]
    exact (MovingColumnDeadEnds.moving_no_low_dead_end width (base+64)
      (rows.getD (base+63) []) (rows.getD (base+64) []) (rows.getD (base+65) [])
      (by simpa only [previous] using edgeA) edgeB'
      clockA advanceA clockB advanceB 6 (by decide) hw6
      (by simpa only [previous] using low63) (by simpa only [previous] using h63)
      low64 h64 (by simpa only [next] using h65) previousDigit).elim

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  trace : ∃ (m : Fin 2) (y : Fin 19) (a b c d : Fin 2),
    Trace width rows base m y a b c d
  width_eight : 8≤width
  cut58six : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=1
  cut59six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,16,12,6]
  q62 : (rows.getD (base+62) []).take 6=[15,12,17,13,5,13]
  q63 : (rows.getD (base+63) []).take 6=[7,9,11,12,9,9]
  q64 : (rows.getD (base+64) []).take 6=[15,9,3,5,9,9]
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18]
  cut61six : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0
  cut63six : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0
  cut64six : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0
  cut65five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1

/-- The original17 caller retains all earlier histories and every fresh inlet.
The source62 cut6 remains independent and is not projected to a fixed bit. -/
theorem caps_phase56_six_sixteen_seventeen_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ActualProfile width rows base := by
  obtain ⟨m,y,a,b,c,d,p⟩ := actual_trace width rows hc base hb h56 h16 h17
  rcases p.selected with ⟨m1,y6,a0,c0,d0,q62,q63,q64,q65⟩
  have actual63 := p.q63.trans q63
  have actual64 := p.q64.trans q64
  have cut63 := p.ccut.symm.trans c0
  have cut64 := p.dcut.symm.trans d0
  obtain ⟨w,A,B,C,D,later⟩ := p.later65
  have last := cut65_one width rows hc base hb
    (Nat.le_trans (by decide : 6≤8) p.prior.width_eight)
    actual63 actual64 cut63 cut64 A later.acut
  refine {
    trace := ⟨m,y,a,b,c,d,p⟩
    width_eight := p.prior.width_eight
    cut58six := p.prior.cut58six.trans m1
    cut59six := ?_
    q61 := ?_
    q62 := p.q62.trans q62
    q63 := actual63
    q64 := actual64
    q65 := p.q65.trans q65
    cut61six := p.acut.symm.trans a0
    cut63six := cut63
    cut64six := cut64
    cut65five := last }
  · simpa only [m1] using p.prior.cut59six
  · simpa only [source61,m1,y6] using p.q61

theorem caps_phase56_six_sixteen_seventeen_eighth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    8≤width ∧
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=1 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0 ∧
    (rows.getD (base+61) []).take 6=[7,6,8,16,12,6] ∧
    (rows.getD (base+65) []).take 5=[5,13,8,14,18] ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 := by
  have p := caps_phase56_six_sixteen_seventeen_eighth_profile width rows hc base hb h56 h16 h17
  exact ⟨p.width_eight,p.cut58six,p.cut59six,p.q61,p.q65,p.cut65five⟩

#print axioms caps_phase56_six_sixteen_seventeen_preprofile
#print axioms caps_phase56_six_sixteen_seventeen_eighth_profile
#print axioms caps_phase56_six_sixteen_seventeen_eighth_ports
end W20ScalarT240.Terminal56SixSixteenSeventeenEighth
