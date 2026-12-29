import P196.W20ScalarT240.Terminal56SixSixteenSixteenIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceActual
import P196.W20ScalarT240.Terminal56SixSixteenNextCut

namespace W20ScalarT240.Terminal56SixSixteenSixteenIncoming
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

private theorem phase55_preimage
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (five55 : (rows.getD (base+55) []).take 5=[7,6,3,5,8])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0)
    (sixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+55) []).getD 5 0=8 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 := by
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  let v : Fin 19 := ⟨(rows.getD (base+55) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports55.2.2.1)⟩
  have q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,8,v.val] := by
    simpa only [five55] using
      (take_succ_getD (rows.getD (base+55) []) 5
        (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6))
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+56) []).take 6=
    (step 55 ((rows.getD (base+55) []).take 6) c.val).take 6 at out55
  rw [q55] at out55
  have cell56 := take_value _ _ 6 5 (by decide) out55
  have image : v.val%10+(v.val+c.val)%10=16 :=
    (source56_sixth_image v.val c.val).symm.trans (cell56.symm.trans sixteen)
  have link55 := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 5 hw6 _ q55 c ccut
  have gate : (v.val+c.val)/10=0 := link55.symm.trans cut55
  have chosen := sixteen_preimage v.val c.val
    (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ c.isLt) gate image
  exact ⟨chosen.1,ccut.symm.trans chosen.2⟩

private theorem quotient_one_lower (v e : Nat) (he : e≤1)
    (gate : (v+e)/10=1) : 9≤v := by omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p s k : Fin 19) (C D E : Fin 2) : Prop where
  prior : ∃ i : Fin 3, ∃ x : Fin 19, ∃ a b c : Fin 2,
    Terminal56SixSixteenSixthSource.ActualProfile width rows base i x a b c
  width_seven : 7≤width
  pval : p.val=(rows.getD (base+55) []).getD 6 0
  sval : s.val=(rows.getD (base+56) []).getD 6 0
  kval : k.val=(rows.getD (base+57) []).getD 5 0
  Ccut : C.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7
  Dcut : D.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  Ecut : E.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,p.val]
  q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,s.val]
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,k.val]
  image55 : (rows.getD (base+56) []).take 7=
    (step 55 [7,6,3,5,8,8,p.val] C.val).take 7
  image56 : (rows.getD (base+57) []).take 6=
    (step 56 [14,12,6,10,16,16,s.val] D.val).take 6
  sixth55 : (rows.getD (base+55) []).getD 5 0=8
  cut55_six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0
  gate55 : (p.val+C.val)/10=0
  incoming_image : s.val=2*p.val+C.val
  upper55 : p.val≤9
  formula57 : k.val=(s.val+1)%10+(16+(s.val+D.val)/10)%10
  cut57_five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1
  gate57 : (k.val+E.val)/10=1
  lower57 : 9≤k.val
  upper57 : k.val≤16

theorem caps_phase56_six_sixteen_sixteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    ∃ p s k : Fin 19, ∃ C D E : Fin 2,
      ActualProfile width rows base p s k C D E := by
  obtain ⟨i,x,a,b,c,prior⟩ :=
    Terminal56SixSixteenSixthSource.caps_phase56_six_sixteen_source_sixth_profile
      width rows hc base hb h56 h16
  obtain ⟨u56,y57,t56,A57,B58,C59,D60,E61,F62,G63,H64,future⟩ := prior.prior
  have hw7 := future.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have sourceU : u56.val=16 := future.uval.trans hSixteen
  have preimage := phase55_preimage width rows hc base hb hw6
    prior.five55 prior.cut55_zero hSixteen
  have high57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 := by
    have projected := Terminal56SixSixteenNextCut.source_eleven_sixteen
      u56.val (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5)
      y57.val A57.val future.sixth_port (Or.inr sourceU)
    exact future.acut.symm.trans projected.2
  have earlierImage : (step 56 [14,12,6,10,16,16] t56.val).take 5=
      [8,9,7,8,y57.val] := by
    simpa only [sourceU] using future.image56
  have cell57 := congrArg (fun q : List Nat => q.getD 4 0) earlierImage
  change ((step 56 [14,12,6,10,16,16] t56.val).take 5).getD 4 0=y57.val at cell57
  have yFourteen : y57.val=14 :=
    cell57.symm.trans (fifth57_value t56.val (Nat.le_of_lt_succ t56.isLt))
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide)))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))
  let p : Fin 19 := ⟨(rows.getD (base+55) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports55.2.2.1)⟩
  let s : Fin 19 := ⟨(rows.getD (base+56) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports56.2.2.1)⟩
  let k : Fin 19 := ⟨(rows.getD (base+57) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports57.2.2.1)⟩
  have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,8,8] := by
    simpa only [prior.five55,preimage.1] using
      (take_succ_getD (rows.getD (base+55) []) 5
        (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7))
  have q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,p.val] := by
    simpa only [q55six] using
      (take_succ_getD (rows.getD (base+55) []) 6
        (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7))
  obtain ⟨C,Ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+56) []).take 7=
    (step 55 ((rows.getD (base+55) []).take 7) C.val).take 7 at out55
  rw [q55] at out55
  have gate55 : (p.val+C.val)/10=0 :=
    (actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      6 hw7 _ q55 C Ccut).symm.trans preimage.2
  have imageS : s.val=p.val%10+(p.val+C.val)%10 :=
    (take_value _ _ 7 6 (by decide) out55).trans (seventh56_image p.val C.val)
  have selected := seventh56_selection p.val C.val (Nat.le_of_lt_succ C.isLt) gate55
  have q56six : (rows.getD (base+56) []).take 6=[14,12,6,10,16,16] := by
    simpa only [sourceU] using future.q56
  have q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,s.val] := by
    simpa only [q56six] using
      (take_succ_getD (rows.getD (base+56) []) 6
        (by rw [ports56.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7))
  obtain ⟨D,Dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+57) []).take 6=
    (step 56 ((rows.getD (base+56) []).take 7) D.val).take 6 at out56
  rw [q56] at out56
  have formula : k.val=(s.val+1)%10+(16+(s.val+D.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) out56).trans (sixth57_image s.val D.val)
  have upperK : k.val≤16 := by
    rw [formula]
    exact sixth57_upper s.val D.val
      (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ D.isLt)
  have q57five : (rows.getD (base+57) []).take 5=[8,9,7,8,14] := by
    simpa only [yFourteen] using future.q57
  have q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,k.val] := by
    simpa only [q57five] using
      (take_succ_getD (rows.getD (base+57) []) 5
        (by rw [ports57.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7))
  let E : Fin 2 := ⟨highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6,
    Nat.lt_succ_of_le (ports57.2.2.2.2.1 6)⟩
  have Ecut : E.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6 := rfl
  have gate57 : (k.val+E.val)/10=1 :=
    (actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      5 hw6 _ q57 E Ecut).symm.trans high57
  exact ⟨p,s,k,C,D,E,{
    prior := ⟨i,x,a,b,c,prior⟩
    width_seven := hw7
    pval := rfl
    sval := rfl
    kval := rfl
    Ccut := Ccut
    Dcut := Dcut
    Ecut := Ecut
    q55 := q55
    q56 := q56
    q57 := q57
    image55 := out55
    image56 := out56
    sixth55 := preimage.1
    cut55_six := preimage.2
    gate55 := gate55
    incoming_image := imageS.trans selected.2.1
    upper55 := selected.1
    formula57 := formula
    cut57_five := high57
    gate57 := gate57
    lower57 := quotient_one_lower k.val E.val (Nat.le_of_lt_succ E.isLt) gate57
    upper57 := upperK }⟩

theorem caps_phase56_six_sixteen_sixteen_sixth57_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+57) []).getD 5 0≤16 := by
  obtain ⟨p,s,k,C,D,E,history⟩ :=
    caps_phase56_six_sixteen_sixteen_incoming_profile width rows hc base hb h56 h16 hSixteen
  calc
    _=k.val := history.kval.symm
    _≤16 := history.upper57

theorem caps_phase56_six_sixteen_sixteen_source55
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+55) []).getD 5 0=8 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 ∧
      (rows.getD (base+55) []).getD 6 0≤9 := by
  obtain ⟨p,s,k,C,D,E,history⟩ :=
    caps_phase56_six_sixteen_sixteen_incoming_profile width rows hc base hb h56 h16 hSixteen
  refine ⟨history.sixth55,history.cut55_six,?_⟩
  calc
    _=p.val := history.pval.symm
    _≤9 := history.upper55

#print axioms caps_phase56_six_sixteen_sixteen_incoming_profile
#print axioms caps_phase56_six_sixteen_sixteen_sixth57_upper
#print axioms caps_phase56_six_sixteen_sixteen_source55
end W20ScalarT240.Terminal56SixSixteenSixteenIncoming
