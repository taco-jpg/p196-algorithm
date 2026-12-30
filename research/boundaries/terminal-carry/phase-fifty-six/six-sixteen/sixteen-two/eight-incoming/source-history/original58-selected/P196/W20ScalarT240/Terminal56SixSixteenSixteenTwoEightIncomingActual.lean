import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFutureActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncoming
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

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i
abbrev L (rows : List (List Nat)) (base s i : Nat) : Nat :=
  lowCarryAt (Q rows base s) (leftLow (base+s) (cut (base+s))) i

/-- Two actual zero reverse cuts cannot both be at the scalar tail. -/
theorem caps_two_zero_width
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hw : n+1≤width)
    (cut53 : H rows base 53 n=0) (cut55 : H rows base 55 n=0) :
    n+2≤width := by
  by_cases longer : n+2≤width
  · exact longer
  · have sameWidth : width=n+1 := by omega
    have boundary : ∀ t : Nat, t<240 →
        highCarryAt (rows.getD t []) (scalarCarry t) n=scalarCarry t := by
      intro t ht
      have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
      have index : n<(rows.getD t []).length := by rw [ports.1,sameWidth]; omega
      have tail : (rows.getD t []).getD n 0=scalar t := by
        simpa only [tailDigit,sameWidth,Nat.add_sub_cancel] using
          caps_scalar_tail width rows hc t ht
      have exit : highCarryAt (rows.getD t []) (scalarCarry t) (n+1)=scalarCarry t := by
        simpa only [sameWidth] using ports.2.2.2.2.2.2.2.2
      rw [highCarryAt_eq _ _ n index,tail,exit]
      exact (scalar_facts_all t).2.2.1
    have b53 := boundary (base+53) (phase_lt base 53 hb (by decide))
    have b55 := boundary (base+55) (phase_lt base 55 hb (by decide))
    have zero53 : scalarCarry (base+53)=0 := b53.symm.trans cut53
    have zero55 : scalarCarry (base+55)=0 := b55.symm.trans cut55
    have impossible : ¬(scalarCarry (base+53)=0 ∧ scalarCarry (base+55)=0) := by
      rcases hb with rfl | rfl | rfl <;> decide
    exact False.elim (impossible ⟨zero53,zero55⟩)

theorem caps_pair_low_tag
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i b : Nat) (hs : s≤69) (hi : i<width)
    (hb1 : 1≤b) (hb8 : b≤8)
    (values : (Q rows base s).getD i 0=b ∨ (Q rows base s).getD i 0=b+9) :
    (Q rows base s).getD i 0=b+9*L rows base s (i+1) := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have index : i<(Q rows base s).length := by rw [ports.1]; exact hi
  have tag := pair_tag b ((Q rows base s).getD i 0) (L rows base s i)
    hb1 hb8 (ports.2.2.2.1 i) values
  change (Q rows base s).getD i 0=b+9*
    lowCarryAt (Q rows base s) (leftLow (base+s) (cut (base+s))) (i+1)
  rw [lowCarryAt_succ _ _ i index]
  exact tag

/-- The destination index is i and the delayed high source index is also i. -/
theorem caps_moving52_reflected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i : Nat) (hi : i+1<width) :
    (Q rows base 53).getD i 0=
      ((Q rows base 52).getD (i+1) 0+L rows base 52 (i+1))%10+
      ((Q rows base 52).getD i 0+
        ((Q rows base 52).getD (i+1) 0+H rows base 52 (i+2))/10)%10 := by
  have facts := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (Q rows base 52) (Q rows base 53)=true := by
    simpa only [facts.2.1] using actual_edge width rows hc (base+52) facts.1
  have ports := edge_ports width (base+52) _ _ edge52
  have index : i+1<(Q rows base 52).length := by rw [ports.1]; exact hi
  have index0 : i<(Q rows base 52).length := by omega
  have clock52 : clock (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have image := moving_cell width (base+52) _ _ edge52 clock52 advance52 i hi
  rw [lowDigitAt_eq _ _ (i+1) index,highDigitAt_eq _ _ i index0,
    highCarryAt_eq _ _ (i+1) index] at image
  exact image

structure IncomingProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal53FiveSixSevenIncoming.ActualProfile rows base
  q53 : (Q rows base 53).take 8=[12,10,5,6,7,6,4,10]
  seventh52 : (Q rows base 52).getD 6 0=2 ∨ (Q rows base 52).getD 6 0=11
  eighth52 : (Q rows base 52).getD 7 0=2 ∨ (Q rows base 52).getD 7 0=11
  ninth52 : (Q rows base 52).getD 8 0=8 ∨ (Q rows base 52).getD 8 0=17
  ninth_tag : (Q rows base 52).getD 8 0=8+9*L rows base 52 9
  ninth_image : (Q rows base 53).getD 8 0=
    ((Q rows base 52).getD 9 0+L rows base 52 9)%10+
    ((Q rows base 52).getD 8 0+
      ((Q rows base 52).getD 9 0+H rows base 52 10)/10)%10
  ninth_lower : 7≤(Q rows base 53).getD 8 0

theorem caps_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (prior : Terminal53FiveSixSevenIncoming.ActualProfile rows base)
    (q53 : (Q rows base 53).take 8=[12,10,5,6,7,6,4,10]) :
    IncomingProfile rows base := by
  have ports := edge_ports width (base+52) _ _
    (actual_edge width rows hc _ (phase_lt base 52 hb (by decide)))
  have tag5 := caps_pair_low_tag width rows hc base hb 52 5 4 (by decide) (by omega)
    (by decide) (by decide) prior.sixth52
  have im5 := caps_moving52_reflected width rows hc base hb 5 (by omega)
  have val5 : (Q rows base 53).getD 5 0=6 :=
    take_value _ _ 8 5 (by decide) q53
  have target5 := im5.symm.trans val5
  rw [tag5] at target5
  have v6 := reflected_preimage 4 2 ((Q rows base 52).getD 6 0)
    (L rows base 52 6) (H rows base 52 7)
    (by decide) (by decide) (by decide) (by decide)
    (getD_bound _ 6 ports.2.2.1) (ports.2.2.2.1 6) (ports.2.2.2.2.1 7) target5
  have tag6 := caps_pair_low_tag width rows hc base hb 52 6 2 (by decide) (by omega)
    (by decide) (by decide) v6
  have im6 := caps_moving52_reflected width rows hc base hb 6 (by omega)
  have val6 : (Q rows base 53).getD 6 0=4 :=
    take_value _ _ 8 6 (by decide) q53
  have target6 := im6.symm.trans val6
  rw [tag6] at target6
  have v7 := reflected_preimage 2 2 ((Q rows base 52).getD 7 0)
    (L rows base 52 7) (H rows base 52 8)
    (by decide) (by decide) (by decide) (by decide)
    (getD_bound _ 7 ports.2.2.1) (ports.2.2.2.1 7) (ports.2.2.2.2.1 8) target6
  have tag7 := caps_pair_low_tag width rows hc base hb 52 7 2 (by decide) (by omega)
    (by decide) (by decide) v7
  have im7 := caps_moving52_reflected width rows hc base hb 7 (by omega)
  have val7 : (Q rows base 53).getD 7 0=10 :=
    take_value _ _ 8 7 (by decide) q53
  have target7 := im7.symm.trans val7
  rw [tag7] at target7
  have v8 := reflected_preimage 2 8 ((Q rows base 52).getD 8 0)
    (L rows base 52 8) (H rows base 52 9)
    (by decide) (by decide) (by decide) (by decide)
    (getD_bound _ 8 ports.2.2.1) (ports.2.2.2.1 8) (ports.2.2.2.2.1 9) target7
  have tag8 := caps_pair_low_tag width rows hc base hb 52 8 8 (by decide) (by omega)
    (by decide) (by decide) v8
  have im8 := caps_moving52_reflected width rows hc base hb 8 (by omega)
  have lower : 7≤(Q rows base 53).getD 8 0 := by
    rw [im8]
    exact incoming_lower ((Q rows base 52).getD 8 0) ((Q rows base 52).getD 9 0)
      (L rows base 52 9) (H rows base 52 10) tag8
      (getD_bound _ 9 ports.2.2.1) (ports.2.2.2.1 9) (ports.2.2.2.2.1 10)
  exact ⟨prior,q53,v6,v7,v8,tag8,im8,lower⟩

theorem caps_seven_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (p : IncomingProfile rows base)
    (seven : (Q rows base 53).getD 8 0=7) (zero : H rows base 53 9=0) :
    False := by
  have facts51 := phase_facts base 51 hb (by decide)
  have facts52 := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (Q rows base 52) (Q rows base 53)=true := by
    simpa only [facts52.2.1] using actual_edge width rows hc (base+52) facts52.1
  have edge51 : edgeB width (base+52-1) (Q rows base 51) (Q rows base 52)=true := by
    have time : base+52-1=base+51 := by omega
    rw [time]
    simpa only [facts51.2.1] using actual_edge width rows hc (base+51) facts51.1
  have ports := edge_ports width (base+52) _ _ edge52
  have index9 : 9<(Q rows base 52).length := by rw [ports.1]; omega
  have pre := seven_incoming ((Q rows base 52).getD 8 0)
    ((Q rows base 52).getD 9 0) (L rows base 52 9) (H rows base 52 10)
    p.ninth_tag (getD_bound _ 9 ports.2.2.1)
    (ports.2.2.2.1 9) (ports.2.2.2.2.1 10) (p.ninth_image.symm.trans seven)
  have low10 : L rows base 52 10=1 := by
    change lowCarryAt (Q rows base 52) (leftLow (base+52) (cut (base+52))) (9+1)=1
    rw [lowCarryAt_succ _ _ 9 index9]
    change ((Q rows base 52).getD 9 0+L rows base 52 9)/10=1
    rw [pre.2.1,pre.2.2.1]
  have previous : highDigitAt (Q rows base 52) (scalarCarry (base+52)) 9=9 := by
    rw [highDigitAt_eq _ _ 9 index9]
    change ((Q rows base 52).getD 9 0+H rows base 52 10)%10=9
    rw [pre.2.2.1,pre.2.2.2]
  have clock51 : clock (base+52-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance51 : advance (base+52-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock52 : clock (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+52)
    (Q rows base 51) (Q rows base 52) (Q rows base 53)
    edge51 edge52 clock51 advance51 clock52 advance52 10 (by decide) hw10
    low10 pre.2.2.2 (by simpa only [facts52.2.1] using zero) previous

structure BaseProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightFuture.OriginalProfile width rows base
  width_ten : 10≤width
  q53 : (Q rows base 53).take 8=[12,10,5,6,7,6,4,10]
  q54 : (Q rows base 54).take 8=[5,1,11,12,14,12,9,0]
  q55 : (Q rows base 55).take 8=[7,6,3,5,8,8,2,10]
  q56 : (Q rows base 56).take 8=[14,12,6,10,16,16,5,0]
  q57 : (Q rows base 57).take 7=[8,9,7,8,14,12,5]
  q58 : (Q rows base 58).take 7=[16,18,14,17,9,5,11]
  q59 : (Q rows base 59).take 7=[15,16,14,13,7,15,7]
  q60 : (Q rows base 60).take 7=[11,14,10,7,16,10,16]
  q61 : (Q rows base 61).take 7=[7,6,8,14,8,8,7]
  cut53_eight : H rows base 53 8=0
  cut55_eight : H rows base 55 8=0
  cut57_seven : H rows base 57 7=0
  cut59_seven : H rows base 59 7=1

theorem caps_base_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoEightFuture.OriginalProfile width rows base)
    (hEight : (Q rows base 61).getD 5 0=8) :
    BaseProfile width rows base := by
  have original := prior.prior.prior.prior
  obtain ⟨r,t,l,m,n,s,a,b,c,d,e,f,late⟩ := original.late
  have selectedEight : Terminal56SixSixteenSixteenTwoSixth.TailPorts
      a.val c.val e.val f.val 8 := by
    simpa only [hEight] using late.selected
  have picked : a.val=0 ∧ e.val=1 := by
    rcases selectedEight.2 with left | right
    · exact ⟨left.1,by omega⟩
    · omega
  have tZero : t.val=0 := by
    simpa only [late.source_ten,picked.1] using late.prior.image56
  have lFive : l.val=5 := by
    have image := late.prior.image57
    have bound := b.isLt
    rw [tZero] at image
    omega
  have mEleven : m.val=11 := by
    simpa only [lFive,selectedEight.1] using late.prior.image58
  have nSeven : n.val=7 := by
    have image := late.prior.image59
    have bound := d.isLt
    rw [mEleven] at image
    omega
  have cut53 : H rows base 53 8=0 := original.incoming.cut53_eight
  have cut55 : H rows base 55 8=0 := late.prior.acut.symm.trans picked.1
  have hw10 : 10≤width := caps_two_zero_width width rows hc base hb 8
    original.incoming.width_nine cut53 cut55
  have hw8 : 8≤width := by omega
  obtain ⟨A,Acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 8 (by decide) hw8 8 (by decide)
  have Azero : A.val=0 := Acut.trans cut53
  have q54 : (Q rows base 54).take 8=[5,1,11,12,14,12,9,0] := by
    simpa only [forwardPrefix,original.incoming.q53,Azero] using out53
  obtain ⟨k,u,v,w,z,A0,B0,C0,D0,E0,column⟩ := prior.column
  have q61 : (Q rows base 61).take 7=[7,6,8,14,8,8,7] := by
    simpa only [column.selected.1] using column.q61
  exact {
    prior := prior
    width_ten := hw10
    q53 := original.incoming.q53
    q54 := q54
    q55 := by simpa only [late.source_ten] using late.prior.q55
    q56 := by simpa only [tZero] using late.prior.q56
    q57 := by simpa only [lFive] using late.prior.q57
    q58 := by simpa only [mEleven] using late.prior.q58
    q59 := by simpa only [nSeven] using late.prior.q59
    q60 := prior.q60
    q61 := q61
    cut53_eight := cut53
    cut55_eight := cut55
    cut57_seven := original.cut57_seven
    cut59_seven := late.prior.ecut.symm.trans picked.2 }

structure LateColumnProfile (rows : List (List Nat)) (base : Nat)
    (j k n p : Fin 19) (e f g h : Fin 2) : Prop where
  jval : j.val=(Q rows base 57).getD 7 0
  kval : k.val=(Q rows base 58).getD 7 0
  nval : n.val=(Q rows base 59).getD 7 0
  pval : p.val=(Q rows base 60).getD 7 0
  ecut : e.val=H rows base 57 8
  fcut : f.val=H rows base 58 8
  gcut : g.val=H rows base 59 8
  hcut : h.val=H rows base 60 8
  q57 : (Q rows base 57).take 8=[8,9,7,8,14,12,5,j.val]
  q58 : (Q rows base 58).take 8=[16,18,14,17,9,5,11,k.val]
  q59 : (Q rows base 59).take 8=[15,16,14,13,7,15,7,n.val]
  q60 : (Q rows base 60).take 8=[11,14,10,7,16,10,16,p.val]
  image57 : (Q rows base 58).take 8=
    (step 57 [8,9,7,8,14,12,5,j.val] e.val).take 8
  image58 : (Q rows base 59).take 8=
    (step 58 [16,18,14,17,9,5,11,k.val] f.val).take 8
  image59 : (Q rows base 60).take 8=
    (step 59 [15,16,14,13,7,15,7,n.val] g.val).take 8
  image60 : (Q rows base 61).take 7=
    (step 60 [11,14,10,7,16,10,16,p.val] h.val).take 7
  next58 : k.val=Terminal56SixSixteenSixteenTwoEightIncoming.next58 j.val e.val
  next59 : n.val=Terminal56SixSixteenSixteenTwoEightIncoming.next59 k.val f.val
  next60 : p.val=Terminal56SixSixteenSixteenTwoEightIncoming.next60 n.val g.val
  last : Terminal56SixSixteenSixteenTwoEightIncoming.next61 p.val h.val=7
  first : (j.val+e.val)/10=0
  third : (n.val+g.val)/10=1
  selected : LatePort j.val e.val g.val h.val k.val n.val p.val

theorem caps_late_column
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : BaseProfile width rows base) :
    ∃ j k n p : Fin 19, ∃ e f g h : Fin 2,
      LateColumnProfile rows base j k n p e f g h := by
  have hw8 : 8≤width := by have hw := prior.width_ten; omega
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  let j : Fin 19 := ⟨(Q rows base 57).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports57.2.2.1)⟩
  let k : Fin 19 := ⟨(Q rows base 58).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports58.2.2.1)⟩
  let n : Fin 19 := ⟨(Q rows base 59).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports59.2.2.1)⟩
  let p : Fin 19 := ⟨(Q rows base 60).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports60.2.2.1)⟩
  have index57 : 7<(Q rows base 57).length := by rw [ports57.1]; omega
  have index58 : 7<(Q rows base 58).length := by rw [ports58.1]; omega
  have index59 : 7<(Q rows base 59).length := by rw [ports59.1]; omega
  have index60 : 7<(Q rows base 60).length := by rw [ports60.1]; omega
  have q57 : (Q rows base 57).take 8=[8,9,7,8,14,12,5,j.val] := by
    calc
      _=(Q rows base 57).take 7 ++ [j.val] := take_succ_getD _ 7 index57
      _=[8,9,7,8,14,12,5,j.val] := congrArg (fun row : List Nat => row ++ [j.val]) prior.q57
  have q58 : (Q rows base 58).take 8=[16,18,14,17,9,5,11,k.val] := by
    calc
      _=(Q rows base 58).take 7 ++ [k.val] := take_succ_getD _ 7 index58
      _=[16,18,14,17,9,5,11,k.val] := congrArg (fun row : List Nat => row ++ [k.val]) prior.q58
  have q59 : (Q rows base 59).take 8=[15,16,14,13,7,15,7,n.val] := by
    calc
      _=(Q rows base 59).take 7 ++ [n.val] := take_succ_getD _ 7 index59
      _=[15,16,14,13,7,15,7,n.val] := congrArg (fun row : List Nat => row ++ [n.val]) prior.q59
  have q60 : (Q rows base 60).take 8=[11,14,10,7,16,10,16,p.val] := by
    calc
      _=(Q rows base 60).take 7 ++ [p.val] := take_succ_getD _ 7 index60
      _=[11,14,10,7,16,10,16,p.val] := congrArg (fun row : List Nat => row ++ [p.val]) prior.q60
  obtain ⟨e,ecut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨f,fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨g,gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨h,hcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 8 (by decide) hw8 7 (by decide)
  have image57 : (Q rows base 58).take 8=
      (step 57 [8,9,7,8,14,12,5,j.val] e.val).take 8 := by
    simpa only [forwardPrefix,q57] using out57
  have image58 : (Q rows base 59).take 8=
      (step 58 [16,18,14,17,9,5,11,k.val] f.val).take 8 := by
    simpa only [forwardPrefix,q58] using out58
  have image59 : (Q rows base 60).take 8=
      (step 59 [15,16,14,13,7,15,7,n.val] g.val).take 8 := by
    simpa only [forwardPrefix,q59] using out59
  have image60 : (Q rows base 61).take 7=
      (step 60 [11,14,10,7,16,10,16,p.val] h.val).take 7 := by
    simpa only [forwardPrefix,q60] using out60
  have im58 : k.val=next58 j.val e.val :=
    (take_value _ _ 8 7 (by decide) image57).trans (eighth58_image j.val e.val)
  have im59 : n.val=next59 k.val f.val :=
    (take_value _ _ 8 7 (by decide) image58).trans (eighth59_image k.val f.val)
  have im60 : p.val=next60 n.val g.val :=
    (take_value _ _ 8 7 (by decide) image59).trans (eighth60_image n.val g.val)
  have im61 : (Q rows base 61).getD 6 0=next61 p.val h.val :=
    (take_value _ _ 7 6 (by decide) image60).trans (seventh61_image p.val h.val)
  have last : next61 p.val h.val=7 := im61.symm.trans prior.prior.seventh61
  have rec57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 7 hw8 _ q57 e ecut
  change H rows base 57 7=(j.val+e.val)/10 at rec57
  have first : (j.val+e.val)/10=0 := rec57.symm.trans prior.cut57_seven
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 7 hw8 _ q59 g gcut
  change H rows base 59 7=(n.val+g.val)/10 at rec59
  have third : (n.val+g.val)/10=1 := rec59.symm.trans prior.cut59_seven
  have jbound : j.val<10 := by omega
  have picked := late_ports ⟨j.val,jbound⟩ e f g h first
    (by simpa only [im59,im58] using third)
    (by simpa only [im60,im59,im58] using last)
  change LatePort j.val e.val g.val h.val
    (next58 j.val e.val)
    (next59 (next58 j.val e.val) f.val)
    (next60 (next59 (next58 j.val e.val) f.val) g.val) at picked
  have selected : LatePort j.val e.val g.val h.val k.val n.val p.val := by
    simpa only [im60,im59,im58] using picked
  exact ⟨j,k,n,p,e,f,g,h,{
    jval := rfl
    kval := rfl
    nval := rfl
    pval := rfl
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    image57 := image57
    image58 := image58
    image59 := image59
    image60 := image60
    next58 := im58
    next59 := im59
    next60 := im60
    last := last
    first := first
    third := third
    selected := selected }⟩

structure SourceColumnProfile (rows : List (List Nat)) (base : Nat)
    (j y u r t : Fin 19) (a b c d : Fin 2) : Prop where
  yval : y.val=(Q rows base 53).getD 8 0
  uval : u.val=(Q rows base 54).getD 8 0
  rval : r.val=(Q rows base 55).getD 8 0
  tval : t.val=(Q rows base 56).getD 8 0
  acut : a.val=H rows base 53 9
  bcut : b.val=H rows base 54 9
  ccut : c.val=H rows base 55 9
  dcut : d.val=H rows base 56 9
  q53 : (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,y.val]
  q54 : (Q rows base 54).take 9=[5,1,11,12,14,12,9,0,u.val]
  q55 : (Q rows base 55).take 9=[7,6,3,5,8,8,2,10,r.val]
  q56 : (Q rows base 56).take 9=[14,12,6,10,16,16,5,0,t.val]
  image53 : (Q rows base 54).take 9=
    (step 53 [12,10,5,6,7,6,4,10,y.val] a.val).take 9
  image54 : (Q rows base 55).take 9=
    (step 54 [5,1,11,12,14,12,9,0,u.val] b.val).take 9
  image55 : (Q rows base 56).take 9=
    (step 55 [7,6,3,5,8,8,2,10,r.val] c.val).take 9
  image56 : (Q rows base 57).take 8=
    (step 56 [14,12,6,10,16,16,5,0,t.val] d.val).take 8
  next54 : u.val=Terminal56SixSixteenSixteenTwoEightIncoming.next54 y.val a.val
  next55 : r.val=Terminal56SixSixteenSixteenTwoEightIncoming.next55 u.val b.val
  next56 : t.val=Terminal56SixSixteenSixteenTwoEightIncoming.next56 r.val c.val
  next57 : j.val=Terminal56SixSixteenSixteenTwoEightIncoming.next57 t.val d.val
  first : (y.val+a.val)/10=0
  third : (r.val+c.val)/10=0
  selected : SourcePort y.val a.val c.val u.val r.val t.val j.val

theorem caps_source_column
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : BaseProfile width rows base) (incoming : IncomingProfile rows base)
    (j k n p : Fin 19) (e f g h : Fin 2)
    (late : LateColumnProfile rows base j k n p e f g h) :
    ∃ y u r t : Fin 19, ∃ a b c d : Fin 2,
      SourceColumnProfile rows base j y u r t a b c d := by
  have hw9 : 9≤width := by have hw := prior.width_ten; omega
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  let y : Fin 19 := ⟨(Q rows base 53).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports53.2.2.1)⟩
  let u : Fin 19 := ⟨(Q rows base 54).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports54.2.2.1)⟩
  let r : Fin 19 := ⟨(Q rows base 55).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports55.2.2.1)⟩
  let t : Fin 19 := ⟨(Q rows base 56).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports56.2.2.1)⟩
  have index53 : 8<(Q rows base 53).length := by rw [ports53.1]; omega
  have index54 : 8<(Q rows base 54).length := by rw [ports54.1]; omega
  have index55 : 8<(Q rows base 55).length := by rw [ports55.1]; omega
  have index56 : 8<(Q rows base 56).length := by rw [ports56.1]; omega
  have q53 : (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,y.val] := by
    calc
      _=(Q rows base 53).take 8 ++ [y.val] := take_succ_getD _ 8 index53
      _=[12,10,5,6,7,6,4,10,y.val] := congrArg (fun row : List Nat => row ++ [y.val]) prior.q53
  have q54 : (Q rows base 54).take 9=[5,1,11,12,14,12,9,0,u.val] := by
    calc
      _=(Q rows base 54).take 8 ++ [u.val] := take_succ_getD _ 8 index54
      _=[5,1,11,12,14,12,9,0,u.val] := congrArg (fun row : List Nat => row ++ [u.val]) prior.q54
  have q55 : (Q rows base 55).take 9=[7,6,3,5,8,8,2,10,r.val] := by
    calc
      _=(Q rows base 55).take 8 ++ [r.val] := take_succ_getD _ 8 index55
      _=[7,6,3,5,8,8,2,10,r.val] := congrArg (fun row : List Nat => row ++ [r.val]) prior.q55
  have q56 : (Q rows base 56).take 9=[14,12,6,10,16,16,5,0,t.val] := by
    calc
      _=(Q rows base 56).take 8 ++ [t.val] := take_succ_getD _ 8 index56
      _=[14,12,6,10,16,16,5,0,t.val] := congrArg (fun row : List Nat => row ++ [t.val]) prior.q56
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) hw9 8 (by decide)
  have image53 : (Q rows base 54).take 9=
      (step 53 [12,10,5,6,7,6,4,10,y.val] a.val).take 9 := by
    simpa only [forwardPrefix,q53] using out53
  have image54 : (Q rows base 55).take 9=
      (step 54 [5,1,11,12,14,12,9,0,u.val] b.val).take 9 := by
    simpa only [forwardPrefix,q54] using out54
  have image55 : (Q rows base 56).take 9=
      (step 55 [7,6,3,5,8,8,2,10,r.val] c.val).take 9 := by
    simpa only [forwardPrefix,q55] using out55
  have image56 : (Q rows base 57).take 8=
      (step 56 [14,12,6,10,16,16,5,0,t.val] d.val).take 8 := by
    simpa only [forwardPrefix,q56] using out56
  have im54 : u.val=next54 y.val a.val :=
    (take_value _ _ 9 8 (by decide) image53).trans (ninth54_image y.val a.val)
  have im55 : r.val=next55 u.val b.val :=
    (take_value _ _ 9 8 (by decide) image54).trans (ninth55_image u.val b.val)
  have im56 : t.val=next56 r.val c.val :=
    (take_value _ _ 9 8 (by decide) image55).trans (ninth56_image r.val c.val)
  have im57 : j.val=next57 t.val d.val :=
    late.jval.trans
      ((take_value _ _ 8 7 (by decide) image56).trans (eighth57_image t.val d.val))
  have rec53 := actual_cut width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) 8 hw9 _ q53 a acut
  change H rows base 53 8=(y.val+a.val)/10 at rec53
  have first : (y.val+a.val)/10=0 := rec53.symm.trans prior.cut53_eight
  have rec55 := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 8 hw9 _ q55 c ccut
  change H rows base 55 8=(r.val+c.val)/10 at rec55
  have third : (r.val+c.val)/10=0 := rec55.symm.trans prior.cut55_eight
  have lower : 7≤y.val := incoming.ninth_lower
  have upper : y.val≤9 := by omega
  let i : Fin 3 := ⟨y.val-7,by omega⟩
  have yi : 7+i.val=y.val := by dsimp [i]; omega
  have later := late_values j.val e.val g.val h.val k.val n.val p.val late.selected
  have picked := source_ports i a b c d
    (by simpa only [yi] using first)
    (by simpa only [yi,im55,im54] using third)
    (by simpa only [yi,im57,im56,im55,im54] using later)
  have selected : SourcePort y.val a.val c.val u.val r.val t.val j.val := by
    simpa only [yi,im57,im56,im55,im54] using picked
  exact ⟨y,u,r,t,a,b,c,d,{
    yval := rfl
    uval := rfl
    rval := rfl
    tval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    image53 := image53
    image54 := image54
    image55 := image55
    image56 := image56
    next54 := im54
    next55 := im55
    next56 := im56
    next57 := im57
    first := first
    third := third
    selected := selected }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightFuture.OriginalProfile width rows base
  boundary : BaseProfile width rows base
  incoming : IncomingProfile rows base
  columns : ∃ (j k n p y u r t : Fin 19) (e f g h a b c d : Fin 2),
    LateColumnProfile rows base j k n p e f g h ∧
      SourceColumnProfile rows base j y u r t a b c d
  width_ten : 10≤width
  q53 : (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,8]
  q54 : (Q rows base 54).take 9=[5,1,11,12,14,12,9,0,17]
  q55 : (Q rows base 55).take 9=[7,6,3,5,8,8,2,10,8]
  q56 : (Q rows base 56).take 9=[14,12,6,10,16,16,5,0,17]
  q57 : (Q rows base 57).take 8=[8,9,7,8,14,12,5,8]
  cut53_nine : H rows base 53 9=0
  cut55_nine : H rows base 55 9=0
  later :
    (H rows base 57 8=0 ∧ H rows base 59 8=1 ∧ H rows base 60 8=1 ∧
      (Q rows base 58).getD 7 0=16 ∧ (Q rows base 59).getD 7 0=9 ∧
      (Q rows base 60).getD 7 0=9) ∨
    (H rows base 57 8=1 ∧ H rows base 59 8=0 ∧
      (Q rows base 58).getD 7 0=17 ∧ (Q rows base 59).getD 7 0=10 ∧
      (Q rows base 60).getD 7 0=0)

theorem caps_phase56_six_sixteen_sixteen_two_eight_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (hSixteen : (Q rows base 56).getD 5 0=16)
    (hTwo : (Q rows base 55).getD 6 0=2)
    (hEight : (Q rows base 61).getD 5 0=8) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoEightFuture.caps_phase56_six_sixteen_sixteen_two_eight_future_profile
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  have boundary := caps_base_profile width rows hc base hb prior hEight
  have incoming := caps_incoming_profile width rows hc base hb boundary.width_ten
    prior.prior.prior.prior.incoming.incoming boundary.q53
  obtain ⟨j,k,n,p,e,f,g,h,late⟩ := caps_late_column width rows hc base hb boundary
  obtain ⟨y,u,r,t,a,b,c,d,early⟩ :=
    caps_source_column width rows hc base hb boundary incoming j k n p e f g h late
  have chosen : y.val=8 ∧ a.val=0 ∧ c.val=0 ∧
      u.val=17 ∧ r.val=8 ∧ t.val=17 ∧ j.val=8 := by
    rcases early.selected with ⟨ySeven,aZero,_,_,_,_,_⟩ | good
    · exact False.elim (caps_seven_zero_excluded width rows hc base hb boundary.width_ten
        incoming (early.yval.symm.trans ySeven) (early.acut.symm.trans aZero))
    · exact good
  rcases chosen with ⟨yEight,aZero,cZero,uSeventeen,rEight,tSeventeen,jEight⟩
  have later :
      (H rows base 57 8=0 ∧ H rows base 59 8=1 ∧ H rows base 60 8=1 ∧
        (Q rows base 58).getD 7 0=16 ∧ (Q rows base 59).getD 7 0=9 ∧
        (Q rows base 60).getD 7 0=9) ∨
      (H rows base 57 8=1 ∧ H rows base 59 8=0 ∧
        (Q rows base 58).getD 7 0=17 ∧ (Q rows base 59).getD 7 0=10 ∧
        (Q rows base 60).getD 7 0=0) := by
    rcases late.selected with bad | bad | left | right
    · have small := bad.1; omega
    · have small := bad.1; omega
    · rcases left with ⟨_,eZero,gOne,hOne,kSixteen,nNine,pNine⟩
      exact Or.inl ⟨late.ecut.symm.trans eZero,late.gcut.symm.trans gOne,
        late.hcut.symm.trans hOne,late.kval.symm.trans kSixteen,
        late.nval.symm.trans nNine,late.pval.symm.trans pNine⟩
    · rcases right with ⟨_,eOne,gZero,kSeventeen,nTen,pZero⟩
      exact Or.inr ⟨late.ecut.symm.trans eOne,late.gcut.symm.trans gZero,
        late.kval.symm.trans kSeventeen,late.nval.symm.trans nTen,
        late.pval.symm.trans pZero⟩
  exact {
    prior := prior
    boundary := boundary
    incoming := incoming
    columns := ⟨j,k,n,p,y,u,r,t,e,f,g,h,a,b,c,d,late,early⟩
    width_ten := boundary.width_ten
    q53 := by simpa only [yEight] using early.q53
    q54 := by simpa only [uSeventeen] using early.q54
    q55 := by simpa only [rEight] using early.q55
    q56 := by simpa only [tSeventeen] using early.q56
    q57 := by simpa only [jEight] using late.q57
    cut53_nine := early.acut.symm.trans aZero
    cut55_nine := early.ccut.symm.trans cZero
    later := later }

theorem caps_phase56_six_sixteen_sixteen_two_eight_incoming_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (hSixteen : (Q rows base 56).getD 5 0=16)
    (hTwo : (Q rows base 55).getD 6 0=2)
    (hEight : (Q rows base 61).getD 5 0=8) :
    10≤width ∧ (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,8] ∧
      H rows base 53 9=0 ∧ H rows base 55 9=0 ∧
      (Q rows base 57).take 8=[8,9,7,8,14,12,5,8] := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_incoming_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨p.width_ten,p.q53,p.cut53_nine,p.cut55_nine,p.q57⟩

#print axioms caps_two_zero_width
#print axioms caps_incoming_profile
#print axioms caps_seven_zero_excluded
#print axioms caps_source_column
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_incoming_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_incoming_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncoming
