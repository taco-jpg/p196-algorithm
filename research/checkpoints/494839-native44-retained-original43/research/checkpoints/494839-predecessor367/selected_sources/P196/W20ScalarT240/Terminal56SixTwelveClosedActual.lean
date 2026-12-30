import P196.W20ScalarT240.Terminal56SixTwelveClosedAlgebra
import P196.W20ScalarT240.Terminal56SixTwelveSixClosedActual
import P196.W20ScalarT240.Terminal56SixFifthSevenClosed

namespace W20ScalarT240.Terminal56SixTwelveClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal56SixTwelveFiveLowClosed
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem prefix_width (q : List Nat) (width n : Nat)
    (hl : q.length=width) (hp : (q.take n).length=n) : n≤width := by
  have hm : min n width=n := by
    simpa only [List.length_take,hl] using hp
  calc
    n = min n width := hm.symm
    _ ≤ width := Nat.min_le_right n width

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

/-- The accepted incoming52 history fixes its sixth to3 or12. The same
sixth53=5 then fixes seventh52 to2 or11, bounding seventh53 by12. -/
theorem caps_phase53_five_sixth_seventh_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry : (rows.getD (base+53) []).take 6=[12,10,5,6,6,5]) :
    (rows.getD (base+53) []).getD 6 0≤12 := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  obtain ⟨s,t,u,v,w,z,f,p⟩ :=
    Terminal53IncomingBounds.caps_phase52_incoming53_extended_profile
      width rows hc base hb hw7
  have literal53 :
      Terminal53IncomingBounds.row53wide s.val t.val u.val v.val w.val z.val f.val=
        [12,10,5,6,6,5] := p.q53.symm.trans entry
  have sourcePorts := Terminal56SixTwelveSixth.incoming_sixth_ports
    s.val t.val u.val v.val w.val z.val f.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
    (Nat.le_of_lt_succ f.isLt) (by simpa only [literal53] using
      (rfl : ([12,10,5,6,6,5] : List Nat).take 5=[12,10,5,6,6]))
  have facts := phase_facts base 52 hb (by decide)
  have edge52 := actual_edge width rows hc (base+52) facts.1
  rw [facts.2.1] at edge52
  have ports52 := edge_ports width (base+52) _ _ edge52
  have clock52 : clock (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have i5 : 5<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<8) hw8
  have i6 : 6<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8
  have i7 : 7<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  let L : Fin 2 := ⟨lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 5,
    Nat.lt_succ_of_le (ports52.2.2.2.1 5)⟩
  have low6 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 6=(w.val+L.val)/10 := by
    have value := lowCarryAt_succ (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 5 i5
    rw [←p.wval] at value
    exact value
  have cell5 := moving_cell width (base+52) _ _ edge52 clock52 advance52 5
    (Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
  rw [lowDigitAt_eq _ _ 6 i6,highDigitAt_eq _ _ 5 i5,
    ←p.zval,←p.wval,low6,p.cut6] at cell5
  have value53 : (rows.getD (base+53) []).getD 5 0=5 :=
    take_value _ [12,10,5,6,6,5] 6 5 (by decide) entry
  have image : incomingValue w.val z.val f.val L.val=5 :=
    cell5.symm.trans value53
  have narrowed := incoming_seventh_ports w.val z f L sourcePorts.1 image
  have highBound : highDigitAt (rows.getD (base+52) [])
      (scalarCarry (base+52)) 6≤3 := by
    rw [highDigitAt_eq _ _ 6 i6,←p.zval,←p.fcut]
    exact incoming_high_digit_bound z.val f.val narrowed (Nat.le_of_lt_succ f.isLt)
  have lowBound := lowDigitAt_lt_ten (rows.getD (base+52) [])
    (leftLow (base+52) (cut (base+52))) 7 i7
  have cell6 := moving_cell width (base+52) _ _ edge52 clock52 advance52 6
    (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
  calc
    (rows.getD (base+53) []).getD 6 0 =
        lowDigitAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7+
        highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6 := cell6
    _ ≤ 12 := moving_upper _ _ lowBound highBound

/-- Only the actual53→54→55 seventh-column ports are added. -/
theorem caps_phase53_five_high_seventh_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+53) []).take 6=[12,10,5,6,6,5])
    (h53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1)
    (h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1) :
    13≤(rows.getD (base+53) []).getD 6 0 := by
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  let y : Fin 19 := ⟨(rows.getD (base+53) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports53.2.2.1)⟩
  have index53 : 6<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7
  have q53 : (rows.getD (base+53) []).take 7=source53 y := by
    simpa only [entry] using take_succ_getD (rows.getD (base+53) []) 6 index53
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+54) []).take 7=
    (step 53 ((rows.getD (base+53) []).take 7) a.val).take 7 at out53
  rw [q53] at out53
  have q54 : (rows.getD (base+54) []).take 7=early54 y a := out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+55) []).take 7=
    (step 54 ((rows.getD (base+54) []).take 7) b.val).take 7 at out54
  rw [q54] at out54
  have q55 : (rows.getD (base+55) []).take 7=early55 y a b := out54
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7,
    Nat.lt_succ_of_le (ports55.2.2.2.2.1 7)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7 := rfl
  have gate53 : (y.val+a.val)/10=1 :=
    (actual_cut width rows hc (base+53) (phase_lt base 53 hb (by decide))
      6 hw7 (source53 y) q53 a acut).symm.trans h53
  have gate55 : ((early55 y a b).getD 6 0+c.val)/10=1 :=
    (actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      6 hw7 (early55 y a b) q55 c ccut).symm.trans h55
  exact outgoing_seventh_lower y a b c gate53 gate55

/-- The full original history supplies width8 and the unique source53
sixth/carry pair internally. Its incoming and outgoing bounds contradict. -/
theorem caps_phase56_six_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) : False := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,f,g,h,k,p⟩ :=
    Terminal56SixTwelveSixClosed.caps_phase56_six_twelve_unique_profile
      width rows hc base hb h56 h12
  have hw8 := p.prior.prior.width_eight
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have entry : (rows.getD (base+53) []).take 6=[12,10,5,6,6,5] := by
    simpa only [p.selected.1] using p.prior.prior.prior.q53
  have h53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1 :=
    p.prior.prior.prior.acut.symm.trans p.selected.2.1
  have h55 := Terminal57SevenFourSmallFifth.caps_phase56_six_twelve_cut55_one
    width rows hc base hb h56 h12
  have upper := caps_phase53_five_sixth_seventh_upper width rows hc base hb hw8 entry
  have lower := caps_phase53_five_high_seventh_lower width rows hc base hb hw7 entry h53 h55
  exact (by decide : ¬ (13 : Nat)≤12) (Nat.le_trans lower upper)

theorem caps_phase56_six_fifth_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0=16 := by
  have selected := Terminal56SixFifthSevenClosed.caps_phase56_six_two_fifths
    width rows hc base hb h56
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with h12 | h16
  · exact False.elim (caps_phase56_six_twelve_excluded width rows hc base hb h56 h12)
  · exact h16

#print axioms caps_phase53_five_sixth_seventh_upper
#print axioms caps_phase53_five_high_seventh_lower
#print axioms caps_phase56_six_twelve_excluded
#print axioms caps_phase56_six_fifth_sixteen

end W20ScalarT240.Terminal56SixTwelveClosed
