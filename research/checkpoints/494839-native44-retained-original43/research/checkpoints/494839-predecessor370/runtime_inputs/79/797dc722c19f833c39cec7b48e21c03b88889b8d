import P196.W20ScalarT240.Terminal56SixTwelveSixClosedAlgebra
import P196.W20ScalarT240.Terminal56SixTwelveFiveLowClosedActual

namespace W20ScalarT240.Terminal56SixTwelveSixClosed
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

structure EarlyActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d e : Fin 2) : Prop where
  width_seven : 7≤width
  yval : y.val=(rows.getD (base+53) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  ecut : e.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  cut53six : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0
  cut55six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1
  cut57five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1
  q53 : (rows.getD (base+53) []).take 7=source53 y
  q54 : (rows.getD (base+54) []).take 7=early54 y a
  q55 : (rows.getD (base+55) []).take 7=early55 y a b
  q56 : (rows.getD (base+56) []).take 7=early56 y a b c
  q57 : (rows.getD (base+57) []).take 6=early57 y a b c d
  gate53 : (y.val+a.val)/10=0
  gate55 : ((early55 y a b).getD 6 0+c.val)/10=1
  gate57 : ((early57 y a b c d).getD 5 0+e.val)/10=1
  selected : EarlySelection y.val a.val c.val e.val
    (early54 y a) (early55 y a b) (early56 y a b c) (early57 y a b c d)

/-- The actual57 cut6 is independent of all four new source cut7s. -/
theorem caps_phase53_six_low_nine_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+53) []).take 6=[12,10,5,6,6,6])
    (h53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0)
    (h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1)
    (h57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1) :
    ∃ y : Fin 19, ∃ a b c d e : Fin 2,
      EarlyActualProfile width rows base y a b c d e := by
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
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+56) []).take 7=
    (step 55 ((rows.getD (base+55) []).take 7) c.val).take 7 at out55
  rw [q55] at out55
  have q56 : (rows.getD (base+56) []).take 7=early56 y a b c := out55
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+57) []).take 6=
    (step 56 ((rows.getD (base+56) []).take 7) d.val).take 6 at out56
  rw [q56] at out56
  have q57 : (rows.getD (base+57) []).take 6=early57 y a b c d := out56
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6,
    Nat.lt_succ_of_le (ports57.2.2.2.2.1 6)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6 := rfl
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have gate53 : (y.val+a.val)/10=0 :=
    (actual_cut width rows hc (base+53) (phase_lt base 53 hb (by decide))
      6 hw7 (source53 y) q53 a acut).symm.trans h53
  have gate55 : ((early55 y a b).getD 6 0+c.val)/10=1 :=
    (actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      6 hw7 (early55 y a b) q55 c ccut).symm.trans h55
  have gate57 : ((early57 y a b c d).getD 5 0+e.val)/10=1 :=
    (actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      5 hw6 (early57 y a b c d) q57 e ecut).symm.trans h57
  exact ⟨y,a,b,c,d,e,{
    width_seven := hw7
    yval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    cut53six := h53
    cut55six := h55
    cut57five := h57
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    q57 := q57
    gate53 := gate53
    gate55 := gate55
    gate57 := gate57
    selected := early_certificate y a b c d e gate53 gate55 gate57 }⟩

/-- Source57 fifth7 fixes its actual cut5 to one and actual59 cut5 to one.
The same sixth9 then forces the latter cut to zero through two depth6 edges. -/
theorem caps_phase57_seven_four_seven_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 6=[8,9,7,4,7,9]) : False := by
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))
  have hw6 : 6≤width := prefix_width _ width 6 ports57.1
    (by simpa only [List.length_cons,List.length_nil] using congrArg List.length entry)
  have five : (rows.getD (base+57) []).take 5=[8,9,7,4,7] := by
    simpa only [List.take_take] using congrArg (List.take 5) entry
  obtain ⟨A,B,C,D,E,p⟩ :=
    Terminal57SevenFourSmallFifth.caps_phase57_seven_four_small_fifth_profile
      width rows hc base hb 5 five
  have current := seven_ports 7 A.val C.val D.val E.val _ _ _ _ p.selected rfl
  have one57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 :=
    p.acut.symm.trans current.1
  have one59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 :=
    p.ccut.symm.trans current.2
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+58) []).take 6=
    (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
  rw [entry] at out57
  have q58 : (rows.getD (base+58) []).take 6=late58 a := out57
  have value57 : (rows.getD (base+57) []).getD 5 0=9 :=
    take_value _ [8,9,7,4,7,9] 6 5 (by decide) entry
  have index57 : 5<(rows.getD (base+57) []).length := by
    rw [ports57.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have link57 := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 5 index57
  rw [value57,←acut] at link57
  have gate57 : (9+a.val)/10=1 := link57.symm.trans one57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+59) []).take 6=
    (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
  rw [q58] at out58
  have q59 : (rows.getD (base+59) []).take 6=late59 a b := out58
  have literal59 : (rows.getD (base+59) []).take 6=[15,16,14,13,14,5+b.val] :=
    q59.trans (late_rows a b gate57).2
  have value59 : (rows.getD (base+59) []).getD 5 0=5+b.val :=
    take_value _ [15,16,14,13,14,5+b.val] 6 5 (by decide) literal59
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide)))
  have index59 : 5<(rows.getD (base+59) []).length := by
    rw [ports59.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have link59 := highCarryAt_eq (rows.getD (base+59) []) (scalarCarry (base+59)) 5 index59
  rw [value59] at link59
  have zero59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 :=
    link59.trans (late_cut_zero b.val _ (Nat.le_of_lt_succ b.isLt) (ports59.2.2.2.2.1 6))
  exact (by decide : (1 : Nat)≠0) (one59.symm.trans zero59)

theorem caps_phase56_six_twelve_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12)
    (hsix : (rows.getD (base+53) []).getD 5 0=6) : False := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,f,g,h,k,p⟩ :=
    Terminal57SevenFourSmallFifth.caps_phase56_six_twelve_odd_future
      width rows hc base hb h56 h12
  have hx : x.val=6 := p.prior.xval.trans hsix
  have selected := source_six_data x.val a.val c.val d.val Z.val p.selection hx
  have entry : (rows.getD (base+53) []).take 6=[12,10,5,6,6,6] := by
    simpa only [hx] using p.prior.q53
  have h53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0 :=
    p.prior.acut.symm.trans selected.1
  have h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1 :=
    p.prior.ccut.symm.trans selected.2.1
  have ports := seven_ports Z.val e.val g.val h.val k.val _ _ _ _ p.future.selected selected.2.2
  have h57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 :=
    p.future.acut.symm.trans ports.1
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) p.width_eight
  obtain ⟨y,A,B,C,D,E,early⟩ :=
    caps_phase53_six_low_nine_future width rows hc base hb hw7 entry h53 h55 h57
  rcases early.selected with ⟨_,_,_,_,_,_,_,literal57⟩
  exact caps_phase57_seven_four_seven_nine_excluded width rows hc base hb
    (early.q57.trans literal57)

structure UniqueProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x U V W Z : Fin 19) (a b c d e f g h k : Fin 2) : Prop where
  prior : Terminal56SixTwelveFiveLowClosed.RemainingProfile
    width rows base x U V W Z a b c d e f g h k
  selected : x.val=5 ∧ a.val=1 ∧ Z.val=5

/-- The separate low-cut closure and this sixth6 closure retain the full
original history while selecting the unique source53 sixth/carry pair. -/
theorem caps_phase56_six_twelve_unique_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    ∃ x U V W Z : Fin 19, ∃ a b c d e f g h k : Fin 2,
      UniqueProfile width rows base x U V W Z a b c d e f g h k := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,f,g,h,k,p⟩ :=
    Terminal56SixTwelveFiveLowClosed.caps_phase56_six_twelve_remaining_profile
      width rows hc base hb h56 h12
  have selected : x.val=5 ∧ a.val=1 ∧ Z.val=5 := by
    rcases p.selected with ⟨hx,ha,hZ⟩ | ⟨hx,_,_⟩
    · exact ⟨hx,ha,hZ⟩
    · exact False.elim (caps_phase56_six_twelve_six_excluded width rows hc base hb
        h56 h12 (p.prior.prior.xval.symm.trans hx))
  exact ⟨x,U,V,W,Z,a,b,c,d,e,f,g,h,k,{ prior := p, selected := selected }⟩

theorem caps_phase56_six_twelve_unique_sources
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    (rows.getD (base+53) []).getD 5 0=5 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1 ∧
    (rows.getD (base+57) []).getD 4 0=5 := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,f,g,h,k,p⟩ :=
    caps_phase56_six_twelve_unique_profile width rows hc base hb h56 h12
  exact ⟨p.prior.prior.prior.xval.symm.trans p.selected.1,
    p.prior.prior.prior.acut.symm.trans p.selected.2.1,
    p.prior.prior.prior.zval.symm.trans p.selected.2.2⟩

#print axioms caps_phase53_six_low_nine_future
#print axioms caps_phase57_seven_four_seven_nine_excluded
#print axioms caps_phase56_six_twelve_six_excluded
#print axioms caps_phase56_six_twelve_unique_profile
#print axioms caps_phase56_six_twelve_unique_sources

end W20ScalarT240.Terminal56SixTwelveSixClosed
