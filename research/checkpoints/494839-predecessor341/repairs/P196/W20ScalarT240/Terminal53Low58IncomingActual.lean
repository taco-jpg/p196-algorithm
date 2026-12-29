import P196.W20ScalarT240.Terminal53Low58IncomingAlgebra
import P196.W20ScalarT240.Terminal55ThreeFiveSevenFourteenActual
import P196.W20ScalarT240.Terminal53RemainingReturnActual

namespace W20ScalarT240.Terminal53Low58Incoming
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem prefix_width (q p : List Nat) (width n : Nat)
    (hq : q.length=width) (hp : q.take n=p) (hn : p.length=n) : n≤width := by
  have h := congrArg List.length hp
  rw [List.length_take,hq,hn] at h
  omega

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

private theorem unshifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=0) (ha : advance t≠1)
    (i : Nat) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,↓reduceIte] at hr
  exact ht.symm.trans hr

private theorem extend_three (q : List Nat) (h : 6≤q.length) :
    q.take 6=q.take 3 ++ [q.getD 3 0,q.getD 4 0,q.getD 5 0] := by
  have h3 : 3<q.length := Nat.lt_of_lt_of_le (by decide : 3<6) h
  have h4 : 4<q.length := Nat.lt_of_lt_of_le (by decide : 4<6) h
  have h5 : 5<q.length := Nat.lt_of_lt_of_le (by decide : 5<6) h
  rw [take_succ_getD q 5 h5,take_succ_getD q 4 h4,take_succ_getD q 3 h3]
  simp only [List.append_assoc,List.singleton_append]
  rfl

/-- This is a structural projection of the complete accepted53 source split.
The established finite Result is consumed without evaluating it again. -/
private theorem source_entry
    (rows : List (List Nat)) (base : Nat)
    (history : Terminal53RemainingReturn.GlobalProfile rows base)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ∃ i : Fin 3,
      (rows.getD (base+53) []).take 3=source53 i ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=firstCut i := by
  rcases history.source with ⟨j,A,B,C,D,p⟩ | ⟨B,D,p⟩ |
    ⟨w,A,B,C,D,p⟩ | ⟨w,A,B,C,D,p⟩
  · rcases p.scalar with ⟨_,_,_,out⟩ | ⟨hj,ha,_,_⟩
    · have bad : [14,12,6]=[14,12,15] := h56.symm.trans (p.q56.trans out)
      cases bad
    · have jeq : j=(1 : Fin 5) := Fin.ext hj
      subst j
      refine ⟨1,?_,?_⟩
      · exact p.q53
      · exact p.acut.symm.trans ha
  · exact ⟨0,p.q53,p.cut53⟩
  · have bad : [14,12,6]=[14,12,15] := h56.symm.trans p.triple56
    cases bad
  · refine ⟨2,?_,p.cut53⟩
    have cropped := congrArg (List.take 3) p.q53
    simpa only [List.take_take] using cropped

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 3) (k p x v : Fin 19) (a b c d : Fin 2) : Prop where
  history : Terminal53RemainingReturn.GlobalProfile rows base
  incoming54 : Terminal55ThreeFiveSevenFourteen.IncomingProfile rows base
  kval : k.val=(rows.getD (base+53) []).getD 3 0
  pval : p.val=(rows.getD (base+53) []).getD 4 0
  xval : x.val=(rows.getD (base+53) []).getD 5 0
  vval : v.val=(rows.getD (base+54) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5
  ccut : c.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6
  dcut : d.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4
  cut53three : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
    firstCut i
  low53three : lowCarryAt (rows.getD (base+53) [])
    (leftLow (base+53) (cut (base+53))) 3=lowThree i
  low53five : lowCarryAt (rows.getD (base+53) [])
    (leftLow (base+53) (cut (base+53))) 5=a.val
  q53 : (rows.getD (base+53) []).take 6=source53 i ++ [k.val,p.val,x.val]
  q54 : (rows.getD (base+54) []).take 6=source54 i ++ [v.val,4,9]
  image54 : (step 54 [5,second54 i,third54 i,v.val] d.val).take 4=[7,6,3,5]
  fourth : FourthPorts i.val k.val a.val
    (lowCarryAt (rows.getD (base+53) []) (leftLow (base+53) (cut (base+53))) 4)
    v.val
  fifth : b.val=
      lowCarryAt (rows.getD (base+53) []) (leftLow (base+53) (cut (base+53))) 4 ∧
    p.val=2-
      lowCarryAt (rows.getD (base+53) []) (leftLow (base+53) (cut (base+53))) 4+
      10*a.val
  sixth : SixthPorts
    (lowCarryAt (rows.getD (base+53) []) (leftLow (base+53) (cut (base+53))) 4)
    a.val x.val c.val
  scalar : Selection i.val k.val p.val x.val a.val b.val c.val v.val

/-- The original53 histories and the SAME54 saturation determine nine
correlated incoming prefixes. All new suffix cuts refer to these actual rows. -/
theorem caps_phase53_low58_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,14]) :
    ∃ i : Fin 3, ∃ k p x v : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base i k p x v a b c d := by
  have incoming := Terminal55ThreeFiveSevenFourteen.caps_phase55_three_five_seven_fourteen_incoming width rows hc base hb h55
  have history := Terminal53RemainingReturn.caps_phase53_all_return_profile
    width rows hc base hb
  obtain ⟨i,q53,cut53⟩ := source_entry rows base history h56
  have edge53 := actual_edge width rows hc (base+53)
    (phase_lt base 53 hb (by decide))
  have edge54 := actual_edge width rows hc (base+54)
    (phase_lt base 54 hb (by decide))
  rw [(phase_facts base 53 hb (by decide)).2.1] at edge53
  rw [(phase_facts base 54 hb (by decide)).2.1] at edge54
  have ports53 := edge_ports width (base+53) _ _ edge53
  have ports54 := edge_ports width (base+54) _ _ edge54
  have hw6 := prefix_width _ _ width 6 ports54.2.1 h55 (by rfl)
  have len53 : 6≤(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact hw6
  have len54 : 6≤(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact hw6
  have hi3 : 3<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 3<6) len53
  have hi4 : 4<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 4<6) len53
  have hi5 : 5<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 5<6) len53
  have hi54 : 3<(rows.getD (base+54) []).length :=
    Nat.lt_of_lt_of_le (by decide : 3<6) len54
  let k : Fin 19 := ⟨(rows.getD (base+53) []).getD 3 0,
    Nat.lt_succ_of_le (getD_bound _ 3 ports53.2.2.1)⟩
  let p : Fin 19 := ⟨(rows.getD (base+53) []).getD 4 0,
    Nat.lt_succ_of_le (getD_bound _ 4 ports53.2.2.1)⟩
  let x : Fin 19 := ⟨(rows.getD (base+53) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports53.2.2.1)⟩
  let v : Fin 19 := ⟨(rows.getD (base+54) []).getD 3 0,
    Nat.lt_succ_of_le (getD_bound _ 3 ports54.2.2.1)⟩
  let a : Fin 2 := ⟨highCarryAt (rows.getD (base+53) [])
    (scalarCarry (base+53)) 4,Nat.lt_succ_of_le (ports53.2.2.2.2.1 4)⟩
  let b : Fin 2 := ⟨highCarryAt (rows.getD (base+53) [])
    (scalarCarry (base+53)) 5,Nat.lt_succ_of_le (ports53.2.2.2.2.1 5)⟩
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+53) [])
    (scalarCarry (base+53)) 6,Nat.lt_succ_of_le (ports53.2.2.2.2.1 6)⟩
  let L := lowCarryAt (rows.getD (base+53) [])
    (leftLow (base+53) (cut (base+53))) 4
  obtain ⟨inlet3,cut3,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 3 (by decide)
    (Nat.le_trans (by decide : 3≤6) hw6) 3 (by decide)
  have q54 : (rows.getD (base+54) []).take 3=source54 i := by
    change (rows.getD (base+54) []).take 3=
      (step 53 ((rows.getD (base+53) []).take 3) inlet3.val).take 3 at out53
    rw [q53,cut3,cut53] at out53
    exact out53.trans (entry_image i)
  have q54four : (rows.getD (base+54) []).take 4=
      [5,second54 i,third54 i,v.val] := by
    simpa only [q54,source54,v] using
      take_succ_getD (rows.getD (base+54) []) 3 hi54
  have q55four : (rows.getD (base+55) []).take 4=[7,6,3,5] := by
    simpa only [List.take_take] using congrArg (List.take 4) h55
  obtain ⟨d,dcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide)
    (Nat.le_trans (by decide : 4≤6) hw6) 4 (by decide)
  have image54 :
      (step 54 [5,second54 i,third54 i,v.val] d.val).take 4=[7,6,3,5] := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) d.val).take 4 at out54
    rw [q54four] at out54
    exact out54.symm.trans q55four
  have vchoices := Terminal56SixFifthThree.source_fourth (second54 i)
    (⟨third54 i,Nat.lt_succ_of_le (third54_bound i)⟩ : Fin 19)
    v d (second54_values i) image54
  have low3 : lowCarryAt (rows.getD (base+53) [])
      (leftLow (base+53) (cut (base+53))) 3=lowThree i := by
    rw [lowCarryAt,q53]
    exact entry_low i _ (leftLow_le_one _ _)
  have low4 : L=(k.val+lowThree i)/10 := by
    have h := lowCarryAt_succ (rows.getD (base+53) [])
      (leftLow (base+53) (cut (base+53))) 3 hi3
    rw [low3] at h
    exact h
  have high3 := highCarryAt_eq (rows.getD (base+53) [])
    (scalarCarry (base+53)) 3 hi3
  change highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
    (k.val+a.val)/10 at high3
  have clock53 : clock (base+53)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance53 : advance (base+53)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have cell4 := unshifted_cell width (base+53) _ _ edge53 clock53 advance53 3
    (Nat.lt_of_lt_of_le (by decide : 3<6) hw6)
  rw [lowDigitAt_eq _ _ 3 hi3,highDigitAt_eq _ _ 3 hi3,low3] at cell4
  change v.val=(k.val+lowThree i)%10+(k.val+a.val)%10 at cell4
  have fifteen : i.val=2 → ((k.val=1 ∧ a.val=0) ∨ (k.val=5 ∧ a.val=1)) := by
    intro hi
    have ieq : i=(2 : Fin 3) := Fin.ext hi
    have entry : (rows.getD (base+53) []).take 3=[12,14,15] := by
      simpa only [ieq] using q53
    have selected := Terminal53FifteenReturn.caps_phase53_fifteen_selected
      width rows hc base hb entry
    exact selected.1
  have first := fourth_ports i k.val a.val L v.val
    (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ a.isLt)
    (high3.symm.trans cut53) low4 cell4 vchoices fifteen
  have high4 := highCarryAt_eq (rows.getD (base+53) [])
    (scalarCarry (base+53)) 4 hi4
  change a.val=(p.val+b.val)/10 at high4
  have cell5 := unshifted_cell width (base+53) _ _ edge53 clock53 advance53 4
    (Nat.lt_of_lt_of_le (by decide : 4<6) hw6)
  rw [incoming.fifth54,lowDigitAt_eq _ _ 4 hi4,highDigitAt_eq _ _ 4 hi4] at cell5
  change 4=(p.val+L)%10+(p.val+b.val)%10 at cell5
  have middle := fifth_inverse p.val L b.val a.val
    (Nat.le_of_lt_succ p.isLt) (ports53.2.2.2.1 4)
    (Nat.le_of_lt_succ b.isLt) cell5.symm high4.symm
  have low5 : lowCarryAt (rows.getD (base+53) [])
      (leftLow (base+53) (cut (base+53))) 5=a.val := by
    have h := lowCarryAt_succ (rows.getD (base+53) [])
      (leftLow (base+53) (cut (base+53))) 4 hi4
    change lowCarryAt (rows.getD (base+53) [])
      (leftLow (base+53) (cut (base+53))) 5=(p.val+L)/10 at h
    rw [←middle.1] at h
    exact h.trans high4.symm
  have high5 := highCarryAt_eq (rows.getD (base+53) [])
    (scalarCarry (base+53)) 5 hi5
  change b.val=(x.val+c.val)/10 at high5
  have cell6 := unshifted_cell width (base+53) _ _ edge53 clock53 advance53 5
    (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
  rw [incoming.sixth54,lowDigitAt_eq _ _ 5 hi5,highDigitAt_eq _ _ 5 hi5,low5] at cell6
  change 9=(x.val+a.val)%10+(x.val+c.val)%10 at cell6
  have last := sixth_inverse x.val L a.val c.val
    (Nat.le_of_lt_succ x.isLt) (ports53.2.2.2.1 4)
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt)
    cell6.symm (high5.symm.trans middle.1)
  have scalar := assemble i.val k.val p.val x.val a.val b.val c.val L v.val
    first middle last
  have q53six : (rows.getD (base+53) []).take 6=
      source53 i ++ [k.val,p.val,x.val] := by
    simpa only [q53,k,p,x] using extend_three (rows.getD (base+53) []) len53
  have q54six : (rows.getD (base+54) []).take 6=
      source54 i ++ [v.val,4,9] := by
    simpa only [q54,v,incoming.fifth54,incoming.sixth54] using
      extend_three (rows.getD (base+54) []) len54
  exact ⟨i,k,p,x,v,a,b,c,d,{
    history := history
    incoming54 := incoming
    kval := rfl
    pval := rfl
    xval := rfl
    vval := rfl
    acut := rfl
    bcut := rfl
    ccut := rfl
    dcut := dcut
    cut53three := cut53
    low53three := low3
    low53five := low5
    q53 := q53six
    q54 := q54six
    image54 := image54
    fourth := first
    fifth := middle
    sixth := last
    scalar := scalar }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal55ThreeFiveSevenFourteen.OriginalProfile width rows base
  incoming53 : ∃ i : Fin 3, ∃ k p x v : Fin 19, ∃ a b c d : Fin 2,
    ActualProfile rows base i k p x v a b c d

theorem caps_phase56_six_fifteen_eight_incoming53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    OriginalProfile width rows base := by
  have prior := Terminal55ThreeFiveSevenFourteen.caps_phase56_six_fifteen_eight_incoming54 width rows hc base hb h56 h15 h8
  exact {
    prior := prior
    incoming53 := caps_phase53_low58_incoming_profile width rows hc base hb h56
      prior.incoming.q55 }

theorem caps_phase56_six_fifteen_eight_fifth_sixth53_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    (rows.getD (base+53) []).getD 4 0∈[1,2,11,12] ∧
      (rows.getD (base+53) []).getD 5 0∈[4,9,14] := by
  have whole := caps_phase56_six_fifteen_eight_incoming53 width rows hc base hb h56 h15 h8
  obtain ⟨i,k,p,x,v,a,b,c,d,h⟩ := whole.incoming53
  have values := fifth_sixth_values i.val k.val p.val x.val a.val b.val c.val v.val h.scalar
  simpa only [h.pval,h.xval] using values

#print axioms caps_phase53_low58_incoming_profile
#print axioms caps_phase56_six_fifteen_eight_incoming53
#print axioms caps_phase56_six_fifteen_eight_fifth_sixth53_values
end W20ScalarT240.Terminal53Low58Incoming
