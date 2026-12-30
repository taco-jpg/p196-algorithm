import P196.W20ScalarT240.Terminal56SixFifthSixClosedAlgebra
import P196.W20ScalarT240.Terminal53IncomingBoundsActual
import P196.W20ScalarT240.Terminal53RemainingReturnActual
import P196.W20ScalarT240.Terminal56SixSixthActual
import P196.W20ScalarT240.Terminal56SixFifteenThreeClosedActual

namespace W20ScalarT240.Terminal56SixFifthSixClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal53Low58Incoming Terminal53IncomingBounds
open Terminal56SixFifteenThreeClosed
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

private theorem extend_three (q : List Nat) (h : 6≤q.length) :
    q.take 6=q.take 3 ++ [q.getD 3 0,q.getD 4 0,q.getD 5 0] := by
  have h3 : 3<q.length := Nat.lt_of_lt_of_le (by decide : 3<6) h
  have h4 : 4<q.length := Nat.lt_of_lt_of_le (by decide : 4<6) h
  have h5 : 5<q.length := Nat.lt_of_lt_of_le (by decide : 5<6) h
  rw [take_succ_getD q 5 h5,take_succ_getD q 4 h4,take_succ_getD q 3 h3]
  simp only [List.append_assoc,List.singleton_append]
  rfl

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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem shifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t≠1)
    (i : Nat) (hi0 : 0<i) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) (i-1) := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,Nat.one_ne_zero,show i≠0 by omega,↓reduceIte] at hr
  exact ht.symm.trans hr

theorem six_values_impossible (x : Nat)
    (values : x∈[3,4,8,12,13,17]) (upper : x≤1) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

private theorem four_to_three (x : Nat) (values : x∈[6,7,12,16])
    (not_six : x≠6) : x∈[7,12,16] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
  rcases values with h | h | h | h
  · exact False.elim (not_six h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem source55_fifth_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (h55 : (rows.getD (base+55) []).take 4=[7,6,3,5])
    (hcut : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0)
    (h6 : (rows.getD (base+56) []).getD 4 0=6) :
    (rows.getD (base+55) []).take 5=[7,6,3,5,3] ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0 := by
  have ports := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  have index : 4<(rows.getD (base+55) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  let u : Fin 19 := ⟨(rows.getD (base+55) []).getD 4 0,
    Nat.lt_succ_of_le (getD_bound _ 4 ports.2.2.1)⟩
  have q55 : (rows.getD (base+55) []).take 5=[7,6,3,5,u.val] := by
    calc
      _ = (rows.getD (base+55) []).take 4 ++ [u.val] :=
        take_succ_getD _ 4 index
      _ = [7,6,3,5,u.val] :=
        congrArg (fun q : List Nat => q ++ [u.val]) h55
  obtain ⟨f,fcut,out⟩ := actual_forward width rows hc base hb
    55 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+56) []).take 5=
    (step 55 ((rows.getD (base+55) []).take 5) f.val).take 5 at out
  rw [q55] at out
  have image := take_value _ ((step 55 [7,6,3,5,u.val] f.val).take 5)
    5 4 (by decide) out
  have image6 : u.val%10+(u.val+f.val)%10=6 := image.symm.trans h6
  have link : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=
      (u.val+f.val)/10 := by
    simpa only [←fcut] using
      (highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 4 index)
  obtain ⟨hu,hf⟩ := fifth_six_source u.val f.val
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ f.isLt) (link.symm.trans hcut) image6
  refine ⟨?_,fcut.symm.trans hf⟩
  simpa only [hu] using q55

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  history : Terminal53RemainingReturn.GlobalProfile rows base
  incoming52 : ∃ s t u v w z : Fin 19, ∃ f : Fin 2,
    Terminal53IncomingBounds.ExtendedProfile rows base s t u v w z f
  width_seven : 7≤width
  q53 : (rows.getD (base+53) []).take 6=[12,10,5,6,4,9]
  q54 : (rows.getD (base+54) []).take 6=[5,1,11,12,9,9]
  q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,3,0]
  cut53three : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=0
  cut53four : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=0
  cut53five : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5=1
  cut53six : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1
  cut54five : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5=1
  cut54six : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=1
  cut54four : ∃ b4 : Fin 2,
    b4.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4 ∧
    (step 54 ((rows.getD (base+54) []).take 4) b4.val).take 4=[7,6,3,5]

theorem caps_phase55_three_five_three_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h55 : (rows.getD (base+55) []).take 5=[7,6,3,5,3]) :
    IncomingProfile width rows base := by
  have history := Terminal53RemainingReturn.caps_phase53_all_return_profile
    width rows hc base hb
  obtain ⟨i,entry53,cut53three⟩ := source_entry rows base history h56
  obtain ⟨s,t,u,v,w,z,f,p52⟩ := Terminal53IncomingBounds.caps_phase52_incoming53_extended_profile
    width rows hc base hb hw7
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤7) hw7
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤7) hw7
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have hlen6 : 6≤(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact hw6
  let k : Fin 19 := ⟨(rows.getD (base+53) []).getD 3 0,
    Nat.lt_succ_of_le (getD_bound _ 3 ports53.2.2.1)⟩
  let p : Fin 19 := ⟨(rows.getD (base+53) []).getD 4 0,
    Nat.lt_succ_of_le (getD_bound _ 4 ports53.2.2.1)⟩
  let x : Fin 19 := ⟨(rows.getD (base+53) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports53.2.2.1)⟩
  let a : Fin 2 := ⟨highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4,
    Nat.lt_succ_of_le (ports53.2.2.2.2.1 4)⟩
  let b : Fin 2 := ⟨highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5,
    Nat.lt_succ_of_le (ports53.2.2.2.2.1 5)⟩
  have acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4 := rfl
  have bcut : b.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5 := rfl
  have q53 : (rows.getD (base+53) []).take 6=source53 i ++ [k.val,p.val,x.val] := by
    simpa only [entry53] using (extend_three (rows.getD (base+53) []) hlen6)
  obtain ⟨c,ccut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 6 (by decide) hw6 6 (by decide)
  have q54 : (rows.getD (base+54) []).take 6=row54 i k.val p.val x.val c.val := by
    change (rows.getD (base+54) []).take 6=
      (step 53 ((rows.getD (base+53) []).take 6) c.val).take 6 at out53
    rw [q53] at out53
    exact out53
  have i3 : 3<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 3<6) hlen6
  have i4 : 4<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 4<6) hlen6
  have i5 : 5<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 5<6) hlen6
  have link3 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
      (k.val+a.val)/10 := by
    simpa only [←acut] using
      (highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 3 i3)
  have link4 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=
      (p.val+b.val)/10 := by
    simpa only [←bcut] using
      (highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 4 i4)
  have link5 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5=
      (x.val+c.val)/10 := by
    simpa only [←ccut] using
      (highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 5 i5)
  have cut3 : (k.val+a.val)/10=firstCut i := link3.symm.trans cut53three
  have cut4 : (p.val+b.val)/10=a.val := (acut.trans link4).symm
  have cut5 : (x.val+c.val)/10=b.val := (bcut.trans link5).symm
  obtain ⟨a3,a3cut,out53three⟩ := actual_forward width rows hc base hb
    53 (by decide) 3 (by decide) hw3 3 (by decide)
  have q54three : (rows.getD (base+54) []).take 3=source54 i := by
    change (rows.getD (base+54) []).take 3=
      (step 53 ((rows.getD (base+53) []).take 3) a3.val).take 3 at out53three
    rw [entry53,a3cut.trans cut53three] at out53three
    exact out53three.trans (entry_image i)
  have facts54 := phase_facts base 54 hb (by decide)
  have edge54raw := actual_edge width rows hc (base+54) facts54.1
  have edge54 : edgeB width (base+54) (rows.getD (base+54) [])
      (rows.getD (base+55) [])=true := by
    simpa only [facts54.2.1] using edge54raw
  have ports54 := edge_ports width (base+54) _ _ edge54
  have j3 : 3<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<7) hw7
  have j4 : 4<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<7) hw7
  have j5 : 5<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7
  let V : Fin 19 := ⟨(rows.getD (base+54) []).getD 3 0,
    Nat.lt_succ_of_le (getD_bound _ 3 ports54.2.2.1)⟩
  let Z : Fin 19 := ⟨third54 i,Nat.lt_succ_of_le (third54_bound i)⟩
  have q54four : (rows.getD (base+54) []).take 4=
      [5,second54 i,Z.val,V.val] := by
    calc
      _ = (rows.getD (base+54) []).take 3 ++ [V.val] :=
        take_succ_getD _ 3 j3
      _ = [5,second54 i,Z.val,V.val] :=
        congrArg (fun q : List Nat => q ++ [V.val]) q54three
  have q55four : (rows.getD (base+55) []).take 4=[7,6,3,5] := by
    simpa only [List.take_take] using congrArg (List.take 4) h55
  obtain ⟨b4,b4cut,out54four⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw4 4 (by decide)
  have image54four : (step 54 [5,second54 i,Z.val,V.val] b4.val).take 4=
      [7,6,3,5] := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b4.val).take 4 at out54four
    rw [q54four] at out54four
    exact out54four.symm.trans q55four
  have fourth54 : (rows.getD (base+54) []).getD 3 0=3 ∨
      (rows.getD (base+54) []).getD 3 0=12 :=
    Terminal56SixFifthThree.source_fourth (second54 i) Z V b4
      (second54_values i) image54four
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5,
    Nat.lt_succ_of_le (ports54.2.2.2.2.1 5)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5 := rfl
  have low4 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 4=
      ((rows.getD (base+54) []).getD 3 0+
        lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 3)/10 :=
    (column_equations (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) (scalarCarry (base+54)) 3 j3).1
  have high4 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=
      ((rows.getD (base+54) []).getD 4 0+e.val)/10 := by
    simpa only [←ecut] using
      (highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 4 j4)
  have value55 : (rows.getD (base+55) []).getD 4 0=3 :=
    take_value _ [7,6,3,5,3] 5 4 (by decide) h55
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have linked4 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    4 (by decide) (Nat.lt_of_lt_of_le (by decide : 4<6) hw6)
  rw [value55,lowDigitAt_eq _ _ 4 j4,highDigitAt_eq _ _ 3 j3,low4,high4] at linked4
  have small54 := three_reflection
    ((rows.getD (base+54) []).getD 3 0) ((rows.getD (base+54) []).getD 4 0)
    (lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 3)
    e.val fourth54 (getD_bound _ 4 ports54.2.2.1)
    (ports54.2.2.2.1 3) (Nat.le_of_lt_succ e.isLt) linked4.symm
  have fourthScalar : (row54 i k.val p.val x.val c.val).getD 3 0=3 ∨
      (row54 i k.val p.val x.val c.val).getD 3 0=12 := by
    have value := take_value _ (row54 i k.val p.val x.val c.val) 6 3 (by decide) q54
    simpa only [value] using fourth54
  have smallScalar : (row54 i k.val p.val x.val c.val).getD 4 0=0 ∨
      ((row54 i k.val p.val x.val c.val).getD 3 0=12 ∧
        (row54 i k.val p.val x.val c.val).getD 4 0=9 ∧ e.val=1) := by
    have v3 := take_value _ (row54 i k.val p.val x.val c.val) 6 3 (by decide) q54
    have v4 := take_value _ (row54 i k.val p.val x.val c.val) 6 4 (by decide) q54
    simpa only [v3,v4] using small54
  have lower : i.val=0 → 2≤k.val := by
    intro hi
    have ieq : i=(0 : Fin 3) := Fin.ext hi
    have five53 : (rows.getD (base+53) []).take 3=[12,10,5] := by
      simpa only [ieq] using entry53
    exact Terminal53IncomingBounds.caps_phase53_five_fourth_lower
      width rows hc base hb five53
  have upper : i.val=1 → k.val≤14 := by
    intro hi
    have ieq : i=(1 : Fin 3) := Fin.ext hi
    have ten53 : (rows.getD (base+53) []).take 3=[12,14,10] := by
      simpa only [ieq] using entry53
    exact Terminal53IncomingBounds.caps_phase53_ten_fourth_upper
      width rows hc base hb ten53
  have not_fifteen : i.val≠2 := by
    intro hi
    have ieq : i=(2 : Fin 3) := Fin.ext hi
    have fifteen53 : (rows.getD (base+53) []).take 3=[12,14,15] := by
      simpa only [ieq] using entry53
    exact Terminal53IncomingBounds.caps_phase53_fifteen_excluded
      width rows hc base hb fifteen53
  have fifth_lower : i.val=0 → k.val=6 → 2≤p.val := by
    intro hi hk
    have ieq : i=(0 : Fin 3) := Fin.ext hi
    have q53four : (rows.getD (base+53) []).take 4=[12,10,5,6] := by
      have cropped := congrArg (List.take 4) q53
      simpa only [List.take_take,ieq,hk] using cropped
    have wide4 : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 4=
        [12,10,5,6] := by
      have cropped : (rows.getD (base+53) []).take 4=
          (row53wide s.val t.val u.val v.val w.val z.val f.val).take 4 := by
        simpa only [List.take_take] using congrArg (List.take 4) p52.q53
      exact cropped.symm.trans q53four
    have bound := five_six_fifth_lower s.val t.val u.val v.val w.val z.val f.val
      p52.source (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
      (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
      (Nat.le_of_lt_succ f.isLt) wide4
    have value := take_value _ (row53wide s.val t.val u.val v.val w.val z.val f.val)
      6 4 (by decide) p52.q53
    change 2≤(rows.getD (base+53) []).getD 4 0
    rw [value]
    exact bound
  obtain ⟨hi,hk,hp,ha,hbOne,heOne⟩ := source53_selected i k.val p.val x.val
    a.val b.val c.val e.val (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    cut3 cut4 cut5 fourthScalar smallScalar lower upper not_fifteen fifth_lower
  have ieq : i=(0 : Fin 3) := Fin.ext hi
  have q53five : (rows.getD (base+53) []).take 5=[12,10,5,6,4] := by
    have cropped := congrArg (List.take 5) q53
    simpa only [List.take_take,ieq,hk,hp] using cropped
  have wide5 : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
      [12,10,5,6,4] := by
    have cropped : (rows.getD (base+53) []).take 5=
        (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5 := by
      simpa only [List.take_take] using congrArg (List.take 5) p52.q53
    exact cropped.symm.trans q53five
  have upper53 : x.val≤11 := by
    have bound := five_six_four_sixth_upper s.val t.val u.val v.val w.val z.val f.val
      p52.source (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
      (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
      (Nat.le_of_lt_succ f.isLt) wide5
    have value := take_value _ (row53wide s.val t.val u.val v.val w.val z.val f.val)
      6 5 (by decide) p52.q53
    change (rows.getD (base+53) []).getD 5 0≤11
    rw [value]
    exact bound
  obtain ⟨d,dcut,out54six⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw6 6 (by decide)
  have sixth54 : (rows.getD (base+54) []).getD 5 0=
      x.val%10+(x.val+c.val)%10 := by
    calc
      _ = (row54 i k.val p.val x.val c.val).getD 5 0 :=
        take_value _ (row54 i k.val p.val x.val c.val) 6 5 (by decide) q54
      _ = (row54 0 6 4 x.val c.val).getD 5 0 := by rw [ieq,hk,hp]
      _ = x.val%10+(x.val+c.val)%10 := by rfl
  have high5 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5=
      ((rows.getD (base+54) []).getD 5 0+d.val)/10 := by
    simpa only [←dcut] using
      (highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 5 j5)
  have cut54 : (x.val%10+(x.val+c.val)%10+d.val)/10=1 := by
    have linked := (ecut.trans high5).symm.trans heOne
    simpa only [sixth54] using linked
  obtain ⟨hx,hcOne,hdOne⟩ := sixth_gate x.val c.val d.val upper53
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
    (cut5.trans hbOne) cut54
  have fixed53 : (rows.getD (base+53) []).take 6=[12,10,5,6,4,9] := by
    simpa only [ieq,hk,hp,hx] using q53
  have fixed54 : (rows.getD (base+54) []).take 6=[5,1,11,12,9,9] := by
    calc
      _ = row54 i k.val p.val x.val c.val := q54
      _ = row54 0 6 4 9 1 := by rw [ieq,hk,hp,hx,hcOne]
      _ = [5,1,11,12,9,9] := row54_nine
  have fixed55 : (rows.getD (base+55) []).take 6=[7,6,3,5,3,0] := by
    change (rows.getD (base+55) []).take 6=
      (step 54 ((rows.getD (base+54) []).take 6) d.val).take 6 at out54six
    calc
      _ = (step 54 ((rows.getD (base+54) []).take 6) d.val).take 6 := out54six
      _ = (step 54 [5,1,11,12,9,9] 1).take 6 := by rw [fixed54,hdOne]
      _ = [7,6,3,5,3,0] := row55_zero
  exact {
    history := history
    incoming52 := ⟨s,t,u,v,w,z,f,p52⟩
    width_seven := hw7
    q53 := fixed53
    q54 := fixed54
    q55 := fixed55
    cut53three := by simpa only [ieq] using cut53three
    cut53four := acut.symm.trans ha
    cut53five := bcut.symm.trans hbOne
    cut53six := ccut.symm.trans hcOne
    cut54five := ecut.symm.trans heOne
    cut54six := dcut.symm.trans hdOne
    cut54four := ⟨b4,b4cut,by simpa only [q54four] using image54four⟩ }

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2,
    Terminal56SixSixth.ActualProfile rows base i y z g A B C D
  incoming : IncomingProfile width rows base
  q55five : (rows.getD (base+55) []).take 5=[7,6,3,5,3]
  cut55five : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0
  cut55six : ∃ g : Fin 2,
    g.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6 ∧
    (rows.getD (base+56) []).take 6=(step 55 [7,6,3,5,3,0] g.val).take 6
  sixth56_upper : (rows.getD (base+56) []).getD 5 0≤1

theorem caps_phase56_six_fifth_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h6 : (rows.getD (base+56) []).getD 4 0=6) :
    ActualProfile width rows base := by
  have prior := Terminal56SixSixth.caps_phase56_six_sixth_profile
    width rows hc base hb h56 (Or.inl h6)
  have hw7 := Terminal56SixSixth.caps_phase56_six_sixth_width_seven
    width rows hc base hb h56 (Or.inl h6)
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  have source55 := Terminal56SixIncoming.caps_phase56_six_source55
    width rows hc base hb h56
  obtain ⟨q55five,cut55five⟩ := source55_fifth_three width rows hc base hb hw5
    source55.1 source55.2.2 h6
  have incoming := caps_phase55_three_five_three_incoming
    width rows hc base hb hw7 h56 q55five
  obtain ⟨g,gcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+56) []).take 6=
    (step 55 ((rows.getD (base+55) []).take 6) g.val).take 6 at out55
  rw [incoming.q55] at out55
  have value := take_value _ ((step 55 [7,6,3,5,3,0] g.val).take 6)
    6 5 (by decide) out55
  have upper : (rows.getD (base+56) []).getD 5 0≤1 := by
    rw [value]
    exact row56_small g.val (Nat.le_of_lt_succ g.isLt)
  exact {
    prior := prior
    incoming := incoming
    q55five := q55five
    cut55five := cut55five
    cut55six := ⟨g,gcut,out55⟩
    sixth56_upper := upper }

theorem caps_phase56_six_fifth_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h6 : (rows.getD (base+56) []).getD 4 0=6) : False := by
  have p := caps_phase56_six_fifth_six_profile width rows hc base hb h56 h6
  obtain ⟨i,y,z,g,A,B,C,D,q⟩ := p.prior
  have values := Terminal56SixSixth.profile_values y.val
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5)
    A.val _ q.scalar
  have upper : y.val≤1 := by
    simpa only [q.yval] using p.sixth56_upper
  exact six_values_impossible y.val values upper

theorem caps_phase56_six_three_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0∈[7,12,16] := by
  have values := Terminal56SixFifteenThreeClosed.caps_phase56_six_four_fifths
    width rows hc base hb h56
  apply four_to_three _ values
  intro h6
  exact caps_phase56_six_fifth_six_excluded width rows hc base hb h56 h6

#print axioms six_values_impossible
#print axioms caps_phase55_three_five_three_incoming
#print axioms caps_phase56_six_fifth_six_profile
#print axioms caps_phase56_six_fifth_six_excluded
#print axioms caps_phase56_six_three_fifths
end W20ScalarT240.Terminal56SixFifthSixClosed
