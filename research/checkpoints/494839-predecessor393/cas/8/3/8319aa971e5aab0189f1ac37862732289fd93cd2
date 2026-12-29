import P196.W20ScalarT240.Terminal56SixTwelveSixteenSourceAlgebra
import P196.W20ScalarT240.Terminal56SixWidthSeven
import P196.W20ScalarT240.Terminal53IncomingBoundsActual
import P196.W20ScalarT240.Terminal53RemainingReturnActual
import P196.W20ScalarT240.Terminal49LowSixClosed

namespace W20ScalarT240.Terminal56SixTwelveSixteenSource
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal53Low58Incoming Terminal53IncomingBounds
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

private theorem extend_two (q : List Nat) (h : 5≤q.length) :
    q.take 5=q.take 3 ++ [q.getD 3 0,q.getD 4 0] := by
  have h3 : 3<q.length := Nat.lt_of_lt_of_le (by decide : 3<5) h
  have h4 : 4<q.length := Nat.lt_of_lt_of_le (by decide : 4<5) h
  rw [take_succ_getD q 4 h4,take_succ_getD q 3 h3]
  simp only [List.append_assoc,List.singleton_append] <;> rfl

private theorem source55_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (j : Fin 2)
    (h55 : (rows.getD (base+55) []).take 4=[7,6,3,5])
    (hcut : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0)
    (hvalue : (rows.getD (base+56) []).getD 4 0=12+4*j.val) :
    (rows.getD (base+55) []).take 5=[7,6,3,5,6+2*j.val] ∧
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
  have image6 : u.val%10+(u.val+f.val)%10=12+4*j.val := image.symm.trans hvalue
  have link : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=
      (u.val+f.val)/10 := by
    simpa only [←fcut] using
      (highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 4 index)
  obtain ⟨hu,hf⟩ := fifth_source j u.val f.val
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ f.isLt) (link.symm.trans hcut) image6
  refine ⟨?_,fcut.symm.trans hf⟩
  simpa only [hu] using q55

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 2) (i : Fin 3) (k p : Fin 19) (a b c : Fin 2) : Prop where
  prior : ∃ w x : Fin 19, ∃ d e A B : Fin 2,
    Terminal56SixIncoming.IncomingProfile rows base w x d e A B ∧
    x.val∈[6,7,12,15,16] ∧ x.val=12+4*j.val
  history : Terminal53RemainingReturn.GlobalProfile rows base
  history49 : ∃ u : Fin 2, ∃ x y : Fin 19, ∃ A B C D : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base u 1 x y A B C D
  incoming52 : ∃ s t u v w z : Fin 19, ∃ f : Fin 2,
    Terminal53IncomingBounds.ExtendedProfile rows base s t u v w z f
  width_seven : 7≤width
  pair52 : (rows.getD (base+52) []).take 2=[13,17]
  kval : k.val=(rows.getD (base+53) []).getD 3 0
  pval : p.val=(rows.getD (base+53) []).getD 4 0
  source53 : (rows.getD (base+53) []).take 3=Terminal53Low58Incoming.source53 i
  cut53three : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=firstCut i
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5
  ccut : c.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5
  link53three : (k.val+a.val)/10=firstCut i
  link53four : (p.val+b.val)/10=a.val
  link54four : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=
    ((rows.getD (base+54) []).getD 4 0+c.val)/10
  cut54four : ∃ d : Fin 2,
    d.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4 ∧
    (rows.getD (base+55) []).take 4=
      forwardPrefix 54 ((rows.getD (base+54) []).take 4) d.val 4
  cut55five : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0
  q53 : (rows.getD (base+53) []).take 5=Terminal53Low58Incoming.source53 i ++ [k.val,p.val]
  q54 : (rows.getD (base+54) []).take 5=row54five i k.val p.val b.val
  q55 : (rows.getD (base+55) []).take 5=row55five i k.val p.val b.val c.val
  q56 : (rows.getD (base+56) []).take 5=[14,12,6,10,12+4*j.val]
  selected : Selection j.val i.val k.val p.val a.val b.val
  literal_rows : Rows j.val ((rows.getD (base+53) []).take 5)
    ((rows.getD (base+54) []).take 5) ((rows.getD (base+55) []).take 5)


theorem caps_phase56_six_twelve_sixteen_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (j : Fin 2) (hvalue : (rows.getD (base+56) []).getD 4 0=12+4*j.val) :
    ∃ i : Fin 3, ∃ k p : Fin 19, ∃ a b c : Fin 2,
      ActualProfile width rows base j i k p a b c := by
  obtain ⟨w56,x56,d56,e56,A57,B55,prior,cover⟩ :=
    Terminal56SixFifthThree.caps_phase56_six_fifth_three_profile width rows hc base hb h56
  have xvalue : x56.val=12+4*j.val := prior.original.xval.trans hvalue
  have hw7 := Terminal56SixWidthSeven.caps_phase56_six_width_seven width rows hc base hb h56
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤7) hw7
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤7) hw7
  have hcut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 :=
    prior.bcut.symm.trans prior.bzero
  obtain ⟨fixed55,cut55five⟩ := source55_fifth width rows hc base hb hw5 j prior.q55 hcut55 hvalue
  have history := Terminal53RemainingReturn.caps_phase53_all_return_profile width rows hc base hb
  obtain ⟨u49,x49,y49,A49,B50,C51,D52,history49⟩ :=
    Terminal49LowSixClosed.caps_phase49_high51_profile width rows hc base hb
  obtain ⟨i,entry53,cut53three⟩ := source_entry rows base history h56
  obtain ⟨s,t,u,v,w,z,f,p52⟩ := Terminal53IncomingBounds.caps_phase52_incoming53_extended_profile
    width rows hc base hb hw7
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have hlen5 : 5≤(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact hw5
  let k : Fin 19 := ⟨(rows.getD (base+53) []).getD 3 0,
    Nat.lt_succ_of_le (getD_bound _ 3 ports53.2.2.1)⟩
  let p : Fin 19 := ⟨(rows.getD (base+53) []).getD 4 0,
    Nat.lt_succ_of_le (getD_bound _ 4 ports53.2.2.1)⟩
  let a : Fin 2 := ⟨highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4,
    Nat.lt_succ_of_le (ports53.2.2.2.2.1 4)⟩
  have acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4 := rfl
  have q53 : (rows.getD (base+53) []).take 5=source53 i ++ [k.val,p.val] := by
    simpa only [entry53] using (extend_two (rows.getD (base+53) []) hlen5)
  obtain ⟨b,bcut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 5 (by decide) hw5 5 (by decide)
  have q54 : (rows.getD (base+54) []).take 5=row54five i k.val p.val b.val := by
    change (rows.getD (base+54) []).take 5=
      (step 53 ((rows.getD (base+53) []).take 5) b.val).take 5 at out53
    rw [q53] at out53
    exact out53
  have i3 : 3<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 3<5) hlen5
  have i4 : 4<(rows.getD (base+53) []).length :=
    Nat.lt_of_lt_of_le (by decide : 4<5) hlen5
  have link3 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
      (k.val+a.val)/10 := by
    simpa only [←acut] using
      (highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 3 i3)
  have link4 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=
      (p.val+b.val)/10 := by
    simpa only [←bcut] using
      (highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 4 i4)
  have cut3 : (k.val+a.val)/10=firstCut i := link3.symm.trans cut53three
  have cut4 : (p.val+b.val)/10=a.val := (acut.trans link4).symm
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
  obtain ⟨b4,b4cut,out54four⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw4 4 (by decide)
  have image54four : (step 54 [5,second54 i,Z.val,V.val] b4.val).take 4=
      [7,6,3,5] := by
    have out := out54four
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b4.val).take 4 at out
    rw [q54four] at out
    exact out.symm.trans prior.q55
  have fourth54 : (rows.getD (base+54) []).getD 3 0=3 ∨
      (rows.getD (base+54) []).getD 3 0=12 :=
    Terminal56SixFifthThree.source_fourth (second54 i) Z V b4
      (second54_values i) image54four

  obtain ⟨c,ccut,out54five⟩ := actual_forward width rows hc base hb
    54 (by decide) 5 (by decide) hw5 5 (by decide)
  have q55 : (rows.getD (base+55) []).take 5=row55five i k.val p.val b.val c.val := by
    change (rows.getD (base+55) []).take 5=
      (step 54 ((rows.getD (base+54) []).take 5) c.val).take 5 at out54five
    rw [q54] at out54five
    exact out54five
  have low4 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 4=
      ((rows.getD (base+54) []).getD 3 0+
        lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 3)/10 :=
    (column_equations (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) (scalarCarry (base+54)) 3 j3).1
  have high4 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=
      ((rows.getD (base+54) []).getD 4 0+c.val)/10 := by
    simpa only [←ccut] using
      (highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 4 j4)
  have value55 : (rows.getD (base+55) []).getD 4 0=6+2*j.val :=
    take_value _ [7,6,3,5,6+2*j.val] 5 4 (by decide) fixed55
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have linked4 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    4 (by decide) (Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
  rw [value55,lowDigitAt_eq _ _ 4 j4,highDigitAt_eq _ _ 3 j3,low4,high4] at linked4
  have selected54 := reflected_source j
    ((rows.getD (base+54) []).getD 3 0) ((rows.getD (base+54) []).getD 4 0)
    (lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 3)
    c.val fourth54 (getD_bound _ 4 ports54.2.2.1)
    (ports54.2.2.2.1 3) (Nat.le_of_lt_succ c.isLt) linked4.symm
  have fourthScalar : (row54five i k.val p.val b.val).getD 3 0=3 ∨
      (row54five i k.val p.val b.val).getD 3 0=12 := by
    have value := take_value _ (row54five i k.val p.val b.val) 5 3 (by decide) q54
    simpa only [value] using fourth54
  have fifthScalar : (row54five i k.val p.val b.val).getD 4 0=3+2*j.val ∨
      (row54five i k.val p.val b.val).getD 4 0=12+2*j.val := by
    have value := take_value _ (row54five i k.val p.val b.val) 5 4 (by decide) q54
    simpa only [value] using selected54
  have lower : i.val=0 → 2≤k.val := by
    intro hi
    have ieq : i=(0 : Fin 3) := Fin.ext hi
    have five53 : (rows.getD (base+53) []).take 3=[12,10,5] := by
      simpa only [ieq] using entry53
    exact Terminal53IncomingBounds.caps_phase53_five_fourth_lower width rows hc base hb five53
  have upper : i.val=1 → k.val≤14 := by
    intro hi
    have ieq : i=(1 : Fin 3) := Fin.ext hi
    have ten53 : (rows.getD (base+53) []).take 3=[12,14,10] := by
      simpa only [ieq] using entry53
    exact Terminal53IncomingBounds.caps_phase53_ten_fourth_upper width rows hc base hb ten53
  have not_fifteen : i.val≠2 := by
    intro hi
    have ieq : i=(2 : Fin 3) := Fin.ext hi
    have fifteen53 : (rows.getD (base+53) []).take 3=[12,14,15] := by
      simpa only [ieq] using entry53
    exact Terminal53IncomingBounds.caps_phase53_fifteen_excluded width rows hc base hb fifteen53
  have lower0 : i.val=0 → k.val=6 → 2≤p.val := by
    intro hi hk
    have ieq : i=(0 : Fin 3) := Fin.ext hi
    have q53four : (rows.getD (base+53) []).take 4=[12,10,5,6] := by
      simpa only [List.take_take,ieq,hk] using congrArg (List.take 4) q53
    have wide4 : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 4=
        [12,10,5,6] := by
      have cropped : (rows.getD (base+53) []).take 4=
          (row53wide s.val t.val u.val v.val w.val z.val f.val).take 4 := by
        simpa only [List.take_take] using congrArg (List.take 4) p52.q53
      exact cropped.symm.trans q53four
    have bound := Terminal56SixFifthSixClosed.five_six_fifth_lower
      s.val t.val u.val v.val w.val z.val f.val p52.source
      (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
      (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
      (Nat.le_of_lt_succ f.isLt) wide4
    have value := take_value _ (row53wide s.val t.val u.val v.val w.val z.val f.val)
      6 4 (by decide) p52.q53
    change 2≤(rows.getD (base+53) []).getD 4 0
    rw [value]
    exact bound
  have lower1 : i.val=1 → k.val=11 → 6≤p.val := by
    intro hi hk
    have ieq : i=(1 : Fin 3) := Fin.ext hi
    have q53four : (rows.getD (base+53) []).take 4=[12,14,10,11] := by
      simpa only [List.take_take,ieq,hk] using congrArg (List.take 4) q53
    have wide4 : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 4=
        [12,14,10,11] := by
      have cropped : (rows.getD (base+53) []).take 4=
          (row53wide s.val t.val u.val v.val w.val z.val f.val).take 4 := by
        simpa only [List.take_take] using congrArg (List.take 4) p52.q53
      exact cropped.symm.trans q53four
    have bound := ten_eleven_fifth_lower s.val t.val u.val v.val w.val z.val f.val p52.source
      (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
      (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
      (Nat.le_of_lt_succ f.isLt) wide4
    have value := take_value _ (row53wide s.val t.val u.val v.val w.val z.val f.val)
      6 4 (by decide) p52.q53
    change 6≤(rows.getD (base+53) []).getD 4 0
    rw [value]
    exact bound

  have selected := source_selection j i k.val p.val a.val b.val
    (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    cut3 cut4 fourthScalar fifthScalar lower upper not_fifteen lower0 lower1
  have q56 : (rows.getD (base+56) []).take 5=[14,12,6,10,12+4*j.val] := by
    simpa only [prior.wten,xvalue] using prior.original.q56five
  refine ⟨i,k,p,a,b,c,?_⟩
  exact {
    prior := ⟨w56,x56,d56,e56,A57,B55,prior,cover,xvalue⟩
    history := history
    history49 := ⟨u49,x49,y49,A49,B50,C51,D52,history49⟩
    incoming52 := ⟨s,t,u,v,w,z,f,p52⟩
    width_seven := hw7
    pair52 := history49.prior.pair52
    kval := rfl
    pval := rfl
    source53 := entry53
    cut53three := cut53three
    acut := acut
    bcut := bcut
    ccut := ccut
    link53three := cut3
    link53four := cut4
    link54four := high4
    cut54four := ⟨b4,b4cut,out54four⟩
    cut55five := cut55five
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    selected := selected
    literal_rows := by
      simpa only [q53,q54,q55] using rows_of_selection j i k.val p.val a.val b.val c selected }

theorem caps_phase56_six_twelve_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    (rows.getD (base+53) []).take 5=[12,10,5,6,6] ∧
    (rows.getD (base+54) []).take 5=[5,1,11,12,12] ∧
    (rows.getD (base+55) []).take 5=[7,6,3,5,6] := by
  obtain ⟨i,k,p,a,b,c,h⟩ :=
    caps_phase56_six_twelve_sixteen_source_profile width rows hc base hb h56 0 h12
  rcases h.literal_rows with ⟨_,h53,h54,h55⟩ | ⟨hj,_⟩ | ⟨hj,_⟩ | ⟨hj,_⟩
  · exact ⟨h53,h54,h55⟩
  · cases hj
  · cases hj
  · cases hj

theorem caps_phase56_six_sixteen_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16) :
    (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
    (rows.getD (base+53) []).take 5=[12,10,5,6,7] ∨
    (rows.getD (base+53) []).take 5=[12,14,10,11,6] := by
  obtain ⟨i,k,p,a,b,c,h⟩ :=
    caps_phase56_six_twelve_sixteen_source_profile width rows hc base hb h56 1 h16
  rcases h.literal_rows with ⟨hj,_⟩ | ⟨_,h53,_⟩ | ⟨_,h53,_⟩ | ⟨_,h53,_⟩
  · cases hj
  · exact Or.inl h53
  · exact Or.inr (Or.inl h53)
  · exact Or.inr (Or.inr h53)

theorem caps_phase56_six_twelve_sixteen_cut53_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (j : Fin 2) (hvalue : (rows.getD (base+56) []).getD 4 0=12+4*j.val) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=0 := by
  obtain ⟨i,k,p,a,b,c,h⟩ :=
    caps_phase56_six_twelve_sixteen_source_profile width rows hc base hb h56 j hvalue
  have azero : a.val=0 := by
    rcases h.selected with ⟨_,_,_,_,ha,_⟩ | ⟨_,_,_,_,ha,_⟩ |
      ⟨_,_,_,_,ha,_⟩ | ⟨_,_,_,_,ha,_⟩ <;> exact ha
  exact h.acut.symm.trans azero

#print axioms caps_phase56_six_twelve_sixteen_source_profile
#print axioms caps_phase56_six_twelve_source
#print axioms caps_phase56_six_sixteen_source
#print axioms caps_phase56_six_twelve_sixteen_cut53_four
end W20ScalarT240.Terminal56SixTwelveSixteenSource
