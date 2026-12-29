import P196.W20ScalarT240.Terminal56SixFifteenThreeClosedAlgebra
import P196.W20ScalarT240.Terminal53IncomingBoundsActual
import P196.W20ScalarT240.Terminal53RemainingReturnActual
import P196.W20ScalarT240.Terminal55ThreeFiveSevenActual
import P196.W20ScalarT240.Terminal56SixThreeFutureActual
import P196.W20ScalarT240.Terminal56SixFifteenFourClosedActual
import P196.W20ScalarT240.Terminal56SixFifteenEightIncomingClosed
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal56SixFifteenThreeClosed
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

private theorem extend_three (q : List Nat) (h : 6≤q.length) :
    q.take 6=q.take 3 ++ [q.getD 3 0,q.getD 4 0,q.getD 5 0] := by
  have h3 : 3<q.length := Nat.lt_of_lt_of_le (by decide : 3<6) h
  have h4 : 4<q.length := Nat.lt_of_lt_of_le (by decide : 4<6) h
  have h5 : 5<q.length := Nat.lt_of_lt_of_le (by decide : 5<6) h
  rw [take_succ_getD q 5 h5,take_succ_getD q 4 h4,take_succ_getD q 3 h3]
  simp only [List.append_assoc,List.singleton_append]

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

private theorem phase_before52 (base : Nat) : (base+52)-1=base+51 := by omega

private theorem three_carry_zero (l : Nat) (hl : l≤1) : (3+l)/10=0 := by omega

private theorem lower_small_impossible (x : Nat)
    (hx : x=3 ∨ x=8) (h : 9≤x) : False := by omega

private theorem last_thirteen_one (x c : Nat)
    (h : (x=13 ∧ c=1) ∨ (x=18 ∧ c=0)) (hx : x=13) : c=1 := by omega

private theorem moving52_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (value5 : (rows.getD (base+52) []).getD 5 0=3)
    (value6 : (rows.getD (base+52) []).getD 6 0=9)
    (high7 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=1)
    (dest6 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) :
    False := by
  have facts51 := phase_facts base 51 hb (by decide)
  have facts52 := phase_facts base 52 hb (by decide)
  have he51 := actual_edge width rows hc (base+51) facts51.1
  have he52 := actual_edge width rows hc (base+52) facts52.1
  have edgeA : edgeB width ((base+52)-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    simpa only [phase_before52,facts51.2.1] using he51
  have edgeB' : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by
    simpa only [facts52.2.1] using he52
  have ports := edge_ports width (base+52) _ _ edgeB'
  have i5 : 5<(rows.getD (base+52) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7
  have i6 : 6<(rows.getD (base+52) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7
  have low6 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 6=0 := by
    have col := (column_equations (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) (scalarCarry (base+52)) 5 i5).1
    rw [value5] at col
    exact col.trans (three_carry_zero _ (ports.2.2.2.1 5))
  have low7 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 7=0 := by
    simpa only [value6,low6] using
      (column_equations (rows.getD (base+52) [])
        (leftLow (base+52) (cut (base+52))) (scalarCarry (base+52)) 6 i6).1
  have previousDigit : highDigitAt (rows.getD (base+52) [])
      (scalarCarry (base+52)) 6=0 := by
    simpa only [value6,high7] using
      (highDigitAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 i6)
  have target : highCarryAt (rows.getD (base+53) [])
      (scalarCarry ((base+52+1)%240)) (7-1)=1 := by
    simpa only [facts52.2.1] using dest6
  exact MovingColumnTrap.moving_no_trap width (base+52)
    (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
    edgeA edgeB'
    (by rcases hb with rfl | rfl | rfl <;> rfl)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> rfl)
    (by rcases hb with rfl | rfl | rfl <;> rfl)
    7 (by decide) hw7 low7 high7 target previousDigit

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 3) (k p x : Fin 19) (a b c d : Fin 2) : Prop where
  history : Terminal53RemainingReturn.GlobalProfile rows base
  incoming52 : ∃ s t u v w z : Fin 19, ∃ f : Fin 2,
    Terminal53IncomingBounds.ExtendedProfile rows base s t u v w z f
  width_seven : 7≤width
  entry53 : (rows.getD (base+53) []).take 3=source53 i
  cut53three : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=firstCut i
  kval : k.val=(rows.getD (base+53) []).getD 3 0
  pval : p.val=(rows.getD (base+53) []).getD 4 0
  xval : x.val=(rows.getD (base+53) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5
  ccut : c.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6
  dcut : d.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6
  cut3 : (k.val+a.val)/10=firstCut i
  cut4 : (p.val+b.val)/10=a.val
  cut5 : (x.val+c.val)/10=b.val
  q53 : (rows.getD (base+53) []).take 6=source53 i ++ [k.val,p.val,x.val]
  q54 : (rows.getD (base+54) []).take 6=row54 i k.val p.val x.val c.val
  q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,11]
  image55 : (step 54 (row54 i k.val p.val x.val c.val) d.val).take 6=[7,6,3,5,7,11]
  fourth54 : (rows.getD (base+54) []).getD 3 0=3 ∨
    (rows.getD (base+54) []).getD 3 0=12
  fifth54 : (rows.getD (base+54) []).getD 4 0=4 ∨
    (rows.getD (base+54) []).getD 4 0=13
  sixth54 : (rows.getD (base+54) []).getD 5 0=7 ∨
    (rows.getD (base+54) []).getD 5 0=16
  cut54four : ∃ b4 : Fin 2,
    b4.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4 ∧
    (step 54 ((rows.getD (base+54) []).take 4) b4.val).take 4=[7,6,3,5]
  selected : Selection i.val k.val p.val x.val a.val b.val c.val

theorem caps_phase55_three_five_seven_eleven_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,11]) :
    ∃ i : Fin 3, ∃ k p x : Fin 19, ∃ a b c d : Fin 2,
      IncomingProfile width rows base i k p x a b c d := by
  have history := Terminal53RemainingReturn.caps_phase53_all_return_profile
    width rows hc base hb
  obtain ⟨i,entry53,cut53three⟩ := source_entry rows base history h56
  have incoming52 := Terminal53IncomingBounds.caps_phase52_incoming53_extended_profile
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
  have q55five : (rows.getD (base+55) []).take 5=[7,6,3,5,7] := by
    simpa only [List.take_take] using congrArg (List.take 5) h55
  have fifth54 := (Terminal55ThreeFiveSeven.caps_phase55_three_five_seven_incoming
    width rows hc base hb hw6 q55five).1
  obtain ⟨d,dcut,out54six⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw6 6 (by decide)
  have image55 : (step 54 (row54 i k.val p.val x.val c.val) d.val).take 6=
      [7,6,3,5,7,11] := by
    change (rows.getD (base+55) []).take 6=
      (step 54 ((rows.getD (base+54) []).take 6) d.val).take 6 at out54six
    rw [q54] at out54six
    exact out54six.symm.trans h55
  have low5 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5=
      ((rows.getD (base+54) []).getD 4 0+
        lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 4)/10 :=
    (column_equations (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) (scalarCarry (base+54)) 4 j4).1
  have high5 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5=
      ((rows.getD (base+54) []).getD 5 0+d.val)/10 := by
    simpa only [←dcut] using
      (highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 5 j5)
  have value55 : (rows.getD (base+55) []).getD 5 0=11 :=
    take_value _ [7,6,3,5,7,11] 6 5 (by decide) h55
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have linked5 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    5 (by decide) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
  rw [value55,lowDigitAt_eq _ _ 5 j5,highDigitAt_eq _ _ 4 j4,low5,high5] at linked5
  have sixth54 := eleven_source
    ((rows.getD (base+54) []).getD 4 0) ((rows.getD (base+54) []).getD 5 0)
    (lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 4)
    d.val fifth54 (getD_bound _ 5 ports54.2.2.1)
    (ports54.2.2.2.1 4) (Nat.le_of_lt_succ d.isLt) linked5.symm
  have fourthScalar : (row54 i k.val p.val x.val c.val).getD 3 0=3 ∨
      (row54 i k.val p.val x.val c.val).getD 3 0=12 := by
    have value := take_value _ (row54 i k.val p.val x.val c.val) 6 3 (by decide) q54
    simpa only [value] using fourth54
  have fifthScalar : (row54 i k.val p.val x.val c.val).getD 4 0=4 ∨
      (row54 i k.val p.val x.val c.val).getD 4 0=13 := by
    have value := take_value _ (row54 i k.val p.val x.val c.val) 6 4 (by decide) q54
    simpa only [value] using fifth54
  have sixthScalar : (row54 i k.val p.val x.val c.val).getD 5 0=7 ∨
      (row54 i k.val p.val x.val c.val).getD 5 0=16 := by
    have value := take_value _ (row54 i k.val p.val x.val c.val) 6 5 (by decide) q54
    simpa only [value] using sixth54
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
  have selected := source53_selection i k.val p.val x.val a.val b.val c.val
    (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ p.isLt) (Nat.le_of_lt_succ x.isLt)
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    cut3 cut4 cut5 fourthScalar fifthScalar sixthScalar lower upper not_fifteen
  exact ⟨i,k,p,x,a,b,c,d,{
    history := history
    incoming52 := incoming52
    width_seven := hw7
    entry53 := entry53
    cut53three := cut53three
    kval := rfl
    pval := rfl
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut3 := cut3
    cut4 := cut4
    cut5 := cut5
    q53 := q53
    q54 := q54
    q55 := h55
    image55 := image55
    fourth54 := fourth54
    fifth54 := fifth54
    sixth54 := sixth54
    cut54four := ⟨b4,b4cut,by simpa only [q54four] using image54four⟩
    selected := selected }⟩

private theorem incoming_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i : Fin 3) (k p x : Fin 19) (a b c d : Fin 2)
    (prior : IncomingProfile width rows base i k p x a b c d) : False := by
  obtain ⟨s,t,u,v,w,z,f,earlier⟩ := prior.incoming52
  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have hv : v.val≤18 := Nat.le_of_lt_succ v.isLt
  have hw : w.val≤18 := Nat.le_of_lt_succ w.isLt
  have hz : z.val≤18 := Nat.le_of_lt_succ z.isLt
  have hf : f.val≤1 := Nat.le_of_lt_succ f.isLt
  rcases prior.selected with
    ⟨hi,hk,hp,_ha,_hb,last⟩ | ⟨hi,hk,hp,_ha,_hb,last⟩ |
    ⟨hi,hk,hp,_ha,_hb,last⟩ | ⟨hi,hk,hp,_ha,_hb,last⟩
  · have ieq : i=(0 : Fin 3) := Fin.ext hi
    have literal : (rows.getD (base+53) []).take 6=[12,10,5,6,2,x.val] := by
      simpa only [ieq,hk,hp] using prior.q53
    have image : row53wide s.val t.val u.val v.val w.val z.val f.val=
        [12,10,5,6,2,x.val] := earlier.q53.symm.trans literal
    have five : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
        [12,10,5,6,2] := congrArg (List.take 5) image
    have value : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=x.val :=
      congrArg (fun q : List Nat => q.getD 5 0) image
    have lower := five_two_sixth_lower s.val t.val u.val v.val w.val z.val f.val
      earlier.source hu hv hw hz hf five
    rw [value] at lower
    have small : x.val=3 ∨ x.val=8 :=
      last.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    exact lower_small_impossible x.val small lower
  · have ieq : i=(0 : Fin 3) := Fin.ext hi
    have literal : (rows.getD (base+53) []).take 6=[12,10,5,6,6,x.val] := by
      simpa only [ieq,hk,hp] using prior.q53
    have image : row53wide s.val t.val u.val v.val w.val z.val f.val=
        [12,10,5,6,6,x.val] := earlier.q53.symm.trans literal
    have five : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
        [12,10,5,6,6] := congrArg (List.take 5) image
    have value : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=x.val :=
      congrArg (fun q : List Nat => q.getD 5 0) image
    have large : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=13 ∨
        (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=18 :=
      last.elim (fun h => Or.inl (value.trans h.1)) (fun h => Or.inr (value.trans h.1))
    obtain ⟨w3,z9,f1,out13⟩ := five_six_high_trap
      s.val t.val u.val v.val w.val z.val f.val earlier.source hu hv hw hz hf five large
    have x13 : x.val=13 := value.symm.trans out13
    have c1 : c.val=1 := last_thirteen_one x.val c.val last x13
    exact moving52_nine width rows hc base hb prior.width_seven
      (earlier.wval.symm.trans w3) (earlier.zval.symm.trans z9)
      (earlier.fcut.symm.trans f1) (prior.ccut.symm.trans c1)
  · have ieq : i=(1 : Fin 3) := Fin.ext hi
    have literal : (rows.getD (base+53) []).take 6=[12,14,10,11,1,x.val] := by
      simpa only [ieq,hk,hp] using prior.q53
    have image : row53wide s.val t.val u.val v.val w.val z.val f.val=
        [12,14,10,11,1,x.val] := earlier.q53.symm.trans literal
    have five : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
        [12,14,10,11,1] := congrArg (List.take 5) image
    exact Terminal53IncomingBounds.ten_eleven_one_excluded
      s.val t.val u.val v.val w.val z.val f.val earlier.source hu hv hw hz hf five
  · have ieq : i=(1 : Fin 3) := Fin.ext hi
    have literal : (rows.getD (base+53) []).take 6=[12,14,10,11,6,x.val] := by
      simpa only [ieq,hk,hp] using prior.q53
    have image : row53wide s.val t.val u.val v.val w.val z.val f.val=
        [12,14,10,11,6,x.val] := earlier.q53.symm.trans literal
    have five : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
        [12,14,10,11,6] := congrArg (List.take 5) image
    have value : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=x.val :=
      congrArg (fun q : List Nat => q.getD 5 0) image
    have lower := ten_six_sixth_lower s.val t.val u.val v.val w.val z.val f.val
      earlier.source hu hv hw hz hf five
    rw [value] at lower
    have small : x.val=3 ∨ x.val=8 :=
      last.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    exact lower_small_impossible x.val small lower

theorem caps_phase55_three_five_seven_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,11]) : False := by
  obtain ⟨i,k,p,x,a,b,c,d,prior⟩ :=
    caps_phase55_three_five_seven_eleven_incoming width rows hc base hb hw7 h56 h55
  exact incoming_excluded width rows hc base hb i k p x a b c d prior

theorem caps_phase56_six_fifteen_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h3 : (rows.getD (base+56) []).getD 5 0=3) : False := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,prior⟩ :=
    Terminal55ThreeFiveSeven.caps_phase56_six_fifteen_refined_profile
      width rows hc base hb h56 h15
  have value6 : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=3 :=
    (take_value _ ((step 55 [7,6,3,5,7,v.val] f.val).take 6)
      6 5 (by decide) prior.q56).symm.trans h3
  change v.val%10+(v.val+f.val)%10=3 at value6
  obtain ⟨v11,_f1⟩ := sixth_three_source v.val f.val
    prior.vbound (Nat.le_of_lt_succ f.isLt) prior.link55 value6
  have q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,11] := by
    simpa only [v11] using prior.q55
  obtain ⟨i2,y2,z2,u2,g2,A2,B2,C2,D2,h2,later⟩ :=
    Terminal56SixThreeFuture.caps_phase56_six_sixth_three_profile
      width rows hc base hb h56 (Or.inr h15) h3
  exact caps_phase55_three_five_seven_eleven_excluded
    width rows hc base hb later.width_seven h56 q55

/-- Original caps, one allowed base, the original phase56 triple, and its
fifth coefficient alone. The sixth-column alternatives are discharged internally. -/
theorem caps_phase56_six_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15) : False := by
  have selected := Terminal56SixFifteenFourClosed.caps_phase56_six_fifteen_remaining
    width rows hc base hb h56 h15
  rcases selected.1 with h3 | h8
  · exact caps_phase56_six_fifteen_three_excluded width rows hc base hb h56 h15 h3
  · exact Terminal56SixFifteenEightIncomingClosed.caps_phase56_six_fifteen_eight_excluded
      width rows hc base hb h56 h15 h8

theorem caps_phase56_six_four_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0∈[6,7,12,16] := by
  have selected := Terminal56SixFifthThree.caps_phase56_six_fifth_selected
    width rows hc base hb h56
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected ⊢
  rcases selected with h6 | h7 | h12 | h15 | h16
  · exact Or.inl h6
  · exact Or.inr (Or.inl h7)
  · exact Or.inr (Or.inr (Or.inl h12))
  · exact False.elim (caps_phase56_six_fifteen_excluded width rows hc base hb h56 h15)
  · exact Or.inr (Or.inr (Or.inr h16))

#print axioms moving52_nine
#print axioms caps_phase55_three_five_seven_eleven_incoming
#print axioms caps_phase55_three_five_seven_eleven_excluded
#print axioms caps_phase56_six_fifteen_three_excluded
#print axioms caps_phase56_six_fifteen_excluded
#print axioms caps_phase56_six_four_fifths
end W20ScalarT240.Terminal56SixFifteenThreeClosed
