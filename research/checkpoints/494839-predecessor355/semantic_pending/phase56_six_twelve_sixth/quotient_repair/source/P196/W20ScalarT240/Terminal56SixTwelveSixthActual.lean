import P196.W20ScalarT240.Terminal56SixTwelveSixthAlgebra
import P196.W20ScalarT240.Terminal56SixTwelveSixteenSourceActual
import P196.W20ScalarT240.Terminal56SixCompleteActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal56SixTwelveSixth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal53IncomingBounds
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem phase52_previous (base : Nat) : base+52-1=base+51 := by
  omega

private theorem twelve_carry (l : Nat) (hl : l≤1) : (12+l)/10=1 := by
  omega

/-- The source52 dual entry uses cut7, while the moving destination53
uses cut6. The two preceding source coefficients are actual cells. -/
theorem caps_phase52_twelve_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (h12 : (rows.getD (base+52) []).getD 5 0=12)
    (h9 : (rows.getD (base+52) []).getD 6 0=9)
    (h52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=0)
    (h53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0) :
    False := by
  have facts51 := phase_facts base 51 hb (by decide)
  have facts52 := phase_facts base 52 hb (by decide)
  have edge51 := actual_edge width rows hc (base+51) facts51.1
  have edge52 := actual_edge width rows hc (base+52) facts52.1
  rw [facts51.2.1] at edge51
  rw [facts52.2.1] at edge52
  have tm := phase52_previous base
  have edgeA : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    simpa only [tm] using edge51
  have ports52 := edge_ports width (base+52) _ _ edge52
  have i5 : 5<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7
  have i6 : 6<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7
  have link6 := lowCarryAt_succ (rows.getD (base+52) [])
    (leftLow (base+52) (cut (base+52))) 5 i5
  rw [h12] at link6
  have low6 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 6=1 :=
    link6.trans (twelve_carry _ (ports52.2.2.2.1 5))
  have low7 := lowCarryAt_succ (rows.getD (base+52) [])
    (leftLow (base+52) (cut (base+52))) 6 i6
  rw [h9,low6] at low7
  have previous : highDigitAt (rows.getD (base+52) [])
      (scalarCarry (base+52)) 6=9 := by
    simpa only [h9,h52] using
      highDigitAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 i6
  have target : highCarryAt (rows.getD (base+53) [])
      (scalarCarry ((base+52+1)%240)) (7-1)=0 := by
    simpa only [facts52.2.1] using h53
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+52)
    (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
    edgeA edge52
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    7 (by decide) hw7 low7 h52 target previous

private theorem remove_two (x : Nat) (lower : 2≤x) (ne : x≠2)
    (cover : x∈[0,1,2,4,5,6]) : x∈[4,5,6] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover ⊢
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x U V W Z : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : ∃ i : Fin 3, ∃ k p : Fin 19, ∃ A B C : Fin 2,
    Terminal56SixTwelveSixteenSource.ActualProfile width rows base 0 i k p A B C
  complete56 : ∃ w56 x56 : Fin 19, ∃ d56 e56 a57 : Fin 2,
    Terminal56SixProfile.ActualProfile rows base w56 x56 d56 e56 a57
  incoming52 : ∃ s t u v w z : Fin 19, ∃ f : Fin 2,
    Terminal53IncomingBounds.ExtendedProfile rows base s t u v w z f
  width_seven : 7≤width
  xval : x.val=(rows.getD (base+53) []).getD 5 0
  uval : U.val=(rows.getD (base+54) []).getD 5 0
  vval : V.val=(rows.getD (base+55) []).getD 5 0
  wval : W.val=(rows.getD (base+56) []).getD 5 0
  zval : Z.val=(rows.getD (base+57) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  ecut : e.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  cut53five : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5=0
  cut55five : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0
  cut57four : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0
  gate53 : (x.val+a.val)/10=0
  gate55 : (V.val+c.val)/10=0
  gate57 : (Z.val+e.val)/10=0
  image54 : U.val=2*x.val+a.val
  image55 : V.val=delayed U.val b.val
  image56 : W.val=2*V.val+c.val
  image57 : Z.val=delayed W.val d.val
  q53 : (rows.getD (base+53) []).take 6=[12,10,5,6,6,x.val]
  q54 : (rows.getD (base+54) []).take 6=[5,1,11,12,12,U.val]
  q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,6,V.val]
  q56 : (rows.getD (base+56) []).take 6=[14,12,6,10,12,W.val]
  q57 : (rows.getD (base+57) []).take 5=[8,9,7,4,Z.val]
  incoming_lower : 2≤x.val
  incoming_corner : x.val=2 →
    (rows.getD (base+52) []).getD 5 0=12 ∧
    (rows.getD (base+52) []).getD 6 0=9 ∧
    highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=0
  selected : x.val∈[4,5,6] ∧ (x.val=4 → a.val=1)
  later : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0 ∧
    (rows.getD (base+61) []).getD 1 0=6 ∧
    (rows.getD (base+61) []).getD 2 0∈[4,8,9]

/-- All five new inlet bits are read from the same actual rows. The
original caller supplies no width, carry, or future-profile premise. -/
theorem caps_phase56_six_twelve_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    ∃ x U V W Z : Fin 19, ∃ a b c d e : Fin 2,
      ActualProfile width rows base x U V W Z a b c d e := by
  obtain ⟨i,k,p,A,B,C,prior⟩ :=
    Terminal56SixTwelveSixteenSource.caps_phase56_six_twelve_sixteen_source_profile
      width rows hc base hb h56 0 h12
  have fixed :
      (rows.getD (base+53) []).take 5=[12,10,5,6,6] ∧
      (rows.getD (base+54) []).take 5=[5,1,11,12,12] ∧
      (rows.getD (base+55) []).take 5=[7,6,3,5,6] := by
    rcases prior.literal_rows with ⟨_,h53,h54,h55⟩ | ⟨hj,_⟩ |
      ⟨hj,_⟩ | ⟨hj,_⟩
    · exact ⟨h53,h54,h55⟩
    · cases hj
    · cases hj
    · cases hj
  have bzero : B.val=0 := by
    rcases prior.selected with ⟨_,_,_,_,_,hz⟩ | ⟨hj,_⟩ |
      ⟨hj,_⟩ | ⟨hj,_⟩
    · exact hz
    · cases hj
    · cases hj
    · cases hj
  have cut53five := prior.bcut.symm.trans bzero
  obtain ⟨w56,x56,d56,e56,a57,complete⟩ :=
    Terminal56SixProfile.caps_phase56_six_complete_profile width rows hc base hb h56
  have x56eq : x56.val=12 := complete.xval.trans h12
  have future : Terminal56SixProfile.FifthProfile w56.val 12 d56.val a57.val
      (Terminal56SixProfile.row57 w56.val x56 e56) := by
    simpa only [x56eq] using complete.selection
  obtain ⟨_,a57zero,_⟩ := twelve_future _ _ _ _ future
  have cut57four := complete.acut.symm.trans a57zero
  obtain ⟨s,t,u,v,w,z,f,p52⟩ := prior.incoming52
  have hw7 := prior.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x : Fin 19 := ⟨(rows.getD (base+53) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports53.2.2.1)⟩
  let U : Fin 19 := ⟨(rows.getD (base+54) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports54.2.2.1)⟩
  let V : Fin 19 := ⟨(rows.getD (base+55) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports55.2.2.1)⟩
  let W : Fin 19 := ⟨(rows.getD (base+56) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports56.2.2.1)⟩
  let Z : Fin 19 := ⟨(rows.getD (base+57) []).getD 4 0,
    Nat.lt_succ_of_le (getD_bound _ 4 ports57.2.2.1)⟩
  have i53 : 5<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have i55 : 5<(rows.getD (base+55) []).length := by
    rw [ports55.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have i57 : 4<(rows.getD (base+57) []).length := by
    rw [ports57.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw6
  have q53 : (rows.getD (base+53) []).take 6=[12,10,5,6,6,x.val] := by
    simpa only [fixed.1] using take_succ_getD (rows.getD (base+53) []) 5 i53
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 6 (by decide) hw6 6 (by decide)
  have link53 := highCarryAt_eq (rows.getD (base+53) [])
    (scalarCarry (base+53)) 5 i53
  change highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 5=
    (x.val+highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6)/10 at link53
  rw [←acut] at link53
  have gate53 : (x.val+a.val)/10=0 := link53.symm.trans cut53five
  change (rows.getD (base+54) []).take 6=
    (step 53 ((rows.getD (base+53) []).take 6) a.val).take 6 at out53
  rw [q53] at out53
  have q54raw := out53.trans (row54_literal x a gate53)
  have image54 : U.val=2*x.val+a.val :=
    take_value _ [5,1,11,12,12,2*x.val+a.val] 6 5 (by decide) q54raw
  have q54 : (rows.getD (base+54) []).take 6=[5,1,11,12,12,U.val] := by
    simpa only [image54] using q54raw
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+55) []).take 6=
    (step 54 ((rows.getD (base+54) []).take 6) b.val).take 6 at out54
  rw [q54] at out54
  have q55raw := out54.trans (row55_literal U b)
  have image55 : V.val=delayed U.val b.val :=
    take_value _ [7,6,3,5,6,delayed U.val b.val] 6 5 (by decide) q55raw
  have q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,6,V.val] := by
    simpa only [image55] using q55raw
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have link55 := highCarryAt_eq (rows.getD (base+55) [])
    (scalarCarry (base+55)) 5 i55
  change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=
    (V.val+highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6)/10 at link55
  rw [←ccut] at link55
  have gate55 : (V.val+c.val)/10=0 := link55.symm.trans prior.cut55five
  change (rows.getD (base+56) []).take 6=
    (step 55 ((rows.getD (base+55) []).take 6) c.val).take 6 at out55
  rw [q55] at out55
  have q56raw := out55.trans (row56_literal V c gate55)
  have image56 : W.val=2*V.val+c.val :=
    take_value _ [14,12,6,10,12,2*V.val+c.val] 6 5 (by decide) q56raw
  have q56 : (rows.getD (base+56) []).take 6=[14,12,6,10,12,W.val] := by
    simpa only [image56] using q56raw
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+57) []).take 5=
    (step 56 ((rows.getD (base+56) []).take 6) d.val).take 5 at out56
  rw [q56] at out56
  have q57raw := out56.trans (row57_literal W d)
  have image57 : Z.val=delayed W.val d.val :=
    take_value _ [8,9,7,4,delayed W.val d.val] 5 4 (by decide) q57raw
  have q57 : (rows.getD (base+57) []).take 5=[8,9,7,4,Z.val] := by
    simpa only [image57] using q57raw
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5,
    Nat.lt_succ_of_le (ports57.2.2.2.2.1 5)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5 := rfl
  have link57 := highCarryAt_eq (rows.getD (base+57) [])
    (scalarCarry (base+57)) 4 i57
  change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=
    (Z.val+e.val)/10 at link57
  have gate57 : (Z.val+e.val)/10=0 := link57.symm.trans cut57four
  have selected := scalar_selection x a b c d e gate53
    (by simpa only [image55,image54] using gate55)
    (by simpa only [image57,image56,image55,image54] using gate57)
  have incoming5 : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
      [12,10,5,6,6] := by
    have cropped : (rows.getD (base+53) []).take 5=
        (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5 := by
      simpa only [List.take_take] using congrArg (List.take 5) p52.q53
    exact cropped.symm.trans fixed.1
  obtain ⟨_,lower0,corner0⟩ := incoming_sixth_ports
    s.val t.val u.val v.val w.val z.val f.val p52.source
      (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
      (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
      (Nat.le_of_lt_succ f.isLt) incoming5
  have imageX : x.val=(row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0 :=
    take_value _ _ 6 5 (by decide) p52.q53
  have lower : 2≤x.val := by
    rw [imageX]
    exact lower0
  have corner : x.val=2 →
      (rows.getD (base+52) []).getD 5 0=12 ∧
      (rows.getD (base+52) []).getD 6 0=9 ∧
      highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=0 := by
    intro hx
    obtain ⟨hw,hz,hf⟩ := corner0 (imageX.symm.trans hx)
    exact ⟨p52.wval.symm.trans hw,p52.zval.symm.trans hz,p52.fcut.symm.trans hf⟩
  have ne : x.val≠2 := by
    intro hx
    obtain ⟨hw,hz,hf⟩ := corner hx
    exact caps_phase52_twelve_nine_zero_excluded width rows hc base hb hw7 hw hz hf
      (acut.symm.trans (selected.2.1 hx))
  refine ⟨x,U,V,W,Z,a,b,c,d,e,{
    prior := ⟨i,k,p,A,B,C,prior⟩
    complete56 := ⟨w56,x56,d56,e56,a57,complete⟩
    incoming52 := ⟨s,t,u,v,w,z,f,p52⟩
    width_seven := hw7
    xval := rfl
    uval := rfl
    vval := rfl
    wval := rfl
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    cut53five := cut53five
    cut55five := prior.cut55five
    cut57four := cut57four
    gate53 := gate53
    gate55 := gate55
    gate57 := gate57
    image54 := image54
    image55 := image55
    image56 := image56
    image57 := image57
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    q57 := q57
    incoming_lower := lower
    incoming_corner := corner
    selected := ⟨remove_two x.val lower ne selected.1,selected.2.2⟩
    later := Terminal56SixProfile.caps_phase56_six_complete_later width rows hc base hb h56
  }⟩

theorem caps_phase56_six_twelve_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    (rows.getD (base+53) []).getD 5 0∈[4,5,6] ∧
    ((rows.getD (base+53) []).getD 5 0=4 →
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,p⟩ :=
    caps_phase56_six_twelve_sixth_profile width rows hc base hb h56 h12
  refine ⟨?_,?_⟩
  · simpa only [p.xval] using p.selected.1
  · intro hx
    exact p.acut.symm.trans (p.selected.2 (p.xval.trans hx))

private theorem physical_inlet (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (hw : width=7) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 7=scalarCarry t := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have len : (rows.getD t []).length=7 := ports.1.trans hw
  simpa only [len] using highCarryAt_length (rows.getD t []) (scalarCarry t)

private theorem physical_value (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (hw : width=7) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 6 0=scalar t := by
  simpa only [tailDigit,hw] using caps_scalar_tail width rows hc t ht

private theorem width_not_seven (width : Nat) (lower : 7≤width) (ne : width≠7) :
    8≤width := by
  omega

private theorem actual_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x U V W Z : Fin 19) (a b c d e : Fin 2)
    (p : ActualProfile width rows base x U V W Z a b c d e)
    (hw : width=7) : False := by
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have index : 6<(rows.getD (base+53) []).length := by
    rw [ports53.1,hw]
    decide
  have value53 := physical_value width rows hc hw (base+53) (phase_lt base 53 hb (by decide))
  have inlet53 := physical_inlet width rows hc hw (base+53) (phase_lt base 53 hb (by decide))
  have q53seven : (rows.getD (base+53) []).take 7=
      [12,10,5,6,6,x.val,scalar (base+53)] := by
    simpa only [p.q53,value53] using take_succ_getD (rows.getD (base+53) []) 6 index
  obtain ⟨A,Acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 7 (by decide) p.width_seven 7 (by decide)
  have Aval : A.val=scalarCarry (base+53) := Acut.trans inlet53
  change (rows.getD (base+54) []).take 7=
    (step 53 ((rows.getD (base+53) []).take 7) A.val).take 7 at out53
  rw [q53seven,Aval] at out53
  have q54 : (rows.getD (base+54) []).take 7=physical54 base x.val := out53
  obtain ⟨B,Bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) p.width_seven 7 (by decide)
  have Bval : B.val=scalarCarry (base+54) :=
    Bcut.trans (physical_inlet width rows hc hw (base+54) (phase_lt base 54 hb (by decide)))
  change (rows.getD (base+55) []).take 7=
    (step 54 ((rows.getD (base+54) []).take 7) B.val).take 7 at out54
  rw [q54,Bval] at out54
  have q55 : (rows.getD (base+55) []).take 7=physical55 base x.val := out54
  have link := highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 6 index
  rw [value53,inlet53] at link
  have aval : a.val=(scalar (base+53)+scalarCarry (base+53))/10 := p.acut.trans link
  have four : x.val=4 → (scalar (base+53)+scalarCarry (base+53))/10=1 :=
    fun hx => aval.symm.trans (p.selected.2 hx)
  have tail54 : (physical54 base x.val).getD 6 0=scalar (base+54) :=
    (take_value _ _ 7 6 (by decide) q54).symm.trans
      (physical_value width rows hc hw (base+54) (phase_lt base 54 hb (by decide)))
  have tail55 : (physical55 base x.val).getD 6 0=scalar (base+55) :=
    (take_value _ _ 7 6 (by decide) q55).symm.trans
      (physical_value width rows hc hw (base+55) (phase_lt base 55 hb (by decide)))
  exact physical_seven base hb x p.selected.1 four tail54 tail55

theorem caps_phase56_six_twelve_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) : 8≤width := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,p⟩ :=
    caps_phase56_six_twelve_sixth_profile width rows hc base hb h56 h12
  by_cases hw : width=7
  · exact False.elim (actual_seven_excluded width rows hc base hb x U V W Z a b c d e p hw)
  · exact width_not_seven width p.width_seven hw

#print axioms caps_phase52_twelve_nine_zero_excluded
#print axioms caps_phase56_six_twelve_sixth_profile
#print axioms caps_phase56_six_twelve_sixth_values
#print axioms caps_phase56_six_twelve_width_eight

end W20ScalarT240.Terminal56SixTwelveSixth
