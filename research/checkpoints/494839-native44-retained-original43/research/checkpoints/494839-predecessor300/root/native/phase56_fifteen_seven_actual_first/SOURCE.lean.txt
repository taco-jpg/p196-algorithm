import P196.W20ScalarT240.Terminal56FifteenSevenAlgebra
import P196.W20ScalarT240.Terminal56FifteenProfileActual
import P196.W20ScalarT240.Terminal56SixCompleteActual

namespace W20ScalarT240.Terminal56FifteenSeven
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

private theorem actual_cut4
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+e.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←he]

structure SevenProfile (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (d e : Fin 2) : Prop where
  incoming : ∃ z55 : Fin 10, ∃ x55 : Fin 19, ∃ c55 : Fin 2,
    Terminal56FifteenProfile.IncomingProfile rows base z55 x55 w c55 d
  future57 : Terminal57SixtyFive.Actual57Profile rows base 9
  wcases : w.val=1 ∨ w.val=10
  xval : x.val=(rows.getD (base+56) []).getD 4 0
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  ecut : e.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5
  cut56_link : d.val=(x.val+e.val)/10
  q56 : (rows.getD (base+56) []).take 5=[14,12,15,w.val,x.val]
  q57 : (rows.getD (base+57) []).take 4=row57 w.val x e
  fourth57 : (rows.getD (base+57) []).getD 3 0∈[3,4,7,8]
  future_port : Terminal56SixProfile.FuturePort
    ((rows.getD (base+57) []).getD 3 0)
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
    ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    ((rows.getD (base+65) []).getD 1 0)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)
  cut57_three : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0
  second61 : (rows.getD (base+61) []).getD 1 0=6
  third61 : (rows.getD (base+61) []).getD 2 0∈[4,8,9]

/-- The new source56 fifth column is linked to its older cut4 by the actual
suffix recurrence. The complete source55 and future57/61/65 profiles are retained. -/
theorem caps_phase56_fifteen_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,15])
    (hseven : (rows.getD (base+57) []).getD 2 0=7) :
    ∃ w x : Fin 19, ∃ d e : Fin 2, SevenProfile rows base w x d e := by
  obtain ⟨z55,x55,w,c55,d,p⟩ := Terminal56FifteenProfile.caps_phase56_fifteen_incoming_profile
    width rows hc base hb h56
  have wcases := moving_seven _ _ _ p.moving.selection hseven
  have hw5 := caps_width_five width rows hc
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  let xv := (rows.getD (base+56) []).getD 4 0
  have raw56 : (rows.getD (base+56) []).take 5=[14,12,15,w.val,xv] := by
    calc
      _ = (rows.getD (base+56) []).take 4 ++ [xv] :=
        take_succ_getD _ 4 (by
          rw [ports56.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [14,12,15,w.val,xv] := congrArg (fun q : List Nat => q ++ [xv]) p.moving.q56
  have xb : xv≤18 := ports56.2.2.1 xv
    (List.mem_of_mem_take (by rw [raw56]; simp))
  let x : Fin 19 := ⟨xv,Nat.lt_succ_of_le xb⟩
  have q56 : (rows.getD (base+56) []).take 5=[14,12,15,w.val,x.val] := raw56
  obtain ⟨e,ecut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw5 4 (by decide)
  have q57 : (rows.getD (base+57) []).take 4=row57 w.val x e := by
    change (rows.getD (base+57) []).take 4=
      (step 56 ((rows.getD (base+56) []).take 5) e.val).take 4 at out56
    simpa only [q56,row57] using out56
  have cut56_link : d.val=(x.val+e.val)/10 := by
    have link := actual_cut4 width rows hc (base+56) (phase_lt base 56 hb (by decide))
      hw5 [14,12,15,w.val,x.val] q56 e ecut
    change highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=
      (x.val+e.val)/10 at link
    exact p.moving.dcut.trans link
  obtain ⟨z56,old56⟩ := p.moving.prior
  obtain ⟨u,A,B,C,D,old57⟩ := old56.prior.later57
  have u7 : u.val=7 := old57.third57_eq.trans hseven
  have q57three : (rows.getD (base+57) []).take 3=[8,9,7] :=
    old57.prefix57.trans (congrArg (fun v : Nat => [8,9,v]) u7)
  have future := Terminal57SixtyFive.caps_phase57_refined_profile
    width rows hc base hb 9 (Or.inr rfl) q57three
  have value57 : (rows.getD (base+57) []).getD 3 0=(row57 w.val x e).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q57
  have upper : (rows.getD (base+57) []).getD 3 0≤11 := by
    rw [value57]
    exact fourth_upper w.val x e wcases
  have port := Terminal56SixProfile.port_of_selection _ _ _ _ _ _ _ _
    future.selection rfl
  have small := small_of_port _ _ port upper
  have future_port := Terminal56SixProfile.future_of_selection _ _ _ _ _ _ _ _
    future.selection rfl small.2
  have values := Terminal56SixProfile.future_values _ _ _ _ _ _ _ future_port
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have cut57_three : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0 := by
    have link := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 3 (by
      rw [ports57.1]
      exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5)
    exact link.trans values.1
  exact ⟨w,x,d,e,{
    incoming := ⟨z55,x55,c55,p⟩
    future57 := future
    wcases := wcases
    xval := rfl
    dcut := p.moving.dcut
    ecut := ecut
    cut56_link := cut56_link
    q56 := q56
    q57 := q57
    fourth57 := small.1
    future_port := future_port
    cut57_three := cut57_three
    second61 := values.2.1
    third61 := values.2.2 }⟩

/-- The two accepted source56 branches now have the same small future on
actual57third7, with no extra width or source-prefix assumption. -/
theorem caps_phase57_seven_cut_zero_and_later
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hseven : (rows.getD (base+57) []).getD 2 0=7) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0 ∧
    (rows.getD (base+61) []).getD 1 0=6 ∧
    (rows.getD (base+61) []).getD 2 0∈[4,8,9] := by
  rcases Terminal53RemainingReturn.caps_phase56_six_or_fifteen_prefix
    width rows hc base hb with six | fifteen
  · exact Terminal56SixProfile.caps_phase56_six_complete_later width rows hc base hb six
  · obtain ⟨w,x,d,e,p⟩ := caps_phase56_fifteen_seven_profile width rows hc base hb fifteen hseven
    exact ⟨p.cut57_three,p.second61,p.third61⟩

theorem caps_phase57_phase61_correlation
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ((rows.getD (base+57) []).getD 2 0=5 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=1 ∧
      (rows.getD (base+61) []).getD 1 0=8) ∨
    ((rows.getD (base+57) []).getD 2 0=7 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0 ∧
      (rows.getD (base+61) []).getD 1 0=6) := by
  rcases Terminal56SixOrFifteen.caps_phase57_five_or_seven width rows hc base hb with five | seven
  · obtain ⟨z,x,w,c,d,p⟩ := Terminal56FifteenProfile.caps_phase57_five_correlated_profile
      width rows hc base hb five
    exact Or.inl ⟨five,p.cut57_three,p.second61⟩
  · have later := caps_phase57_seven_cut_zero_and_later width rows hc base hb seven
    exact Or.inr ⟨seven,later.1,later.2.1⟩

#print axioms caps_phase56_fifteen_seven_profile
#print axioms caps_phase57_seven_cut_zero_and_later
#print axioms caps_phase57_phase61_correlation
end W20ScalarT240.Terminal56FifteenSeven
