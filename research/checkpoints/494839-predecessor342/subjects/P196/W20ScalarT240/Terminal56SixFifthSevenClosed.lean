import P196.W20ScalarT240.Terminal56SixFifthSixClosedActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixFifthSevenClosed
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

private theorem fifth_seven_source (u c : Nat) (hu : u≤18) (hc : c≤1)
    (cut : (u+c)/10=0) (image : u%10+(u+c)%10=7) :
    u=3 ∧ c=1 := by
  omega

private theorem width_six (width : Nat) (hw6 : 6≤width) (hn7 : ¬7≤width) :
    width=6 := by
  omega

private theorem zero_cut_impossible (c : Nat) (hc : c≤1)
    (cut : (0+c)/10=1) : False := by
  omega

private theorem physical_fifth_three_invalid (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (cut : (scalar (base+55)+scalarCarry (base+55))/10=1)
    (image : scalar (base+55)%10+
      (scalar (base+55)+scalarCarry (base+55))%10=scalar (base+56)) : False := by
  rcases hb with rfl | rfl | rfl
  · have bad : (13 : Nat)=14 := image
    cases bad
  · have bad : (1 : Nat)=2 := image
    cases bad
  · have bad : (0 : Nat)=1 := cut
    cases bad

private theorem source55_fifth_three_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (h55 : (rows.getD (base+55) []).take 4=[7,6,3,5])
    (hcut : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0)
    (h7 : (rows.getD (base+56) []).getD 4 0=7) :
    (rows.getD (base+55) []).take 5=[7,6,3,5,3] ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1 := by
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
  have image7 : u.val%10+(u.val+f.val)%10=7 := image.symm.trans h7
  have link : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=
      (u.val+f.val)/10 := by
    simpa only [←fcut] using
      (highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 4 index)
  obtain ⟨hu,hf⟩ := fifth_seven_source u.val f.val
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ f.isLt) (link.symm.trans hcut) image7
  refine ⟨?_,fcut.symm.trans hf⟩
  simpa only [hu] using q55

private theorem high_at_six (q : List Nat) (inward : Nat) (hlen : q.length=6) :
    highCarryAt q inward 6=inward := by
  change (norm (q.drop 6).reverse inward).2=inward
  rw [←hlen,List.drop_length]
  rfl

private theorem physical_inlet (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (hw : width=6) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=scalarCarry t := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  exact high_at_six _ _ (ports.1.trans hw)

private theorem physical_value (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (hw : width=6) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 5 0=scalar t := by
  simpa only [tailDigit,hw] using caps_scalar_tail width rows hc t ht

private theorem width_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : width=6)
    (h55 : (rows.getD (base+55) []).take 5=[7,6,3,5,3])
    (hcut : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1) :
    False := by
  have hw6 : 6≤width := by simpa only [hw] using (Nat.le_refl 6)
  have ht55 := phase_lt base 55 hb (by decide)
  have ht56 := phase_lt base 56 hb (by decide)
  have ports := edge_ports width (base+55) _ _ (actual_edge width rows hc (base+55) ht55)
  have index : 5<(rows.getD (base+55) []).length := by
    rw [ports.1,hw]
    decide
  have value55 := physical_value width rows hc hw (base+55) ht55
  have value56 := physical_value width rows hc hw (base+56) ht56
  have inlet55 := physical_inlet width rows hc hw (base+55) ht55
  have cut : (scalar (base+55)+scalarCarry (base+55))/10=1 := by
    have linked := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 5 index
    rw [hcut,value55,inlet55] at linked
    exact linked.symm
  have q55 : (rows.getD (base+55) []).take 6=
      [7,6,3,5,3,scalar (base+55)] := by
    calc
      _ = (rows.getD (base+55) []).take 5 ++ [(rows.getD (base+55) []).getD 5 0] :=
        take_succ_getD _ 5 index
      _ = (rows.getD (base+55) []).take 5 ++ [scalar (base+55)] :=
        congrArg (fun n : Nat => (rows.getD (base+55) []).take 5 ++ [n]) value55
      _ = [7,6,3,5,3,scalar (base+55)] :=
        congrArg (fun q : List Nat => q ++ [scalar (base+55)]) h55
  obtain ⟨f,fcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have physicalF : f.val=scalarCarry (base+55) := fcut.trans inlet55
  change (rows.getD (base+56) []).take 6=
    (step 55 ((rows.getD (base+55) []).take 6) f.val).take 6 at out55
  rw [q55,physicalF] at out55
  have value := take_value _ ((step 55 [7,6,3,5,3,scalar (base+55)]
      (scalarCarry (base+55))).take 6) 6 5 (by decide) out55
  have image : scalar (base+55)%10+
      (scalar (base+55)+scalarCarry (base+55))%10=scalar (base+56) :=
    value.symm.trans value56
  exact physical_fifth_three_invalid base hb cut image

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ w x : Fin 19, ∃ d e a b : Fin 2,
    Terminal56SixIncoming.IncomingProfile rows base w x d e a b
  width_seven : 7≤width
  fifth56 : (rows.getD (base+56) []).getD 4 0=7
  q55five : (rows.getD (base+55) []).take 5=[7,6,3,5,3]
  cut55five : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1
  incoming : Terminal56SixFifthSixClosed.IncomingProfile width rows base

theorem caps_phase56_six_fifth_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h7 : (rows.getD (base+56) []).getD 4 0=7) :
    ActualProfile width rows base := by
  obtain ⟨w,x,d,e,a,b,prior⟩ := Terminal56SixIncoming.caps_phase56_six_incoming_profile
    width rows hc base hb h56
  have hw6 := Terminal56SixFifthThree.caps_phase56_six_width_six
    width rows hc base hb h56
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have cutFour : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 :=
    prior.bcut.symm.trans prior.bzero
  obtain ⟨q55five,cut55five⟩ := source55_fifth_three_one
    width rows hc base hb hw5 prior.q55 cutFour h7
  have hw7 : 7≤width := by
    by_cases h : 7≤width
    · exact h
    · exact False.elim (width_six_excluded width rows hc base hb
        (width_six width hw6 h) q55five cut55five)
  have incoming := Terminal56SixFifthSixClosed.caps_phase55_three_five_three_incoming
    width rows hc base hb hw7 h56 q55five
  exact {
    prior := ⟨w,x,d,e,a,b,prior⟩
    width_seven := hw7
    fifth56 := h7
    q55five := q55five
    cut55five := cut55five
    incoming := incoming }

theorem caps_phase56_six_fifth_seven_width
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h7 : (rows.getD (base+56) []).getD 4 0=7) : 7≤width :=
  (caps_phase56_six_fifth_seven_profile width rows hc base hb h56 h7).width_seven

theorem caps_phase56_six_fifth_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h7 : (rows.getD (base+56) []).getD 4 0=7) : False := by
  have p := caps_phase56_six_fifth_seven_profile width rows hc base hb h56 h7
  have ports := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  have index : 5<(rows.getD (base+55) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) p.width_seven
  have value : (rows.getD (base+55) []).getD 5 0=0 :=
    take_value _ [7,6,3,5,3,0] 6 5 (by decide) p.incoming.q55
  have linked := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 5 index
  have cut : (0+highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6)/10=1 := by
    simpa only [p.cut55five,value] using linked.symm
  exact zero_cut_impossible _ (ports.2.2.2.2.1 6) cut

private theorem three_to_two (x : Nat) (values : x∈[7,12,16])
    (not_seven : x≠7) : x∈[12,16] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
  rcases values with h | h | h
  · exact False.elim (not_seven h)
  · exact Or.inl h
  · exact Or.inr h

theorem caps_phase56_six_two_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0∈[12,16] := by
  have values := Terminal56SixFifthSixClosed.caps_phase56_six_three_fifths
    width rows hc base hb h56
  apply three_to_two _ values
  intro h7
  exact caps_phase56_six_fifth_seven_excluded width rows hc base hb h56 h7

#print axioms physical_fifth_three_invalid
#print axioms width_six_excluded
#print axioms caps_phase56_six_fifth_seven_profile
#print axioms caps_phase56_six_fifth_seven_width
#print axioms caps_phase56_six_fifth_seven_excluded
#print axioms caps_phase56_six_two_fifths
end W20ScalarT240.Terminal56SixFifthSevenClosed
