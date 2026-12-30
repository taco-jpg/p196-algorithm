import P196.W20ScalarT240.Terminal61FourteenEightFourClosedAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightSixtyFiveActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal61FourteenEightFourClosed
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

theorem caps_phase65_thirteen_eight_ten_four_cut5_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,4]) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0 := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have entry4 : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take] using cropped
  obtain ⟨w,a,b,c,d,p⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb entry4
  have wfour : w.val=4 := p.wval.trans (take_value _ _ 5 4 (by decide) entry)
  have ew : w=(4 : Fin 19) := Fin.ext wfour
  obtain ⟨v,A,B,C,D,earlier⟩ := p.prior
  have rec68 := actual_cut width rows hc (base+68)
    (phase_lt base 68 hb (by decide)) 4 hw5 _ p.q68 d p.dcut
  have last : ((Terminal65ThirteenEightTenFifth.row68 w a b c).getD 4 0+d.val)/10=1 :=
    rec68.symm.trans (earlier.trace.dcut.symm.trans earlier.selected.2.2.1)
  have azero := ten_four_cut_zero a b c d (by simpa only [ew] using last)
  exact p.acut.symm.trans azero

private theorem moving64_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+64) []).take 6=[15,9,3,14,14,9])
    (cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0)
    (cut65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0) :
    False := by
  have facts63 := phase_facts base 63 hb (by decide)
  have facts64 := phase_facts base 64 hb (by decide)
  have edge64 : edgeB width (base+64) (rows.getD (base+64) [])
      (rows.getD (base+65) [])=true := by
    simpa only [facts64.2.1] using
      actual_edge width rows hc (base+64) facts64.1
  have ports64 := edge_ports width (base+64) _ _ edge64
  have index5 : 5<(rows.getD (base+64) []).length := by
    rw [ports64.1]
    omega
  have index4 : 4<(rows.getD (base+64) []).length := by omega
  have fifth : (rows.getD (base+64) []).getD 4 0=14 :=
    take_value _ _ 6 4 (by decide) entry
  have sixth : (rows.getD (base+64) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) entry
  have low5 : lowCarryAt (rows.getD (base+64) [])
      (leftLow (base+64) (cut (base+64))) 5=1 := by
    rw [lowCarryAt_succ _ _ 4 index4,fifth]
    have lowBound := ports64.2.2.2.1 4
    omega
  have low6 : lowCarryAt (rows.getD (base+64) [])
      (leftLow (base+64) (cut (base+64))) 6=1 := by
    rw [lowCarryAt_succ _ _ 5 index5,sixth,low5]
  have previous : highDigitAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 index5,sixth,cut64]
  have edge63 : edgeB width (base+64-1) (rows.getD (base+63) [])
      (rows.getD (base+64) [])=true := by
    have time : base+64-1=base+63 := by omega
    rw [time]
    simpa only [facts63.2.1] using
      actual_edge width rows hc (base+63) facts63.1
  have clock63 : clock (base+64-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance63 : advance (base+64-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock64 : clock (base+64)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance64 : advance (base+64)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+64)
    (rows.getD (base+63) []) (rows.getD (base+64) []) (rows.getD (base+65) [])
    edge63 edge64 clock63 advance63 clock64 advance64 6 (by decide) hw6
    low6 cut64 (by simpa only [facts64.2.1] using cut65) previous

theorem profile_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (p : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (hFour : (rows.getD (base+65) []).getD 4 0=4) : False := by
  have image : (u.val+1)%10+4+(u.val+D.val)/10=4 := by
    rw [←p.cut64]
    exact p.fifth65.symm.trans hFour
  obtain ⟨uNine,Dzero⟩ := source_nine u.val D.val
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ D.isLt) image
  have entry64 : (rows.getD (base+64) []).take 6=[15,9,3,14,14,9] := by
    simpa only [uNine] using p.q64
  have cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0 :=
    p.Dcut.symm.trans Dzero
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.prior.width_seven
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (phase_lt base 65 hb (by decide)))
  have entry65 : (rows.getD (base+65) []).take 5=[5,13,8,10,4] := by
    calc
      _ = (rows.getD (base+65) []).take 4 ++
          [(rows.getD (base+65) []).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports65.1]; omega)
      _ = [5,13,8,10] ++ [4] :=
        congrArg₂ List.append p.q65four (congrArg (fun n : Nat => [n]) hFour)
      _ = [5,13,8,10,4] := rfl
  have cut65 := caps_phase65_thirteen_eight_ten_four_cut5_zero
    width rows hc base hb entry65
  exact moving64_nine_excluded width rows hc base hb hw6 entry64 cut64 cut65

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal61FourteenEightSixtyFive.OriginalProfile width rows base
  fifth65 : (rows.getD (base+65) []).getD 4 0∈[6,7,8,9]

theorem caps_phase56_six_sixteen_sixteen_two_four_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    OriginalProfile width rows base := by
  have original :=
    Terminal61FourteenEightSixtyFive.caps_phase56_six_sixteen_sixteen_two_sixty_five_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,x,a,b,c,d,k,u,D,p⟩ := original.future
  have notFour : (rows.getD (base+65) []).getD 4 0≠4 := by
    intro h
    exact profile_four_excluded width rows hc base hb w x a b c d k u D p h
  obtain ⟨v,A,B,C,E,later⟩ := p.later
  have selected : (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8,9] := by
    simpa only [later.wval] using later.selected
  have lower : 4≤(rows.getD (base+65) []).getD 4 0 := by
    have image := p.fifth65
    omega
  have narrowed : (rows.getD (base+65) []).getD 4 0∈[6,7,8,9] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected ⊢
    omega
  exact { prior := original, fifth65 := narrowed }

theorem caps_phase56_six_sixteen_sixteen_two_four_closed_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    (rows.getD (base+65) []).take 4=[5,13,8,10] ∧
      (rows.getD (base+65) []).getD 4 0∈[6,7,8,9] := by
  have p := caps_phase56_six_sixteen_sixteen_two_four_closed_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,x,a,b,c,d,k,u,D,q⟩ := p.prior.future
  exact ⟨q.q65four,p.fifth65⟩

#print axioms caps_phase65_thirteen_eight_ten_four_cut5_zero
#print axioms profile_four_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_four_closed_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_four_closed_values
end W20ScalarT240.Terminal61FourteenEightFourClosed
