import P196.W20ScalarT240.Terminal56SixFifteenFourClosedAlgebra
import P196.W20ScalarT240.Terminal56SixFourHigh59Actual

namespace W20ScalarT240.Terminal56SixFifteenFourClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal56SixFourHigh59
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


private theorem quotient_zero_upper (x a : Nat) (h : (x+a)/10=0) : x≤9 := by
  omega

private theorem bounds_conflict (x : Nat) (hlo : 7≤x) (hhi : x≤6) : False := by
  omega

/-- The retained source54 fifth4/13 premise supplies the incoming lower
bound. No phase59 high-cut premise is used in this whole source56 arm. -/
theorem caps_phase56_six_fifteen_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (hfour : (rows.getD (base+56) []).getD 5 0=4) : False := by
  have hw7 := Terminal56SixSixth.caps_phase56_six_sixth_width_seven
    width rows hc base hb h56 (Or.inr h15)
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    Terminal55ThreeFiveSeven.caps_phase56_six_fifteen_refined_profile
      width rows hc base hb h56 h15
  have y4 : y.val=4 := p.prior.yval.trans hfour
  have shape := profile_four _ _ _ _ p.prior.scalar y4
  have cut57five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 :=
    p.prior.later.acut.symm.trans shape.1
  have image : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=4 :=
    (take_value _ ((step 55 [7,6,3,5,7,v.val] f.val).take 6) 6 5
      (by decide) p.q56).symm.trans hfour
  obtain ⟨v12,f0⟩ := tail_inverse v f p.link55 image
  have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,7,12] := by
    simpa only [v12] using p.q55
  have cut55six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 :=
    p.fcut.symm.trans f0
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let uv := (rows.getD (base+55) []).getD 6 0
  have sevenRaw : (rows.getD (base+55) []).take 7=[7,6,3,5,7,12,uv] := by
    calc
      _ = (rows.getD (base+55) []).take 6 ++ [uv] :=
        take_succ_getD _ 6 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
      _ = [7,6,3,5,7,12,uv] :=
        congrArg (fun q : List Nat => q ++ [uv]) q55six
  have ub : uv≤18 := ports55.2.2.1 uv
    (List.mem_of_mem_take (by rw [sevenRaw]; simp))
  let u : Fin 19 := ⟨uv,Nat.lt_succ_of_le ub⟩
  have q55seven : (rows.getD (base+55) []).take 7=[7,6,3,5,7,12,u.val] := sevenRaw
  obtain ⟨j,jcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  have q56seven : (rows.getD (base+56) []).take 7=row56seven u j := by
    change (rows.getD (base+56) []).take 7=
      (step 55 ((rows.getD (base+55) []).take 7) j.val).take 7 at out55
    simpa only [q55seven,row56seven] using out55
  obtain ⟨k,kcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57six : (rows.getD (base+57) []).take 6=row57six u j k := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) k.val).take 6 at out56
    simpa only [q56seven,row57six] using out56
  have gate55 : (u.val+j.val)/10=0 := by
    have rec := actual_cut width rows hc (base+55)
      (phase_lt base 55 hb (by decide)) 6 hw7 _ q55seven j jcut
    change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=
      (u.val+j.val)/10 at rec
    exact rec.symm.trans cut55six
  obtain ⟨a,acut,_out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have gate57 : ((row57six u j k).getD 5 0+a.val)/10=0 :=
    (actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      5 hw6 _ q57six a acut).symm.trans cut57five
  have small57 : (row57six u j k).getD 5 0≤9 :=
    quotient_zero_upper _ a.val gate57
  have upper : u.val≤6 := seventh_upper_of_small57 u j k gate55 small57
  have value55 : (rows.getD (base+55) []).getD 5 0=12 :=
    take_value _ [7,6,3,5,7,12] 6 5 (by decide) q55six
  have lower := caps_phase55_twelve_seventh_lower width rows hc base hb
    hw7 p.fifth54 value55
  exact bounds_conflict u.val lower upper

theorem caps_phase56_six_fifteen_remaining
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15) :
    ((rows.getD (base+56) []).getD 5 0=3 ∨
      (rows.getD (base+56) []).getD 5 0=8) ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=0 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    Terminal55ThreeFiveSeven.caps_phase56_six_fifteen_refined_profile
      width rows hc base hb h56 h15
  have hn : y.val≠4 := by
    intro h4
    exact caps_phase56_six_fifteen_four_excluded width rows hc base hb h56 h15
      (p.prior.yval.symm.trans h4)
  have residual := selected_not_four _ _ _ p.selected hn
  refine ⟨?_,residual.2.1,p.prior.later.acut.symm.trans residual.2.2⟩
  rcases residual.1 with h3 | h8
  · exact Or.inl (p.prior.yval.symm.trans h3)
  · exact Or.inr (p.prior.yval.symm.trans h8)

#print axioms caps_phase56_six_fifteen_four_excluded
#print axioms caps_phase56_six_fifteen_remaining
end W20ScalarT240.Terminal56SixFifteenFourClosed
