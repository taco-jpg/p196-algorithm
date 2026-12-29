import P196.W20ScalarT240.Terminal56SixSixteenSixteenCut58Algebra
import P196.W20ScalarT240.Terminal57EightHighCarryProjectionActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenIncomingActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenCut58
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


/-- This generic attachment preserves the three actual, distinct
cut6 witnesses while applying all three cut5 equations. -/
theorem caps_phase57_fourteen_three_high_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+57) []).take 5=[8,9,7,8,14])
    (h57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1)
    (h58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1)
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1) :
    (rows.getD (base+57) []).getD 5 0=18 := by
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let k0 := (rows.getD (base+57) []).getD 5 0
  have raw57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,k0] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [k0] :=
        take_succ_getD _ 5 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
      _ = [8,9,7,8,14,k0] := by rw [entry]; rfl
  have kb : k0≤18 := ports57.2.2.1 k0
    (List.mem_of_mem_take (by rw [raw57]; simp))
  let k : Fin 19 := ⟨k0,Nat.lt_succ_of_le kb⟩
  have q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,k.val] := raw57
  obtain ⟨e,ecut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58 : (rows.getD (base+58) []).take 6=row58 k e := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) e.val).take 6 at out57
    simpa only [q57,row58] using out57
  obtain ⟨f,fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 k e f := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) f.val).take 6 at out58
    simpa only [q58,row59] using out58
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+59) [])
      (scalarCarry (base+59)) 6,
    Nat.lt_succ_of_le (ports59.2.2.2.2.1 6)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+59) [])
      (scalarCarry (base+59)) 6 := rfl
  have first : (k.val+e.val)/10=1 :=
    (actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      5 hw6 _ q57 e ecut).symm.trans h57
  have second : ((row58 k e).getD 5 0+f.val)/10=1 :=
    (actual_cut width rows hc (base+58) (phase_lt base 58 hb (by decide))
      5 hw6 _ q58 f fcut).symm.trans h58
  have third : ((row59 k e f).getD 5 0+g.val)/10=1 :=
    (actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
      5 hw6 _ q59 g gcut).symm.trans h59
  exact (three_high k e f g first second third).1

theorem caps_phase56_six_sixteen_sixteen_cut58_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal57EightHighCarryProjection.caps_phase56_six_sixteen_high_carry_profile
      width rows hc base hb h56 h16
  have source := source_sixteen _ _ _ _ p.prior.sixth_port
    (p.prior.uval.trans hSixteen)
  have entry : (rows.getD (base+57) []).take 5=[8,9,7,8,14] := by
    simpa only [source.1] using p.prior.q57
  have h57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 :=
    p.prior.acut.symm.trans source.2
  have h59 := p.eleven_sixteen (Or.inr hSixteen)
  have upper := Terminal56SixSixteenSixteenIncoming.caps_phase56_six_sixteen_sixteen_sixth57_upper
    width rows hc base hb h56 h16 hSixteen
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  have bound := ports58.2.2.2.2.1 5
  by_cases hn : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0
  · exact hn
  have h58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 := by omega
  have eighteen := caps_phase57_fourteen_three_high_cuts width rows hc base hb
    (Nat.le_trans (by decide : 6≤7) p.prior.width_seven) entry h57 h58 h59
  omega

/-- The complete high61 history is retained in the returned witness.
The new incoming supplier is used without any extra caller premise. -/
theorem caps_phase56_six_sixteen_sixteen_cut58_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    ∃ (u y : Fin 19) (t a b c d e f g h : Fin 2),
      Terminal57EightHighCarryProjection.ActualProfile width rows base u y t a b c d e f g h ∧
      b.val=0 ∧ c.val=1 ∧ (rows.getD (base+61) []).take 4=[7,6,8,14] := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal57EightHighCarryProjection.caps_phase56_six_sixteen_high_carry_profile
      width rows hc base hb h56 h16
  have source := source_sixteen _ _ _ _ p.prior.sixth_port
    (p.prior.uval.trans hSixteen)
  have cut58 := caps_phase56_six_sixteen_sixteen_cut58_zero
    width rows hc base hb h56 h16 hSixteen
  have bv : b.val=0 := p.prior.bcut.trans cut58
  have cv : c.val=1 := p.prior.ccut.trans (p.eleven_sixteen (Or.inr hSixteen))
  have ey : y=(14 : Fin 19) := Fin.ext source.1
  have ea : a=(1 : Fin 2) := Fin.ext source.2
  have eb : b=(0 : Fin 2) := Fin.ext bv
  have ec : c=(1 : Fin 2) := Fin.ext cv
  refine ⟨u,y,t,a,b,c,d,e,f,g,h,p,bv,cv,?_⟩
  rw [p.prior.q61,ey,ea,eb,ec]
  exact future_fourteen d

theorem caps_phase56_six_sixteen_sixteen_future61
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+61) []).take 4=[7,6,8,14] := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p,_,_,future⟩ :=
    caps_phase56_six_sixteen_sixteen_cut58_profile width rows hc base hb h56 h16 hSixteen
  exact future

#print axioms caps_phase57_fourteen_three_high_cuts
#print axioms caps_phase56_six_sixteen_sixteen_cut58_zero
#print axioms caps_phase56_six_sixteen_sixteen_cut58_profile
#print axioms caps_phase56_six_sixteen_sixteen_future61
end W20ScalarT240.Terminal56SixSixteenSixteenCut58
