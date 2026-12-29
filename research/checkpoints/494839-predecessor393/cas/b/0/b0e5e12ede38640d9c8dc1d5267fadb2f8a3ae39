import P196.W20ScalarT240.Terminal57FiveHighFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveGlobalActual
import P196.W20ScalarT240.Terminal61EightTwelveEighteenActual

namespace W20ScalarT240.Terminal57FiveHighFifth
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

private theorem dead_cuts (w a c v z : Nat)
    (h : Terminal57FiveHigh.Selection w a c v z)
    (bad : (w=13 ∧ a=1) ∨ (w=18 ∧ a=0)) : c=0 ∧ v=9 := by
  have oldBad : (w-10=3 ∧ a=1) ∨ (w-10=8 ∧ a=0) := by omega
  have old := Terminal57NineOne.dead_of_selection (w-10) a c v z h.2 oldBad
  exact ⟨old.1,old.2.1⟩

private theorem remaining_pairs (w a c v z : Nat)
    (h : Terminal57FiveHigh.Selection w a c v z)
    (notBad : ¬ ((w=13 ∧ a=1) ∨ (w=18 ∧ a=0))) :
    (w,a)∈[(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)] := by
  obtain ⟨lower,old⟩ := h
  simp only [Terminal57NineOne.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at old
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases old with h | h | h | h | h | h | h | h | h | h
  all_goals omega

theorem caps_phase57_five_dead_arms_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (bad : ((rows.getD (base+57) []).getD 3 0=13 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) ∨
      ((rows.getD (base+57) []).getD 3 0=18 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0)) : False := by
  have global := Terminal57FiveGlobal.caps_phase57_five_profile width rows hc base hb hfive
  obtain ⟨w,A,B,C,D,p⟩ := global.forward
  have selectedBad : (w.val=13 ∧ A.val=1) ∨ (w.val=18 ∧ A.val=0) := by
    simpa only [p.wval,p.acut] using bad
  have zeros := dead_cuts _ _ _ _ _ p.selection selectedBad
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4=0 :=
    p.ccut.symm.trans zeros.1
  have cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4=0 :=
    p.dcut.symm.trans (p.last_zero zeros.2)
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x0 := (rows.getD (base+57) []).getD 4 0
  have q57raw : (rows.getD (base+57) []).take 5=[8,9,5,w.val,x0] := by
    calc
      _ = (rows.getD (base+57) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw5)
      _ = [8,9,5,w.val,x0] := congrArg (fun q : List Nat => q ++ [x0]) p.q57
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [q57raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q57 : (rows.getD (base+57) []).take 5=[8,9,5,w.val,x.val] := q57raw
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  have q58 : (rows.getD (base+58) []).take 5=row58 w.val x a := by
    change (rows.getD (base+58) []).take 5=
      (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
    simpa only [q57,row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have q59 : (rows.getD (base+59) []).take 5=row59 w.val x a b := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
    simpa only [q58,row59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  have q60 : (rows.getD (base+60) []).take 5=row60 w.val x a b c := by
    change (rows.getD (base+60) []).take 5=
      (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
    simpa only [q59,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have q61 : (rows.getD (base+61) []).take 4=row61 w.val x a b c d := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
    simpa only [q60,row61] using out60
  have link57 := actual_cut4 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw5 _ q57 a acut
  have first : (x.val+a.val)/10=A.val := link57.symm.trans p.acut.symm
  have newBad : (w.val=13 ∧ (x.val+a.val)/10=1) ∨
      (w.val=18 ∧ (x.val+a.val)/10=0) := by rw [first]; exact selectedBad
  have link59 := actual_cut4 width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) hw5 _ q59 c ccut
  have link60 := actual_cut4 width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) hw5 _ q60 d dcut
  have result := fifth_certificate w.val x a b c d newBad
    (link59.symm.trans cut59) (link60.symm.trans cut60)
  exact Terminal61EightTwelveEighteen.caps_phase61_eight_twelve_eighteen_excluded
    width rows hc base hb (q61.trans result.2.2.2.2)

/-- The full incoming/forward profile is preserved alongside the reduced pairs. -/
theorem caps_phase57_five_remaining_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    Terminal57FiveGlobal.ActualProfile rows base ∧
    ((rows.getD (base+57) []).getD 3 0,
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)∈
      [(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)] := by
  have global := Terminal57FiveGlobal.caps_phase57_five_profile width rows hc base hb hfive
  obtain ⟨w,a,b,c,d,p⟩ := global.forward
  have notBad : ¬ ((w.val=13 ∧ a.val=1) ∨ (w.val=18 ∧ a.val=0)) := by
    intro h
    apply caps_phase57_five_dead_arms_excluded width rows hc base hb hfive
    simpa only [p.wval,p.acut] using h
  have pairs := remaining_pairs _ _ _ _ _ p.selection notBad
  exact ⟨global,by simpa only [p.wval,p.acut] using pairs⟩

theorem caps_phase57_five_remaining_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    (rows.getD (base+57) []).getD 3 0∈[10,11,13,15,17] ∧
    ((rows.getD (base+57) []).getD 3 0=13 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) := by
  have pairs := (caps_phase57_five_remaining_profile width rows hc base hb hfive).2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs ⊢
  omega

#print axioms caps_phase57_five_dead_arms_excluded
#print axioms caps_phase57_five_remaining_profile
#print axioms caps_phase57_five_remaining_values
end W20ScalarT240.Terminal57FiveHighFifth

