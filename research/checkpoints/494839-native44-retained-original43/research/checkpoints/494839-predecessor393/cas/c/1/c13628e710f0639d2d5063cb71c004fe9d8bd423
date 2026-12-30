import P196.W20ScalarT240.Terminal61SixFourSevenFifthAlgebra
import P196.W20ScalarT240.Terminal61SixFourFourthActual

namespace W20ScalarT240.Terminal61SixFourSevenFifth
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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c : Fin 2) : Prop where
  prior : ∃ r : Fin 19, ∃ A B C D : Fin 2,
    Terminal61SixFourFourth.ActualProfile rows base r A B C D
  xval : x.val=(rows.getD (base+61) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5
  q61 : (rows.getD (base+61) []).take 5=[7,6,4,7,x.val]
  q62 : (rows.getD (base+62) []).take 5=row62 x a
  q63 : (rows.getD (base+63) []).take 5=row63 x a b
  cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1
  cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=1
  link61 : (x.val+a.val)/10=1
  link63 : ((row63 x a b).getD 4 0+c.val)/10=1
  lower : 11≤x.val

/-- The original caps/base caller supplies the width bound and all actual
inlets internally. The accepted fourth profile remains in the result. -/
theorem caps_phase61_six_four_seven_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,7]) :
    ∃ x : Fin 19, ∃ a b c : Fin 2, ActualProfile rows base x a b c := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have entry3 : (rows.getD (base+61) []).take 3=[7,6,4] := by
    have cropped := congrArg (List.take 3) hentry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4),List.take] using cropped
  obtain ⟨r,A,B,C,D,p⟩ :=
    Terminal61SixFourFourth.caps_phase61_six_four_fourth_profile
      width rows hc base hb entry3
  have r7 : r.val=7 := p.rval.trans
    (take_value _ [7,6,4,7] 4 3 (by decide) hentry)
  have ports := profile_seven_ports _ _ _ _ _ _ _ _ p.scalar r7
  have cut61 : highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 4=1 := p.acut.symm.trans ports.1
  have cut63 : highCarryAt (rows.getD (base+63) [])
      (scalarCarry (base+63)) 4=1 := p.ccut.symm.trans ports.2
  have source := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let x0 := (rows.getD (base+61) []).getD 4 0
  have raw61 : (rows.getD (base+61) []).take 5=[7,6,4,7,x0] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by
          rw [source.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [7,6,4,7,x0] := by rw [hentry]; rfl
  have xb : x0≤18 := source.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw61]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q61 : (rows.getD (base+61) []).take 5=[7,6,4,7,x.val] := raw61
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (rows.getD (base+62) []).take 5=row62 x a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    simpa only [q61,row62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (rows.getD (base+63) []).take 5=row63 x a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    simpa only [q62,row63] using out62
  obtain ⟨c,ccut,_out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 4 hw5 _ q61 a acut
  have link61 : (x.val+a.val)/10=1 := rec61.symm.trans cut61
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 4 hw5 _ q63 c ccut
  have link63 : ((row63 x a b).getD 4 0+c.val)/10=1 := rec63.symm.trans cut63
  exact ⟨x,a,b,c,{
    prior := ⟨r,A,B,C,D,p⟩
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    q61 := q61
    q62 := q62
    q63 := q63
    cut61 := cut61
    cut63 := cut63
    link61 := link61
    link63 := link63
    lower := certificate x a b c link61 link63 }⟩

theorem caps_phase61_six_four_seven_fifth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,7]) :
    11≤(rows.getD (base+61) []).getD 4 0 := by
  obtain ⟨x,a,b,c,p⟩ :=
    caps_phase61_six_four_seven_fifth_profile width rows hc base hb hentry
  simpa only [p.xval] using p.lower

#print axioms caps_phase61_six_four_seven_fifth_profile
#print axioms caps_phase61_six_four_seven_fifth_lower
end W20ScalarT240.Terminal61SixFourSevenFifth
