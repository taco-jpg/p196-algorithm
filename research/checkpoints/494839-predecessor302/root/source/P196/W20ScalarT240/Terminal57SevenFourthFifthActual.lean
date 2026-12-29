import P196.W20ScalarT240.Terminal57SevenFourthFifthAlgebra
import P196.W20ScalarT240.Terminal61SixFourFourthActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.Terminal13LowSevenNine

namespace W20ScalarT240.Terminal57SevenFourthFifth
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

private theorem selected_old (a y z e v t : Nat)
    (p : Terminal57SixtyFive.Selection57 9 7 a y z e v t) :
    a=1 ∧ y=6 ∧ z=4 ∧ e=0 ∧ v=13 ∧ t=0 := by
  simpa [Terminal57SixtyFive.Selection57] using p

private theorem later_upper (r a : Nat)
    (p : (r,a)∈[(1,0),(1,1),(2,0),(3,0),(3,1),(4,0),
      (5,1),(6,0),(6,1),(7,1),(8,0),(8,1)]) : r≤8 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  omega

/-- Complete original57 and corrected61 profiles are retained. The four new
cut5 inlets are distinct actual suffixes; no future selection is a premise. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior57 : Terminal57SixtyFive.Actual57Profile rows base 9
  later61 : ∃ r : Fin 19, ∃ A B C D : Fin 2,
    Terminal61SixFourFourth.ActualProfile rows base r A B C D
  zval : z.val=(rows.getD (base+57) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5
  q57 : (rows.getD (base+57) []).take 5=[8,9,7,7,z.val]
  q58 : (rows.getD (base+58) []).take 5=row58 z a
  q59 : (rows.getD (base+59) []).take 5=row59 z a b
  q60 : (rows.getD (base+60) []).take 5=row60 z a b c
  q61 : (rows.getD (base+61) []).take 4=row61 z a b c d
  entry61 : (rows.getD (base+61) []).take 3=[7,6,4]
  upper61 : (rows.getD (base+61) []).getD 3 0≤8
  cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1
  cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4=0
  cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4=1
  link57 : (z.val+a.val)/10=1
  scalar : Profile z.val a.val b.val c.val
    (row58 z a) (row59 z a b) (row60 z a b c) (row61 z a b c d)

theorem caps_phase57_seven_fourth_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,7]) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base z a b c d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have entry57 : (rows.getD (base+57) []).take 3=[8,9,7] := by
    have h := congrArg (List.take 3) hentry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4),List.take] using h
  have prior := Terminal57SixtyFive.caps_phase57_refined_profile
    width rows hc base hb 9 (Or.inr rfl) entry57
  have fourth57 : (rows.getD (base+57) []).getD 3 0=7 :=
    take_value _ _ 4 3 (by decide) hentry
  have old := prior.selection
  rw [fourth57] at old
  have selected := selected_old _ _ _ _ _ _ old
  obtain ⟨Y,Z,A0,B0,C0,D0,early61⟩ := prior.later61.earlier61
  have entry61 : (rows.getD (base+61) []).take 3=[7,6,4] := by
    have q := early61.prefix61
    rw [early61.second61_eq,early61.third61_eq,selected.2.1,selected.2.2.1] at q
    exact q
  obtain ⟨r,A,B,C,D,later61⟩ :=
    Terminal61SixFourFourth.caps_phase61_six_four_fourth_profile
      width rows hc base hb entry61
  have finite_upper := later_upper _ _
    (Terminal61SixFourFourth.profile_pairs _ _ _ _ _ _ _ _ later61.scalar)
  have upper61 : (rows.getD (base+61) []).getD 3 0≤8 := by
    rw [←later61.rval]
    exact finite_upper
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let z0 := (rows.getD (base+57) []).getD 4 0
  have raw57 : (rows.getD (base+57) []).take 5=[8,9,7,7,z0] := by
    calc
      _ = (rows.getD (base+57) []).take 4 ++ [z0] :=
        take_succ_getD _ 4 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [8,9,7,7,z0] := congrArg (fun q : List Nat => q ++ [z0]) hentry
  have zb : z0≤18 := ports57.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw57]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q57 : (rows.getD (base+57) []).take 5=[8,9,7,7,z.val] := raw57
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  have q58 : (rows.getD (base+58) []).take 5=row58 z a := by
    change (rows.getD (base+58) []).take 5=
      (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
    rw [q57] at out57
    exact out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have q59 : (rows.getD (base+59) []).take 5=row59 z a b := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  have q60 : (rows.getD (base+60) []).take 5=row60 z a b c := by
    change (rows.getD (base+60) []).take 5=
      (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have q61 : (rows.getD (base+61) []).take 4=row61 z a b c d := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
    rw [q60] at out60
    exact out60
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1 :=
    selected.1
  have rec57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=
      (z.val+a.val)/10 :=
    actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      4 hw5 _ q57 a acut
  have link57 : (z.val+a.val)/10=1 := rec57.symm.trans cut57
  have finite_entry : (row61 z a b c d).take 3=[7,6,4] := by
    have h := congrArg (List.take 3) q61
    have eq : (rows.getD (base+61) []).take 3=(row61 z a b c d).take 3 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using h
    exact eq.symm.trans entry61
  have value61 : (rows.getD (base+61) []).getD 3 0=(row61 z a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q61
  have finite_upper61 : (row61 z a b c d).getD 3 0≤8 := by
    rw [←value61]
    exact upper61
  have result := certificate z a b c d link57 finite_entry finite_upper61
  have rec59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    4 hw5 _ q59 c ccut
  have rec60 := actual_cut width rows hc (base+60) (phase_lt base 60 hb (by decide))
    4 hw5 _ q60 d dcut
  exact ⟨z,a,b,c,d,{
    prior57 := prior
    later61 := ⟨r,A,B,C,D,later61⟩
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    entry61 := entry61
    upper61 := upper61
    cut57 := cut57
    cut59 := rec59.trans result.1
    cut60 := rec60.trans result.2.1
    link57 := link57
    scalar := result.2.2 }⟩

theorem caps_phase57_seven_fourth_fifth_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,7]) :
    ((rows.getD (base+57) []).getD 4 0,
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)∈
      [(9,1),(10,0),(14,1)] := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase57_seven_fourth_fifth_profile width rows hc base hb hentry
  simpa only [p.zval,p.acut] using profile_pairs _ _ _ _ _ _ _ _ p.scalar

private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have h := a.isLt
  omega

private theorem phase58 (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+58-1=base+57 ∧
    (base+57+1)%240=base+58 ∧ (base+58+1)%240=base+59 ∧
    clock (base+58-1)=0 ∧ advance (base+58-1)≠1 ∧
    clock (base+58)=1 ∧ advance (base+58)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- Both traps use the same actual57/58 edges and the nonmoving target59
cut5. The shared scalar endpoint remains the one in the accepted adapter. -/
private theorem nine_opposite
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q57 : (rows.getD (base+57) []).take 5=[8,9,7,7,9])
    (q58 : (rows.getD (base+58) []).take 5=[16,18,14,15,9])
    (cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1)
    (b c : Fin 2)
    (bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5)
    (ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5) :
    (b.val=0 ∧ c.val=1) ∨ (b.val=1 ∧ c.val=0) := by
  obtain ⟨prev,nextA,nextB,clockA,advanceA,clockB,advanceB⟩ := phase58 base hb
  have edgeA0 := actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide))
  have edgeB0 := actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide))
  have edgeA : edgeB width (base+58-1) (rows.getD (base+57) [])
      (rows.getD (base+58) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB' : edgeB width (base+58) (rows.getD (base+58) [])
      (rows.getD (base+59) [])=true := by
    simpa only [nextB] using edgeB0
  have ports58 := edge_ports width (base+58) _ _ edgeB'
  have lowA : lowCarryAt (rows.getD (base+57) [])
      (leftLow (base+58-1) (cut (base+58-1))) 5=0 := by
    change (norm ((rows.getD (base+57) []).take 5)
      (leftLow (base+58-1) (cut (base+58-1)))).2=0
    rw [q57]
    rcases hb with rfl | rfl | rfl <;> decide
  have lowB : lowCarryAt (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 5=1 := by
    change (norm ((rows.getD (base+58) []).take 5)
      (leftLow (base+58) (cut (base+58)))).2=1
    rw [q58]
    rcases hb with rfl | rfl | rfl <;> decide
  have value58 : (rows.getD (base+58) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q58
  have digitB : highDigitAt (rows.getD (base+58) []) (scalarCarry (base+58)) 4=
      (9+b.val)%10 := by
    rw [highDigitAt_eq _ _ 4
      (by rw [ports58.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)]
    change ((rows.getD (base+58) []).getD 4 0+
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5)%10=_
    rw [value58,←bcut]
  rcases bit_cases b with b0 | b1
  · rcases bit_cases c with c0 | c1
    · have highB : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 :=
        bcut.symm.trans b0
      have highC : highCarryAt (rows.getD (base+59) [])
          (scalarCarry ((base+58+1)%240)) 5=0 := by
        simpa only [nextB] using ccut.symm.trans c0
      exact False.elim (ShiftedColumnDualTrap.shifted_no_dual_trap
        width (base+58) (rows.getD (base+57) []) (rows.getD (base+58) [])
        (rows.getD (base+59) []) edgeA edgeB' clockA advanceA clockB advanceB
        5 (by decide) hw lowB highB highC (by simpa only [b0] using digitB))
    · exact Or.inl ⟨b0,c1⟩
  · rcases bit_cases c with c0 | c1
    · exact Or.inr ⟨b1,c0⟩
    · have highA : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+58-1)) 5=1 := by
        simpa only [prev] using cut57
      have highB : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 :=
        bcut.symm.trans b1
      have highC : highCarryAt (rows.getD (base+59) [])
          (scalarCarry ((base+58+1)%240)) 5=1 := by
        simpa only [nextB] using ccut.symm.trans c1
      exact False.elim (Terminal13LowSevenNine.shifted_no_high_dead_end
        width (base+58) (rows.getD (base+57) []) (rows.getD (base+58) [])
        (rows.getD (base+59) []) edgeA edgeB' clockA advanceA clockB advanceB
        5 (by decide) hw lowA highA lowB highB highC (by simpa only [b1] using digitB))

theorem caps_phase57_seven_fourth_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,7])
    (h9 : (rows.getD (base+57) []).getD 4 0=9) :
    (highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1) ∨
    (highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0) := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase57_seven_fourth_fifth_profile width rows hc base hb hentry
  have z9 : z.val=9 := p.zval.trans h9
  have scalar := profile_nine_rows _ _ _ _ _ _ _ _ p.scalar z9
  have q57 : (rows.getD (base+57) []).take 5=[8,9,7,7,9] := by
    simpa only [z9] using p.q57
  have q58 : (rows.getD (base+58) []).take 5=[16,18,14,15,9] :=
    p.q58.trans scalar.2.1
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 :=
    p.acut.symm.trans scalar.1
  have opposite := nine_opposite width rows hc base hb (caps_width_five width rows hc)
    q57 q58 cut57 b c p.bcut p.ccut
  simpa only [p.bcut,p.ccut] using opposite

private theorem later_small_cut
    (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c h q62 q63 q64 q65)
    (hr : r=5 ∨ r=6) : h=0 := by
  rcases p with p | p | p | p | p | p
  · exact p.2.2.1
  · exact p.2.2.1
  · exact p.2.2.1
  · rcases p.1 with ⟨rr,_⟩ | ⟨rr,_⟩ <;> omega
  · rcases p.1 with ⟨rr,_⟩ | ⟨rr,_⟩ <;> omega
  · rcases p.1 with ⟨rr,_⟩ | ⟨rr,_⟩ <;> omega

private theorem later_seven_cut
    (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c h q62 q63 q64 q65)
    (hr : r=7) : h=1 := by
  rcases p with p | p | p | p | p | p
  · rcases p.1 with ⟨rr,_⟩ | ⟨rr,_⟩ <;> omega
  · rcases p.1 with ⟨rr,_⟩ | ⟨rr,_⟩ <;> omega
  · rcases p.1 with ⟨rr,_⟩ | ⟨rr,_⟩ <;> omega
  · exact p.2.2.1
  · exact p.2.2.1
  · exact p.2.2.1

private theorem later_nine_cut
    (r a c61 h b c : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c61 h q62 q63 q64 q65)
    (hr : r=5+2*b+c) (ports : (b=0 ∧ c=1) ∨ (b=1 ∧ c=0)) :
    h=b := by
  rcases ports with ⟨b0,c1⟩ | ⟨b1,c0⟩
  · have r6 : r=6 := by omega
    exact (later_small_cut _ _ _ _ _ _ _ _ p (Or.inr r6)).trans b0.symm
  · have r7 : r=7 := by omega
    exact (later_seven_cut _ _ _ _ _ _ _ _ p r7).trans b1.symm

theorem caps_phase57_seven_fourth_nine_cut64_eq
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 4=[8,9,7,7])
    (h9 : (rows.getD (base+57) []).getD 4 0=9) :
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5 := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase57_seven_fourth_fifth_profile width rows hc base hb hentry
  have z9 : z.val=9 := p.zval.trans h9
  have scalar := profile_nine_rows _ _ _ _ _ _ _ _ p.scalar z9
  have q61 : (rows.getD (base+61) []).take 4=[7,6,4,5+2*b.val+c.val] :=
    p.q61.trans scalar.2.2.2.2
  have value61 : (rows.getD (base+61) []).getD 3 0=5+2*b.val+c.val :=
    take_value _ _ 4 3 (by decide) q61
  have actual_ports := caps_phase57_seven_fourth_nine_ports width rows hc base hb hentry h9
  have ports : (b.val=0 ∧ c.val=1) ∨ (b.val=1 ∧ c.val=0) := by
    simpa only [p.bcut,p.ccut] using actual_ports
  obtain ⟨r,A,B,C,D,later⟩ := p.later61
  have rr : r.val=5+2*b.val+c.val := later.rval.trans value61
  have cut := later_nine_cut _ _ _ _ _ _ _ _ _ _ later.scalar rr ports
  exact cut.trans p.bcut

#print axioms caps_phase57_seven_fourth_fifth_profile
#print axioms caps_phase57_seven_fourth_fifth_pairs
#print axioms caps_phase57_seven_fourth_nine_ports
#print axioms caps_phase57_seven_fourth_nine_cut64_eq
end W20ScalarT240.Terminal57SevenFourthFifth
