import P196.W20ScalarT240.Terminal56SixSixthAlgebra
import P196.W20ScalarT240.Terminal56SixFifthThreeActual
import P196.W20ScalarT240.Terminal57SevenFourthFifthActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixth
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


private theorem source_choice (x : Nat) (hx : x=6 ∨ x=15) :
    ∃ i : Fin 2, x=6+9*i.val := by
  rcases hx with rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) : Prop where
  incoming : ∃ w x : Fin 19, ∃ d e a b : Fin 2,
    Terminal56SixIncoming.IncomingProfile rows base w x d e a b ∧
      x.val=6+9*i.val
  source_fifth : (rows.getD (base+56) []).getD 4 0=6+9*i.val
  yval : y.val=(rows.getD (base+56) []).getD 5 0
  gcut : g.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  later : Terminal57SevenFourthFifth.ActualProfile rows base z A B C D
  q56 : (rows.getD (base+56) []).take 6=[14,12,6,10,6+9*i.val,y.val]
  q57 : (rows.getD (base+57) []).take 5=row57 i y g
  link56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=
    (y.val+g.val)/10
  scalar : Profile y.val
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5)
    A.val (row57 i y g)

/-- The complete incoming56 and later57 witnesses share the original caps
rows. No width or new carry premise is added to the caller. -/
theorem caps_phase56_six_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hx : (rows.getD (base+56) []).getD 4 0=6 ∨
      (rows.getD (base+56) []).getD 4 0=15) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2,
      ActualProfile rows base i y z g A B C D := by
  have hw6 := Terminal56SixFifthThree.caps_phase56_six_width_six width rows hc base hb h56
  obtain ⟨w,x,d,e,a,b,prior⟩ :=
    Terminal56SixIncoming.caps_phase56_six_incoming_profile width rows hc base hb h56
  have xchoice : x.val=6 ∨ x.val=15 := by
    rw [prior.original.xval]
    exact hx
  obtain ⟨i,xi⟩ := source_choice x.val xchoice
  have entry57 : (rows.getD (base+57) []).take 4=[8,9,7,7] :=
    prior.original.q57four.trans
      (source_seven _ _ _ _ _ prior.original.selection xchoice)
  obtain ⟨z,A,B,C,D,later⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb entry57
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  let yv := (rows.getD (base+56) []).getD 5 0
  have sixRaw : (rows.getD (base+56) []).take 6=[14,12,6,10,x.val,yv] := by
    calc
      _ = (rows.getD (base+56) []).take 5 ++ [yv] :=
        take_succ_getD _ 5 (by
          rw [ports56.1]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
      _ = [14,12,6,10,x.val,yv] := by
        rw [prior.original.q56five,prior.wten]
        rfl
  have ybound : yv≤18 := ports56.2.2.1 yv
    (List.mem_of_mem_take (by rw [sixRaw]; simp))
  let y : Fin 19 := ⟨yv,Nat.lt_succ_of_le ybound⟩
  have six : (rows.getD (base+56) []).take 6=[14,12,6,10,6+9*i.val,y.val] := by
    rw [←xi]
    exact sixRaw
  obtain ⟨g,gcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  have q57 : (rows.getD (base+57) []).take 5=row57 i y g := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) g.val).take 5 at out56
    rw [six] at out56
    exact out56
  have imageValue : (row57 i y g).getD 4 0=z.val :=
    (take_value _ _ 5 4 (by decide) q57).symm.trans later.zval.symm
  have chosen : ((row57 i y g).getD 4 0,A.val)∈[(9,1),(10,0),(14,1)] := by
    rw [imageValue]
    exact Terminal57SevenFourthFifth.profile_pairs _ _ _ _ _ _ _ _ later.scalar
  have finite := certificate i y g A chosen
  have link := actual_cut width rows hc (base+56) (phase_lt base 56 hb (by decide))
    5 hw6 _ six g gcut
  change highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=
    (y.val+g.val)/10 at link
  refine ⟨i,y,z,g,A,B,C,D,{
    incoming := ⟨w,x,d,e,a,b,prior,xi⟩
    source_fifth := prior.original.xval.symm.trans xi
    yval := rfl
    gcut := gcut
    later := later
    q56 := six
    q57 := q57
    link56 := link
    scalar := ?_ }⟩
  rw [link]
  exact finite

theorem caps_phase56_six_sixth_triples
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hx : (rows.getD (base+56) []).getD 4 0=6 ∨
      (rows.getD (base+56) []).getD 4 0=15) :
    ((rows.getD (base+56) []).getD 5 0,
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5,
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)∈
      [(3,0,1),(12,1,1),(4,0,0),(13,1,0),(8,0,1),(17,1,1)] := by
  obtain ⟨i,y,z,g,A,B,C,D,p⟩ :=
    caps_phase56_six_sixth_profile width rows hc base hb h56 hx
  simpa only [p.yval,p.later.acut] using profile_triples _ _ _ _ p.scalar

theorem caps_phase56_six_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hx : (rows.getD (base+56) []).getD 4 0=6 ∨
      (rows.getD (base+56) []).getD 4 0=15) :
    (rows.getD (base+56) []).getD 5 0∈[3,4,8,12,13,17] := by
  obtain ⟨i,y,z,g,A,B,C,D,p⟩ :=
    caps_phase56_six_sixth_profile width rows hc base hb h56 hx
  simpa only [p.yval] using profile_values _ _ _ _ p.scalar

private theorem width_six (width : Nat) (hw6 : 6≤width) (hn7 : ¬7≤width) :
    width=6 := by omega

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

private theorem boundary_selection (base y : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (hy : y∈[3,4,8,12,13,17]) (ht : y=scalar (base+56)) :
    base=160 ∧ y=8 := by
  rcases hb with rfl | rfl | rfl
  · change y=14 at ht
    simp [ht] at hy
  · change y=2 at ht
    simp [ht] at hy
  · change y=8 at ht
    exact ⟨rfl,ht⟩

/-- At width6 the only scalar-compatible source is base160/sixth56eight.
Its same physical row57 and row58 inlets force a wrong final scalar in row59. -/
theorem caps_phase56_six_sixth_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hx : (rows.getD (base+56) []).getD 4 0=6 ∨
      (rows.getD (base+56) []).getD 4 0=15) : 7≤width := by
  have hw6 := Terminal56SixFifthThree.caps_phase56_six_width_six width rows hc base hb h56
  by_cases hw7 : 7≤width
  · exact hw7
  · have hw := width_six width hw6 hw7
    obtain ⟨i,y,z,g,A,B,C,D,p⟩ :=
      caps_phase56_six_sixth_profile width rows hc base hb h56 hx
    have sourceScalar : y.val=scalar (base+56) :=
      p.yval.trans (physical_value width rows hc hw (base+56)
        (phase_lt base 56 hb (by decide)))
    obtain ⟨base160,y8⟩ := boundary_selection base y.val hb
      (profile_values _ _ _ _ p.scalar) sourceScalar
    have selected := profile_eight _ _ _ _ p.scalar y8
    have prefix57 : (rows.getD (base+57) []).take 5=[8,9,7,7,14] :=
      p.q57.trans selected.2
    have scalar57 : scalar (base+57)=16 := by rw [base160]; rfl
    have scalar59 : scalar (base+59)=10 := by rw [base160]; rfl
    have carry57 : scalarCarry (base+57)=1 := by rw [base160]; rfl
    have carry58 : scalarCarry (base+58)=1 := by rw [base160]; rfl
    have value57 : (rows.getD (base+57) []).getD 5 0=16 :=
      (physical_value width rows hc hw _ (phase_lt base 57 hb (by decide))).trans scalar57
    have ports57 := edge_ports width (base+57) _ _
      (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
    have six57 : (rows.getD (base+57) []).take 6=[8,9,7,7,14,16] := by
      calc
        _ = (rows.getD (base+57) []).take 5 ++
            [(rows.getD (base+57) []).getD 5 0] :=
          take_succ_getD _ 5 (by
            rw [ports57.1]
            exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
        _ = [8,9,7,7,14,16] := by rw [prefix57,value57]; rfl
    obtain ⟨f,fcut,out57⟩ := actual_forward width rows hc base hb
      57 (by decide) 6 (by decide) hw6 6 (by decide)
    have fone : f.val=1 := fcut.trans
      ((physical_inlet width rows hc hw _ (phase_lt base 57 hb (by decide))).trans carry57)
    have six58 : (rows.getD (base+58) []).take 6=[16,18,14,15,9,14] := by
      change (rows.getD (base+58) []).take 6=
        (step 57 ((rows.getD (base+57) []).take 6) f.val).take 6 at out57
      rw [six57,fone] at out57
      exact out57.trans physical_width_six_rows.1
    obtain ⟨h,hcut,out58⟩ := actual_forward width rows hc base hb
      58 (by decide) 6 (by decide) hw6 6 (by decide)
    have hone : h.val=1 := hcut.trans
      ((physical_inlet width rows hc hw _ (phase_lt base 58 hb (by decide))).trans carry58)
    have six59 : (rows.getD (base+59) []).take 6=[15,16,14,11,6,5] := by
      change (rows.getD (base+59) []).take 6=
        (step 58 ((rows.getD (base+58) []).take 6) h.val).take 6 at out58
      rw [six58,hone] at out58
      exact out58.trans physical_width_six_rows.2
    have value59 : (rows.getD (base+59) []).getD 5 0=5 :=
      take_value _ [15,16,14,11,6,5] 6 5 (by decide) six59
    have tail59 : (rows.getD (base+59) []).getD 5 0=10 :=
      (physical_value width rows hc hw _ (phase_lt base 59 hb (by decide))).trans scalar59
    exact False.elim ((by decide : (5 : Nat)≠10) (value59.symm.trans tail59))

#print axioms caps_phase56_six_sixth_profile
#print axioms caps_phase56_six_sixth_triples
#print axioms caps_phase56_six_sixth_values
#print axioms caps_phase56_six_sixth_width_seven
end W20ScalarT240.Terminal56SixSixth
