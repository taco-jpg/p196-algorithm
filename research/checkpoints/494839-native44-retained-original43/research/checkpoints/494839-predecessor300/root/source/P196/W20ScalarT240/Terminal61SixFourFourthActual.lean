import P196.W20ScalarT240.Terminal61SixFourFourthAlgebra
import P196.W20ScalarT240.Terminal57SixtyFiveRefined
import P196.W20ScalarT240.Terminal65ThirteenNineExcluded

namespace W20ScalarT240.Terminal61SixFourFourth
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

private theorem selected_old (a v : Nat)
    (h : Terminal57SixtyFive.Selection61 6 4 a v) : a=0 ∧ v=13 := by
  simpa [Terminal57SixtyFive.Selection61] using h

private theorem thirds_without_nine (z : Nat)
    (h : Terminal65Third.ThirdValues 13 z) (hn : z≠9) :
    z∈[1,2,4,6,7,8] := by
  simp [Terminal65Third.ThirdValues] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

/-- Every inlet refers to the same actual row. The prior61/65/69 witness is
retained, and actual64cut3 is kept as a variable rather than assumed zero. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (r : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57SixtyFive.Actual61Profile rows base
  rval : r.val=(rows.getD (base+61) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 4
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 4
  q61 : (rows.getD (base+61) []).take 4=[7,6,4,r.val]
  q62 : (rows.getD (base+62) []).take 4=row62 r a
  q63 : (rows.getD (base+63) []).take 4=row63 r a b
  q64 : (rows.getD (base+64) []).take 4=row64 r a b c
  q65 : (rows.getD (base+65) []).take 3=row65 r a b c d
  cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=0
  cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=1
  link61 : (r.val+a.val)/10=0
  link64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=
    ((row64 r a b c).getD 3 0+d.val)/10
  pair65 : (rows.getD (base+65) []).take 2=[5,13]
  scalar : Profile r.val a.val c.val
    (highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3)
    (row62 r a) (row63 r a b) (row64 r a b c) (row65 r a b c d)

/-- The caller is the original caps/base plus the actual61 three-prefix.
The accepted width bound and all finite gates are discharged internally. -/
theorem caps_phase61_six_four_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 3=[7,6,4]) :
    ∃ r : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base r a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have prior := Terminal57SixtyFive.caps_phase61_refined_profile width rows hc base hb
  have second61 : (rows.getD (base+61) []).getD 1 0=6 :=
    take_value _ _ 3 1 (by decide) hentry
  have third61 : (rows.getD (base+61) []).getD 2 0=4 :=
    take_value _ _ 3 2 (by decide) hentry
  have old := prior.selection
  rw [second61,third61] at old
  obtain ⟨cut61,second65⟩ := selected_old _ _ old
  obtain ⟨Y,Z,A,B,C,D,later65⟩ := prior.later65
  have y13 : Y.val=13 := later65.second65_eq.trans second65
  have pair65 : (rows.getD (base+65) []).take 2=[5,13] := by
    have cropped := congrArg (List.take 2) later65.prefix65
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3),y13,List.take] using cropped
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let r0 := (rows.getD (base+61) []).getD 3 0
  have raw61 : (rows.getD (base+61) []).take 4=[7,6,4,r0] := by
    calc
      _ = (rows.getD (base+61) []).take 3 ++ [r0] :=
        take_succ_getD _ 3 (by
          rw [ports61.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [7,6,4,r0] := congrArg (fun q : List Nat => q ++ [r0]) hentry
  have rb : r0≤18 := ports61.2.2.1 r0
    (List.mem_of_mem_take (by rw [raw61]; simp))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q61 : (rows.getD (base+61) []).take 4=[7,6,4,r.val] := raw61
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 4 (by decide) hw4 4 (by decide)
  have q62 : (rows.getD (base+62) []).take 4=row62 r a := by
    change (rows.getD (base+62) []).take 4=
      (step 61 ((rows.getD (base+61) []).take 4) a.val).take 4 at out61
    rw [q61] at out61
    exact out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 4 (by decide) hw4 4 (by decide)
  have q63 : (rows.getD (base+63) []).take 4=row63 r a b := by
    change (rows.getD (base+63) []).take 4=
      (step 62 ((rows.getD (base+62) []).take 4) b.val).take 4 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 4 (by decide) hw4 4 (by decide)
  have q64 : (rows.getD (base+64) []).take 4=row64 r a b c := by
    change (rows.getD (base+64) []).take 4=
      (step 63 ((rows.getD (base+63) []).take 4) c.val).take 4 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 4 (by decide) hw4 3 (by decide)
  have q65 : (rows.getD (base+65) []).take 3=row65 r a b c d := by
    change (rows.getD (base+65) []).take 3=
      (step 64 ((rows.getD (base+64) []).take 4) d.val).take 3 at out64
    rw [q64] at out64
    exact out64
  have rec61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=
      (r.val+a.val)/10 :=
    actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
      3 hw4 _ q61 a acut
  have link61 : (r.val+a.val)/10=0 := rec61.symm.trans cut61
  have finite_pair : (row65 r a b c d).take 2=[5,13] := by
    have cropped := congrArg (List.take 2) q65
    have eq : (rows.getD (base+65) []).take 2=(row65 r a b c d).take 2 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using cropped
    exact eq.symm.trans pair65
  have values := Terminal65Third.caps_phase65_third_values width rows hc base hb
  rw [second65] at values
  have ne9 := Terminal65ThirteenNine.caps_phase65_thirteen_third_ne_nine
    width rows hc base hb second65
  have selected65 := thirds_without_nine _ values ne9
  have value65 : (rows.getD (base+65) []).getD 2 0=(row65 r a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q65
  have finite_third : (row65 r a b c d).getD 2 0∈[1,2,4,6,7,8] := by
    rw [←value65]
    exact selected65
  have result := certificate r a b c d link61 finite_pair finite_third
  have rec63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=
      ((row63 r a b).getD 3 0+c.val)/10 :=
    actual_cut width rows hc (base+63) (phase_lt base 63 hb (by decide))
      3 hw4 _ q63 c ccut
  have cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=1 :=
    rec63.trans result.1
  have rec64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=
      ((row64 r a b c).getD 3 0+d.val)/10 :=
    actual_cut width rows hc (base+64) (phase_lt base 64 hb (by decide))
      3 hw4 _ q64 d dcut
  have scalar : Profile r.val a.val c.val
      (highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3)
      (row62 r a) (row63 r a b) (row64 r a b c) (row65 r a b c d) := by
    rw [rec64]
    exact result.2
  exact ⟨r,a,b,c,d,{
    prior := prior
    rval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    cut61 := cut61
    cut63 := cut63
    link61 := link61
    link64 := rec64
    pair65 := pair65
    scalar := scalar }⟩

theorem caps_phase61_six_four_fourth_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 3=[7,6,4]) :
    ((rows.getD (base+61) []).getD 3 0,
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)∈
      [(1,0),(1,1),(2,0),(3,0),(3,1),(4,0),(5,1),(6,0),(6,1),(7,1),(8,0),(8,1)] := by
  obtain ⟨r,a,b,c,d,p⟩ := caps_phase61_six_four_fourth_profile width rows hc base hb hentry
  simpa only [p.rval,p.acut] using profile_pairs _ _ _ _ _ _ _ _ p.scalar

theorem caps_phase61_six_four_cut63_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 3=[7,6,4]) :
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=1 := by
  obtain ⟨r,a,b,c,d,p⟩ := caps_phase61_six_four_fourth_profile width rows hc base hb hentry
  exact p.cut63

theorem caps_phase61_six_four_cut64_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 3=[7,6,4]) :
    (highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=0 →
      ((rows.getD (base+61) []).getD 3 0,
        highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)∈
        [(1,0),(1,1),(2,0),(5,1),(6,0),(6,1)]) ∧
    (highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=1 →
      ((rows.getD (base+61) []).getD 3 0,
        highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)∈
        [(3,0),(3,1),(4,0),(7,1),(8,0),(8,1)]) := by
  obtain ⟨r,a,b,c,d,p⟩ := caps_phase61_six_four_fourth_profile width rows hc base hb hentry
  simpa only [p.rval,p.acut] using profile_cut_pairs _ _ _ _ _ _ _ _ p.scalar

#print axioms caps_phase61_six_four_fourth_profile
#print axioms caps_phase61_six_four_fourth_pairs
#print axioms caps_phase61_six_four_cut63_one
#print axioms caps_phase61_six_four_cut64_pairs
end W20ScalarT240.Terminal61SixFourFourth
