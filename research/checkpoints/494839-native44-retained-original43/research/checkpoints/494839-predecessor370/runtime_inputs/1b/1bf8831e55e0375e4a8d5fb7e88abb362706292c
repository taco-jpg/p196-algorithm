import P196.W20ScalarT240.Terminal57SevenFourSmallFifthAlgebra
import P196.W20ScalarT240.Terminal57SevenFourLargeFifthActual

namespace W20ScalarT240.Terminal57SevenFourSmallFifth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal56SixTwelveSixth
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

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

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base z : Nat)
    (a b c d e : Fin 2) : Prop where
  earlier : Terminal57SixtyFive.Actual57Profile rows base 9
  width_five : 5≤width
  entry : (rows.getD (base+57) []).take 5=source57 z
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5
  ecut : e.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4
  q58 : (rows.getD (base+58) []).take 5=row58 z a
  q59 : (rows.getD (base+59) []).take 5=row59 z a b
  q60 : (rows.getD (base+60) []).take 5=row60 z a b c
  q61 : (rows.getD (base+61) []).take 4=row61 z a b c d
  cut57four : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0
  port61 : Port ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
  link61 : ((row61 z a b c d).getD 3 0+e.val)/10=
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3
  selected : Profile z a.val c.val d.val e.val
    (row58 z a) (row59 z a b) (row60 z a b c) (row61 z a b c d)

/-- All four depth5 inlets and the final61 cut4 are actual, independent
ports. The complete accepted57/61/65 supplier is retained. -/
theorem caps_phase57_seven_four_small_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 6)
    (entry : (rows.getD (base+57) []).take 5=[8,9,7,4,2+i.val]) :
    ∃ a b c d e : Fin 2, ActualProfile width rows base (2+i.val) a b c d e := by
  have hw5 := caps_width_five width rows hc
  have h3 : (rows.getD (base+57) []).take 3=[8,9,7] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  have full := Terminal57SixtyFive.caps_phase57_refined_profile
    width rows hc base hb 9 (Or.inr rfl) h3
  have fourth : (rows.getD (base+57) []).getD 3 0=4 :=
    take_value _ [8,9,7,4,2+i.val] 5 3 (by decide) entry
  have ports := selected_ports
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
    ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    ((rows.getD (base+65) []).getD 1 0)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)
    (by simpa only [fourth] using full.selection)
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+58) []).take 5=
    (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
  rw [entry] at out57
  have q58 : (rows.getD (base+58) []).take 5=row58 (2+i.val) a := out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+59) []).take 5=
    (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
  rw [q58] at out58
  have q59 : (rows.getD (base+59) []).take 5=row59 (2+i.val) a b := out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+60) []).take 5=
    (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
  rw [q59] at out59
  have q60 : (rows.getD (base+60) []).take 5=row60 (2+i.val) a b c := out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  change (rows.getD (base+61) []).take 4=
    (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
  rw [q60] at out60
  have q61 : (rows.getD (base+61) []).take 4=row61 (2+i.val) a b c d := out60
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (phase_lt base 61 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4,
    Nat.lt_succ_of_le (ports61.2.2.2.2.1 4)⟩
  have ecut : e.val=
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4 := rfl
  have index61 : 3<(rows.getD (base+61) []).length := by
    rw [ports61.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5
  have third61 := take_value _ (row61 (2+i.val) a b c d) 4 2 (by decide) q61
  have fourth61 := take_value _ (row61 (2+i.val) a b c d) 4 3 (by decide) q61
  have link61 := highCarryAt_eq (rows.getD (base+61) [])
    (scalarCarry (base+61)) 3 index61
  rw [fourth61,←ecut] at link61
  have purePort : Port ((row61 (2+i.val) a b c d).getD 2 0)
      (((row61 (2+i.val) a b c d).getD 3 0+e.val)/10) := by
    simpa only [third61,link61] using ports.2
  refine ⟨a,b,c,d,e,?_⟩
  exact {
    earlier := full
    width_five := hw5
    entry := entry
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    cut57four := ports.1
    port61 := ports.2
    link61 := link61.symm
    selected := certificate i a b c d e purePort }

private theorem even_not_odd (i : Fin 3) : 2+2*i.val∉[3,5,7] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

/-- Three new generic obstructions: source57 fifth2,4,6. -/
theorem caps_phase57_seven_four_even_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 3)
    (entry : (rows.getD (base+57) []).take 5=[8,9,7,4,2+2*i.val]) : False := by
  let j : Fin 6 := ⟨2*i.val,by omega⟩
  obtain ⟨a,b,c,d,e,p⟩ :=
    caps_phase57_seven_four_small_fifth_profile width rows hc base hb j entry
  exact even_not_odd i
    (profile_odd (2+j.val) a.val c.val d.val e.val _ _ _ _ p.selected)

private theorem range_index (Z : Nat) (lo : 2≤Z) (hi : Z≤7) : Z-2<6 := by
  omega

private theorem range_value (Z : Nat) (lo : 2≤Z) : 2+(Z-2)=Z := by
  omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x U V W Z : Fin 19) (a b c d e f g h k : Fin 2) : Prop where
  prior : Terminal56SixTwelveSixth.ActualProfile width rows base x U V W Z a b c d e
  width_eight : 8≤width
  future : ActualProfile width rows base Z.val e f g h k
  selection : SourceProfile x.val a.val c.val d.val Z.val

/-- Original12 retains the complete earlier profile. Its actual57 cut5
is identified with the forward profile's first inlet, not a fresh bit. -/
theorem caps_phase56_six_twelve_odd_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    ∃ x U V W Z : Fin 19, ∃ a b c d e f g h k : Fin 2,
      OriginalProfile width rows base x U V W Z a b c d e f g h k := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,p⟩ :=
    Terminal56SixTwelveSixth.caps_phase56_six_twelve_sixth_profile
      width rows hc base hb h56 h12
  have current := Terminal57SevenFourLargeFifth.caps_phase56_six_twelve_five_six
    width rows hc base hb h56 h12
  have hx : x.val=5 ∨ x.val=6 := by
    have mem : x.val∈[5,6] := by simpa only [p.xval] using current.1
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
  have hsix : x.val=6 → a.val=0 := by
    intro hx6
    exact p.acut.trans (current.2 (p.xval.symm.trans hx6))
  have image : Z.val=delayed (2*delayed (2*x.val+a.val) b.val+c.val) d.val := by
    simpa only [p.image56,p.image55,p.image54] using p.image57
  have candidates := original_candidates x.val a.val b.val c.val d.val e.val Z.val
    hx (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) hsix image p.gate57
  have bounds := candidate_bounds x.val a.val c.val d.val Z.val
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) candidates
  let i : Fin 6 := ⟨Z.val-2,range_index Z.val bounds.1 bounds.2⟩
  have ival : 2+i.val=Z.val := range_value Z.val bounds.1
  have entry : (rows.getD (base+57) []).take 5=[8,9,7,4,2+i.val] := by
    rw [ival]
    exact p.q57
  obtain ⟨A,f,g,h,k,laterRaw⟩ :=
    caps_phase57_seven_four_small_fifth_profile width rows hc base hb i entry
  have later : ActualProfile width rows base Z.val A f g h k := by
    simpa only [ival] using laterRaw
  have same : A=e := Fin.ext (later.acut.trans p.ecut.symm)
  subst A
  have odd := profile_odd Z.val e.val g.val h.val k.val _ _ _ _ later.selected
  have selected := original_selection x.val a.val c.val d.val Z.val
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) candidates odd
  have hw8 := Terminal56SixTwelveSixth.caps_phase56_six_twelve_width_eight
    width rows hc base hb h56 h12
  exact ⟨x,U,V,W,Z,a,b,c,d,e,f,g,h,k,
    { prior := p, width_eight := hw8, future := later, selection := selected }⟩

private theorem source_cut_one (x a c d Z : Nat) (p : SourceProfile x a c d Z) :
    c=1 := by
  rcases p with ⟨_,_,hc,_,_⟩ | ⟨_,_,hc,_⟩ | ⟨_,_,hc,_⟩ <;> exact hc

/-- The new same-row carry consequence retains the full original caller
without an extra width, late-profile or inlet premise. -/
theorem caps_phase56_six_twelve_cut55_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h12 : (rows.getD (base+56) []).getD 4 0=12) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1 := by
  obtain ⟨x,U,V,W,Z,a,b,c,d,e,f,g,h,k,p⟩ :=
    caps_phase56_six_twelve_odd_future width rows hc base hb h56 h12
  exact p.prior.ccut.symm.trans (source_cut_one x.val a.val c.val d.val Z.val p.selection)

#print axioms caps_phase57_seven_four_small_fifth_profile
#print axioms caps_phase57_seven_four_even_fifth_excluded
#print axioms caps_phase56_six_twelve_odd_future
#print axioms caps_phase56_six_twelve_cut55_one

end W20ScalarT240.Terminal57SevenFourSmallFifth
