import P196.W20ScalarT240.Terminal61EightFourthAlgebra
import P196.W20ScalarT240.Terminal57SixtyFiveRefined
import P196.W20ScalarT240.Terminal61EightTwelveEighteenActual
import P196.W20ScalarT240.Terminal65ThirteenNineExcluded
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal61EightFourth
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

private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 4≤width)
    (p : List Nat) (hp : (rows.getD t []).take 4=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 4) :
    highCarryAt (rows.getD t []) (scalarCarry t) 3=(p.getD 3 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 3<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 3 =
        ((rows.getD t []).getD 3 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 4)/10 :=
      highCarryAt_eq _ _ 3 hi
    _ = (p.getD 3 0+a.val)/10 := by
      rw [take_value _ _ 4 3 (by decide) hp,←ha]

private theorem entry_of_prior (z q v : Nat) (hz : z=11 ∨ z=12)
    (h : Terminal57SixtyFive.Selection61 8 z q v) : SourceEntry z q v := by
  simp only [Terminal57SixtyFive.Selection61,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  unfold SourceEntry
  omega

private theorem twelve_target (q v : Nat) (h : SourceEntry 12 q v) :
    v=15+2*q := by
  unfold SourceEntry at h
  omega

structure ActualProfile (rows : List (List Nat)) (base z : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57SixtyFive.Actual61Profile rows base
  source_cases : z=11 ∨ z=12
  wval : w.val=(rows.getD (base+61) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 4
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 4
  q61 : (rows.getD (base+61) []).take 4=[7,8,z,w.val]
  q62 : (rows.getD (base+62) []).take 4=row62 z w.val a
  q63 : (rows.getD (base+63) []).take 4=row63 z w.val a b
  q64 : (rows.getD (base+64) []).take 4=row64 z w.val a b c
  q65 : (rows.getD (base+65) []).take 3=row65 z w.val a b c d
  cut61_link : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=
    (w.val+a.val)/10
  cut63_link : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=
    ((row63 z w.val a b).getD 3 0+c.val)/10
  cut64_link : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=
    ((row64 z w.val a b c).getD 3 0+d.val)/10
  allowed : z=11 ∨ w.val≠18
  entry : SourceEntry z ((w.val+a.val)/10) ((rows.getD (base+65) []).getD 1 0)
  later_values : Terminal65Third.ThirdValues ((rows.getD (base+65) []).getD 1 0)
    ((rows.getD (base+65) []).getD 2 0)
  selection : Selection z w.val a.val c.val d.val ((rows.getD (base+65) []).getD 2 0)
  cut63_zero : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0
  eleven_cut64 : z=11 →
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=1

/-- The prior61/65/69 witnesses are retained. Only four actual cut4 inlets
are added; the accepted specific fourth18 exclusion is reused directly. -/
theorem caps_phase61_eight_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (hz : z=11 ∨ z=12)
    (hentry : (rows.getD (base+61) []).take 3=[7,8,z]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base z w a b c d := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have prior := Terminal57SixtyFive.caps_phase61_refined_profile width rows hc base hb
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let w0 := (rows.getD (base+61) []).getD 3 0
  have q61raw : (rows.getD (base+61) []).take 4=[7,8,z,w0] := by
    calc
      _ = (rows.getD (base+61) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [ports61.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [7,8,z,w0] := congrArg (fun q : List Nat => q ++ [w0]) hentry
  have wb : w0≤18 := ports61.2.2.1 w0
    (List.mem_of_mem_take (by rw [q61raw]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q61 : (rows.getD (base+61) []).take 4=[7,8,z,w.val] := q61raw
  have allowed : z=11 ∨ w.val≠18 := by
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      intro h18
      have bad : (rows.getD (base+61) []).take 4=[7,8,12,18] := by
        simpa only [hz,h18] using q61
      exact Terminal61EightTwelveEighteen.caps_phase61_eight_twelve_eighteen_excluded
        width rows hc base hb bad
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 4 (by decide) hw 4 (by decide)
  have q62 : (rows.getD (base+62) []).take 4=row62 z w.val a := by
    change (rows.getD (base+62) []).take 4=
      (step 61 ((rows.getD (base+61) []).take 4) a.val).take 4 at out61
    simpa only [q61,row62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 4 (by decide) hw 4 (by decide)
  have q63 : (rows.getD (base+63) []).take 4=row63 z w.val a b := by
    change (rows.getD (base+63) []).take 4=
      (step 62 ((rows.getD (base+62) []).take 4) b.val).take 4 at out62
    simpa only [q62,row63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 4 (by decide) hw 4 (by decide)
  have q64 : (rows.getD (base+64) []).take 4=row64 z w.val a b c := by
    change (rows.getD (base+64) []).take 4=
      (step 63 ((rows.getD (base+63) []).take 4) c.val).take 4 at out63
    simpa only [q63,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 4 (by decide) hw 3 (by decide)
  have q65 : (rows.getD (base+65) []).take 3=row65 z w.val a b c d := by
    change (rows.getD (base+65) []).take 3=
      (step 64 ((rows.getD (base+64) []).take 4) d.val).take 3 at out64
    simpa only [q64,row65] using out64
  have link61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=
      (w.val+a.val)/10 :=
    actual_cut3 width rows hc (base+61) (phase_lt base 61 hb (by decide)) hw _ q61 a acut
  have link63 := actual_cut3 width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) hw _ q63 c ccut
  have link64 := actual_cut3 width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) hw _ q64 d dcut
  have second61 : (rows.getD (base+61) []).getD 1 0=8 :=
    take_value _ _ 3 1 (by decide) hentry
  have third61 : (rows.getD (base+61) []).getD 2 0=z :=
    take_value _ _ 3 2 (by decide) hentry
  have second65 : (rows.getD (base+65) []).getD 1 0=
      (row65 z w.val a b c d).getD 1 0 :=
    take_value _ _ 3 1 (by decide) q65
  have third65 : (rows.getD (base+65) []).getD 2 0=
      (row65 z w.val a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q65
  have old := prior.selection
  rw [second61,third61,link61] at old
  have entry := entry_of_prior z ((w.val+a.val)/10) _ hz old
  have later := Terminal65Third.caps_phase65_third_values width rows hc base hb
  have gateEntry : SourceEntry z ((w.val+a.val)/10)
      ((row65 z w.val a b c d).getD 1 0) := by
    rw [←second65]
    exact entry
  have gateLater : Terminal65Third.ThirdValues ((row65 z w.val a b c d).getD 1 0)
      ((row65 z w.val a b c d).getD 2 0) := by
    rw [←second65,←third65]
    exact later
  have result := certificate z w a b c d hz allowed gateEntry gateLater
  have selected : Selection z w.val a.val c.val d.val
      ((rows.getD (base+65) []).getD 2 0) := by
    rw [third65]
    exact result.1
  exact ⟨w,a,b,c,d,{
    prior := prior
    source_cases := hz
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    cut61_link := link61
    cut63_link := link63
    cut64_link := link64
    allowed := allowed
    entry := entry
    later_values := later
    selection := selected
    cut63_zero := link63.trans result.2.1
    eleven_cut64 := fun h => link64.trans (result.2.2 h) }⟩

theorem caps_phase61_eight_cut63_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (hz : z=11 ∨ z=12)
    (hentry : (rows.getD (base+61) []).take 3=[7,8,z]) :
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0 := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    caps_phase61_eight_fourth_profile width rows hc base hb z hz hentry
  exact p.cut63_zero

theorem caps_phase61_eleven_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 3=[7,8,11]) :
    (rows.getD (base+61) []).getD 3 0∈[10,11,14,15] ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0 ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=1 ∧
    (rows.getD (base+65) []).getD 1 0=13 ∧
    (rows.getD (base+65) []).getD 2 0∈[4,6,7,8] := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    caps_phase61_eight_fourth_profile width rows hc base hb 11 (Or.inl rfl) hentry
  have e := entry_eleven _ _ p.entry
  have notNine := Terminal65ThirteenNine.caps_phase65_thirteen_third_ne_nine
    width rows hc base hb e.2
  have selected := selected_eleven _ _ _ _ _ p.selection notNine
  refine ⟨?_,p.cut63_zero,p.eleven_cut64 rfl,e.2,selected.2⟩
  simpa only [p.wval] using selected.1

theorem caps_phase61_twelve_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 3=[7,8,12]) :
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0 ∧
    ((highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=0 ∧
      (rows.getD (base+61) []).getD 3 0∈[0,1,2,5,6] ∧
      (rows.getD (base+65) []).getD 1 0=15 ∧
      (rows.getD (base+65) []).getD 2 0∈[9,14]) ∨
     (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 ∧
      (rows.getD (base+61) []).getD 3 0∈[10,11,14,15,16] ∧
      (rows.getD (base+65) []).getD 1 0=17 ∧
      (rows.getD (base+65) []).getD 2 0∈[11,12,16,17])) := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    caps_phase61_eight_fourth_profile width rows hc base hb 12 (Or.inr rfl) hentry
  have selected := selected_twelve _ _ _ _ _ (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) p.selection
  have target := twelve_target _ _ p.entry
  refine ⟨p.cut63_zero,?_⟩
  rcases selected with low | high
  · have fourth : (rows.getD (base+61) []).getD 3 0∈[0,1,2,5,6] := by
      simpa only [p.wval] using low.2.1
    have v15 : (rows.getD (base+65) []).getD 1 0=15 := by
      rw [low.1] at target
      exact target
    exact Or.inl ⟨p.cut61_link.trans low.1,fourth,v15,low.2.2⟩
  · have fourth : (rows.getD (base+61) []).getD 3 0∈[10,11,14,15,16] := by
      simpa only [p.wval] using high.2.1
    have v17 : (rows.getD (base+65) []).getD 1 0=17 := by
      rw [high.1] at target
      exact target
    exact Or.inr ⟨p.cut61_link.trans high.1,fourth,v17,high.2.2⟩

#print axioms caps_phase61_eight_fourth_profile
#print axioms caps_phase61_eight_cut63_zero
#print axioms caps_phase61_eleven_fourth_values
#print axioms caps_phase61_twelve_fourth_values
end W20ScalarT240.Terminal61EightFourth
