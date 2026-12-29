import P196.W20ScalarT240.Terminal55SevenFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveReturnGlobalActual

namespace W20ScalarT240.Terminal55SevenFifth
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

private theorem remaining_fourths (w a : Nat)
    (h : (w,a)∈[(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)]) :
    w∈[10,11,13,15,17] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
  omega

private theorem scalar56_values (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : scalar (base+56)∈[14,2,8] := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- The current global return profile and the independent actual56 cut5
are retained before the physical width boundary is applied. -/
structure Source56Profile (rows : List (List Nat)) (base : Nat)
    (v : Fin 19) (b : Fin 2) : Prop where
  prior : Terminal57FiveReturnGlobal.ActualProfile rows base
  vval : v.val=(rows.getD (base+56) []).getD 4 0
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5
  q56 : (rows.getD (base+56) []).take 5=[14,12,15,9,v.val]
  q57 : (rows.getD (base+57) []).take 4=moving57 v b
  cut56_four : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0
  source_link : (v.val+b.val)/10=0
  vvalues : v.val∈[0,1,3,5,7]
  fixed57 : (rows.getD (base+57) []).take 4=[8,9,5,10+v.val]

theorem caps_phase57_five_source56_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ∃ v : Fin 19, ∃ b : Fin 2, Source56Profile rows base v b := by
  have global := Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
    width rows hc base hb hfive
  obtain ⟨z,m,w,A,B,old⟩ := global.prior.incoming
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  let v0 := (rows.getD (base+56) []).getD 4 0
  have q56raw : (rows.getD (base+56) []).take 5=[14,12,15,9,v0] := by
    calc
      _ = (rows.getD (base+56) []).take 4 ++ [v0] :=
        take_succ_getD _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw5)
      _ = [14,12,15,9,v0] := congrArg (fun q : List Nat => q ++ [v0]) old.q56
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [q56raw]; simp))
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vb⟩
  have q56 : (rows.getD (base+56) []).take 5=[14,12,15,9,v.val] := q56raw
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw5 4 (by decide)
  have q57 : (rows.getD (base+57) []).take 4=moving57 v b := by
    change (rows.getD (base+57) []).take 4=
      (step 56 ((rows.getD (base+56) []).take 5) b.val).take 4 at out56
    simpa only [q56,moving57] using out56
  have link56 := actual_cut4 width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) hw5 _ q56 b bcut
  have gate56 : (v.val+b.val)/10=0 := link56.symm.trans old.cut56_four
  have values := remaining_fourths _ _ global.remaining
  have value57 : (rows.getD (base+57) []).getD 3 0=(moving57 v b).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q57
  have result := moving_certificate v b gate56 (by rw [←value57]; exact values)
  exact ⟨v,b,{
    prior := global
    vval := rfl
    bcut := bcut
    q56 := q56
    q57 := q57
    cut56_four := old.cut56_four
    source_link := gate56
    vvalues := result.1
    fixed57 := q57.trans result.2 }⟩

theorem caps_phase57_five_source56_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    (rows.getD (base+56) []).getD 4 0∈[0,1,3,5,7] := by
  obtain ⟨v,b,p⟩ := caps_phase57_five_source56_profile width rows hc base hb hfive
  simpa only [p.vval] using p.vvalues

/-- The physical scalar tail of the same phase56 row excludes width5.
No public width or supplementary carry hypothesis is introduced. -/
theorem caps_phase57_five_width_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) : 6≤width := by
  have hw5 : 5≤width := caps_width_five width rows hc
  by_cases h5 : width=5
  · have values := caps_phase57_five_source56_fifths width rows hc base hb hfive
    have boundary := caps_scalar_tail width rows hc (base+56)
      (phase_lt base 56 hb (by decide))
    have last : (rows.getD (base+56) []).getD 4 0=scalar (base+56) := by
      simpa only [tailDigit,h5] using boundary
    have physical : (rows.getD (base+56) []).getD 4 0∈[14,2,8] := by
      rw [last]
      exact scalar56_values base hb
    exact False.elim (fifth_not_physical _ values physical)
  · omega

/-- The incoming55 fifth inlet is added to the retained actual56 inlet;
the original return profile and all previous suffix identities remain intact. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (m y v : Fin 19) (a b : Fin 2) : Prop where
  previous : Source56Profile rows base v b
  mval : m.val=(rows.getD (base+55) []).getD 3 0
  yval : y.val=(rows.getD (base+55) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5
  q55 : (rows.getD (base+55) []).take 5=[7,6,7,m.val,y.val]
  q56 : (rows.getD (base+56) []).take 5=row56 m.val y a
  q57 : (rows.getD (base+57) []).take 4=row57 m.val y a b
  scalar : IncomingProfile m.val y.val a.val (row56 m.val y a) (row57 m.val y a b)

theorem caps_phase57_five_incoming_fifths_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v : Fin 19, ∃ a b : Fin 2, ActualProfile rows base m y v a b := by
  obtain ⟨v,b,next⟩ := caps_phase57_five_source56_profile width rows hc base hb hfive
  obtain ⟨z,m,w,A,B,old⟩ := next.prior.prior.incoming
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let y0 := (rows.getD (base+55) []).getD 4 0
  have q55raw : (rows.getD (base+55) []).take 5=[7,6,7,m.val,y0] := by
    calc
      _ = (rows.getD (base+55) []).take 4 ++ [y0] :=
        take_succ_getD _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw5)
      _ = [7,6,7,m.val,y0] := congrArg (fun q : List Nat => q ++ [y0]) old.q55
  have yb : y0≤18 := ports.2.2.1 y0
    (List.mem_of_mem_take (by rw [q55raw]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have q55 : (rows.getD (base+55) []).take 5=[7,6,7,m.val,y.val] := q55raw
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 5 (by decide) hw5 5 (by decide)
  have q56 : (rows.getD (base+56) []).take 5=row56 m.val y a := by
    change (rows.getD (base+56) []).take 5=
      (step 55 ((rows.getD (base+55) []).take 5) a.val).take 5 at out55
    simpa only [q55,row56] using out55
  have agreement : row56 m.val y a=[14,12,15,9,v.val] := q56.symm.trans next.q56
  have q57 : (rows.getD (base+57) []).take 4=row57 m.val y a b := by
    change (rows.getD (base+57) []).take 4=(step 56 (row56 m.val y a) b.val).take 4
    rw [agreement]
    exact next.q57
  have link55 := actual_cut4 width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) hw5 _ q55 a acut
  have first : (y.val+a.val)/10=1 := link55.symm.trans old.cut55_four
  have link56 := actual_cut4 width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) hw5 _ q56 b next.bcut
  have middle : ((row56 m.val y a).getD 4 0+b.val)/10=0 :=
    link56.symm.trans next.cut56_four
  have value57 : (rows.getD (base+57) []).getD 3 0=
      (row57 m.val y a b).getD 3 0 := take_value _ _ 4 3 (by decide) q57
  have later : (row57 m.val y a b).getD 3 0∈[13,17] := by
    rw [←value57]
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hfourth
  have result := incoming_certificate m.val y a b old.xvalues first middle later
  exact ⟨m,y,v,a,b,{
    previous := next
    mval := (take_value _ _ 4 3 (by decide) old.q55).symm
    yval := rfl
    acut := acut
    q55 := q55
    q56 := q56
    q57 := q57
    scalar := result }⟩

theorem caps_phase57_five_incoming_fifths_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    (((rows.getD (base+55) []).getD 3 0=9 ∧
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1) ∨
      ((rows.getD (base+55) []).getD 3 0=14 ∧
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0)) ∧
    (((rows.getD (base+55) []).getD 4 0=11 ∧
        (rows.getD (base+56) []).take 5=[14,12,15,9,3] ∧
        (rows.getD (base+57) []).take 4=[8,9,5,13]) ∨
      ((rows.getD (base+55) []).getD 4 0=13 ∧
        (rows.getD (base+56) []).take 5=[14,12,15,9,7] ∧
        (rows.getD (base+57) []).take 4=[8,9,5,17])) := by
  obtain ⟨m,y,v,a,b,p⟩ := caps_phase57_five_incoming_fifths_profile
    width rows hc base hb hfive hfourth
  refine ⟨?_,?_⟩
  · simpa only [p.mval,p.acut] using p.scalar.1
  · rcases p.scalar.2 with ⟨hy,h56,h57⟩ | ⟨hy,h56,h57⟩
    · exact Or.inl ⟨p.yval.symm.trans hy,p.q56.trans h56,p.q57.trans h57⟩
    · exact Or.inr ⟨p.yval.symm.trans hy,p.q56.trans h56,p.q57.trans h57⟩

#print axioms caps_phase57_five_source56_profile
#print axioms caps_phase57_five_source56_fifths
#print axioms caps_phase57_five_width_six
#print axioms caps_phase57_five_incoming_fifths_profile
#print axioms caps_phase57_five_incoming_fifths_values
end W20ScalarT240.Terminal55SevenFifth
