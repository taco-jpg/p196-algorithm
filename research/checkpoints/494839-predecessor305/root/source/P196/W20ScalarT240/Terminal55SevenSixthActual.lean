import P196.W20ScalarT240.Terminal55SevenSixthAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual
import P196.W20ScalarT240.Terminal57FiveHighMiddleActual

namespace W20ScalarT240.Terminal55SevenSixth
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

private theorem actual_cut5
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 6≤width)
    (p : List Nat) (hp : (rows.getD t []).take 6=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 6) :
    highCarryAt (rows.getD t []) (scalarCarry t) 5=(p.getD 5 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 5<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 5 =
        ((rows.getD t []).getD 5 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 6)/10 :=
      highCarryAt_eq _ _ 5 hi
    _ = (p.getD 5 0+e.val)/10 := by
      rw [take_value _ _ 6 5 (by decide) hp,←he]

private theorem source_cut (w h : Nat)
    (remaining : (w,h)∈[(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)])
    (hw : w=13 ∨ w=17) : (w=13 ∧ h=0) ∨ (w=17 ∧ h=1) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at remaining
  omega

private theorem branch_from_values (v w h : Nat) (value : w=10+v)
    (selected : (w=13 ∧ h=0) ∨ (w=17 ∧ h=1)) :
    (v=3 ∧ h=0) ∨ (v=7 ∧ h=1) := by
  omega

/-- Both accepted profiles and all independent actual inlets are retained. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (m y v z u : Fin 19) (A B a b e : Fin 2) : Prop where
  prior : Terminal55SevenFifth.ActualProfile rows base m y v A B
  forward : ∃ w x r : Fin 19, ∃ f g h : Fin 2,
    Terminal57FiveHighMiddle.ActualProfile rows base w x r e f g h
  zval : z.val=(rows.getD (base+55) []).getD 5 0
  uval : u.val=(rows.getD (base+56) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  ecut : e.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  q55 : (rows.getD (base+55) []).take 6=[7,6,7,m.val,y.val,z.val]
  q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,v.val,u.val]
  q57 : (rows.getD (base+57) []).take 5=
    [8,9,5,10+v.val,fifth57 v.val u.val b.val]
  seed : SourceSeed m.val y.val v.val A.val
  u_eq : u.val=sixth56 z.val a.val
  cut55_link : (z.val+a.val)/10=A.val
  cut56_link : (u.val+b.val)/10=B.val
  fourth_val : (rows.getD (base+57) []).getD 3 0=10+v.val
  fifth_val : (rows.getD (base+57) []).getD 4 0=fifth57 v.val u.val b.val
  bounds : IncomingBounds v.val u.val e.val

theorem caps_phase57_five_incoming_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u : Fin 19, ∃ A B a b e : Fin 2,
      ActualProfile rows base m y v z u A B a b e := by
  obtain ⟨m,y,v,A,B,p⟩ :=
    Terminal55SevenFifth.caps_phase57_five_incoming_fifths_profile
      width rows hc base hb hfive hfourth
  have chosen := source_cut _ _ p.previous.prior.remaining hfourth
  obtain ⟨w,x,r,e,f,g,h,future⟩ :=
    Terminal57FiveHighMiddle.caps_phase57_five_high_middle_profile
      width rows hc base hb hfive chosen
  have seed : SourceSeed m.val y.val v.val A.val := by
    refine ⟨p.scalar.1,?_⟩
    rcases p.scalar.2 with ⟨hy,h56,_h57⟩ | ⟨hy,h56,_h57⟩
    · exact Or.inl ⟨hy,p.previous.vval.trans
        (take_value _ _ 5 4 (by decide) (p.q56.trans h56))⟩
    · exact Or.inr ⟨hy,p.previous.vval.trans
        (take_value _ _ 5 4 (by decide) (p.q56.trans h56))⟩
  have hw6 : 6≤width :=
    Terminal55SevenFifth.caps_phase57_five_width_six width rows hc base hb hfive
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let z0 := (rows.getD (base+55) []).getD 5 0
  have q55raw : (rows.getD (base+55) []).take 6=[7,6,7,m.val,y.val,z0] := by
    calc
      _ = (rows.getD (base+55) []).take 5 ++ [z0] :=
        take_succ_getD _ 5 (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide) hw6)
      _ = [7,6,7,m.val,y.val,z0] := congrArg (fun q : List Nat => q ++ [z0]) p.q55
  have zb : z0≤18 := ports55.2.2.1 z0
    (List.mem_of_mem_take (by rw [q55raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q55 : (rows.getD (base+55) []).take 6=[7,6,7,m.val,y.val,z.val] := q55raw
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have q56raw : (rows.getD (base+56) []).take 6=row56 m.val y.val z a := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) a.val).take 6 at out55
    simpa only [q55,row56] using out55
  have link55 := actual_cut5 width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) hw6 _ q55 a acut
  have first : (z.val+a.val)/10=A.val := link55.symm.trans p.acut.symm
  have literal56 := source_certificate m.val y.val v.val A.val z a seed first
  let u : Fin 19 := ⟨sixth56 z.val a.val,Nat.lt_succ_of_le (sixth_bound _ _)⟩
  have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,v.val,u.val] :=
    q56raw.trans literal56
  have uval : u.val=(rows.getD (base+56) []).getD 5 0 :=
    (take_value _ _ 6 5 (by decide) q56).symm
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  have q57raw : (rows.getD (base+57) []).take 5=moving57 v.val u b := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) b.val).take 5 at out56
    simpa only [q56,moving57] using out56
  have vchoices : v.val=3 ∨ v.val=7 := by
    rcases seed.2 with ⟨_hy,hv⟩ | ⟨_hy,hv⟩
    · exact Or.inl hv
    · exact Or.inr hv
  have q57 : (rows.getD (base+57) []).take 5=
      [8,9,5,10+v.val,fifth57 v.val u.val b.val] :=
    q57raw.trans (moving_certificate v.val u b vchoices)
  have link56 := actual_cut5 width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) hw6 _ q56 b bcut
  have second : (u.val+b.val)/10=B.val := link56.symm.trans p.previous.bcut.symm
  have fourthVal : (rows.getD (base+57) []).getD 3 0=10+v.val :=
    take_value _ _ 5 3 (by decide) q57
  have fifthVal : (rows.getD (base+57) []).getD 4 0=fifth57 v.val u.val b.val :=
    take_value _ _ 5 4 (by decide) q57
  have target : (fifth57 v.val u.val b.val+e.val)/10=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4 :=
    (actual_cut4 width rows hc (base+57) (phase_lt base 57 hb (by decide))
      (Nat.le_trans (by decide : 5≤6) hw6) _ q57 e future.acut).symm
  have branches := branch_from_values v.val _ _ fourthVal chosen
  have bounds : IncomingBounds v.val u.val e.val := by
    rcases branches with ⟨hv,cut0⟩ | ⟨hv,cut1⟩
    · exact Or.inl ⟨hv,thirteen_bounds u b e
        (by simpa only [hv] using target.trans cut0)⟩
    · exact Or.inr ⟨hv,seventeen_bounds u b e
        (by simpa only [hv] using target.trans cut1)⟩
  exact ⟨m,y,v,z,u,A,B,a,b,e,{
    prior := p
    forward := ⟨w,x,r,f,g,h,future⟩
    zval := rfl
    uval := uval
    acut := acut
    bcut := bcut
    ecut := future.acut
    q55 := q55
    q56 := q56
    q57 := q57
    seed := seed
    u_eq := rfl
    cut55_link := first
    cut56_link := second
    fourth_val := fourthVal
    fifth_val := fifthVal
    bounds := bounds }⟩

theorem caps_phase57_five_incoming_sixth_equations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    (rows.getD (base+56) []).getD 5 0=
      sixth56 ((rows.getD (base+55) []).getD 5 0)
        (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6) ∧
    (rows.getD (base+57) []).getD 4 0=
      fifth57 ((rows.getD (base+56) []).getD 4 0)
        ((rows.getD (base+56) []).getD 5 0)
        (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6) ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=
      ((rows.getD (base+56) []).getD 5 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6)/10 := by
  obtain ⟨m,y,v,z,u,A,B,a,b,e,p⟩ :=
    caps_phase57_five_incoming_sixth_profile width rows hc base hb hfive hfourth
  refine ⟨?_,?_,?_⟩
  · simpa only [p.uval,p.zval,p.acut] using p.u_eq
  · simpa only [p.prior.previous.vval,p.uval,p.bcut] using p.fifth_val
  · simpa only [p.prior.previous.bcut,p.uval,p.bcut] using p.cut56_link.symm

theorem caps_phase57_five_incoming_sixth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ((rows.getD (base+57) []).getD 3 0=13 ∧
      ThirteenBounds ((rows.getD (base+56) []).getD 5 0)
        (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)) ∨
    ((rows.getD (base+57) []).getD 3 0=17 ∧
      SeventeenBounds ((rows.getD (base+56) []).getD 5 0)
        (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)) := by
  obtain ⟨m,y,v,z,u,A,B,a,b,e,p⟩ :=
    caps_phase57_five_incoming_sixth_profile width rows hc base hb hfive hfourth
  rcases p.bounds with ⟨hv,h⟩ | ⟨hv,h⟩
  · apply Or.inl
    constructor
    · simpa only [hv] using p.fourth_val
    · simpa only [p.uval,p.ecut] using h
  · apply Or.inr
    constructor
    · simpa only [hv] using p.fourth_val
    · simpa only [p.uval,p.ecut] using h

#print axioms caps_phase57_five_incoming_sixth_profile
#print axioms caps_phase57_five_incoming_sixth_equations
#print axioms caps_phase57_five_incoming_sixth_bounds
end W20ScalarT240.Terminal55SevenSixth
