import P196.W20ScalarT240.Terminal61SixFourSixFifthAlgebra
import P196.W20ScalarT240.Terminal61SixFourFourthActual
import P196.W20ScalarT240.Terminal65ThirteenNextActual
import P196.W20ScalarT240.Terminal65ThirteenSevenFourthActual

namespace W20ScalarT240.Terminal61SixFourSixFifth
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


private theorem literal_third (q : List Nat) (z : Nat)
    (h : q∈[[5,13,6],[5,13,7],[5,13,8]]) (hz : q.getD 2 0=z) :
    q=[5,13,z] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> cases hz <;> rfl

private theorem entry_of_value (q : List Nat) (z : Nat)
    (h : q.take 3∈[[5,13,6],[5,13,7],[5,13,8]]) (hz : q.getD 2 0=z) :
    q.take 3=[5,13,z] :=
  literal_third (q.take 3) z h
    ((take_value q (q.take 3) 3 2 (by decide) rfl).symm.trans hz)

private theorem mode65 (y z a b c v A : Nat)
    (p : Terminal65Third.Selection y z a b c v) (hy : y=13)
    (source : (A=0 ∧ z=6) ∨ (A=0 ∧ z=7) ∨ (A=1 ∧ z=8)) : a=A := by
  subst y
  rcases source with ⟨hA,hz⟩ | ⟨hA,hz⟩ | ⟨hA,hz⟩
  · subst A
    subst z
    have h : a=0 ∧ c=1 ∧ v=10 := by simpa [Terminal65Third.Selection] using p
    exact h.1
  · subst A
    subst z
    have h : a=0 ∧ c=1 ∧ v=14 := by simpa [Terminal65Third.Selection] using p
    exact h.1
  · subst A
    subst z
    have h : a=1 ∧ c=0 ∧ v=10 := by simpa [Terminal65Third.Selection] using p
    exact h.1

structure ActualTrace (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  prior61 : ∃ A B C D : Fin 2,
    Terminal61SixFourFourth.ActualProfile rows base 6 A B C D
  prior65 : ∃ y z : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y z A B C D
  xval : x.val=(rows.getD (base+61) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5
  ecut : e.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  q61 : (rows.getD (base+61) []).take 5=[7,6,4,6,x.val]
  q62 : (rows.getD (base+62) []).take 5=row62 x a
  q63 : (rows.getD (base+63) []).take 5=row63 x a b
  q64 : (rows.getD (base+64) []).take 5=row64 x a b c
  q65 : (rows.getD (base+65) []).take 4=row65 x a b c d

private theorem actual_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,6]) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualTrace rows base x a b c d e := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have entry3 : (rows.getD (base+61) []).take 3=[7,6,4] := by
    have cropped := congrArg (List.take 3) hentry
    simpa only [List.take_take] using cropped
  obtain ⟨r,A,B,C,D,prior61⟩ :=
    Terminal61SixFourFourth.caps_phase61_six_four_fourth_profile width rows hc base hb entry3
  have rv : r.val=6 := prior61.rval.trans (take_value _ _ 4 3 (by decide) hentry)
  have req : r=(6 : Fin 19) := Fin.ext rv
  subst r
  obtain ⟨y,z,E,F,G,H,prior65⟩ := Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have ports := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let x0 := (rows.getD (base+61) []).getD 4 0
  have raw61 : (rows.getD (base+61) []).take 5=[7,6,4,6,x0] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [7,6,4,6,x0] := by rw [hentry]; rfl
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw61]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q61 : (rows.getD (base+61) []).take 5=[7,6,4,6,x.val] := raw61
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
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (rows.getD (base+64) []).take 5=row64 x a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    simpa only [q63,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=row65 x a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    simpa only [q64,row65] using out64
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4,
    Nat.lt_succ_of_le (ports65.2.2.2.2.1 4)⟩
  exact ⟨x,a,b,c,d,e,{
    prior61 := ⟨A,B,C,D,prior61⟩
    prior65 := ⟨y,z,E,F,G,H,prior65⟩
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := rfl
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65 }⟩

/-- Conditional future producers retain their complete actual witnesses.
The public caller supplies no future-row or extra width premise. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  trace : ActualTrace rows base x a b c d e
  targets : Targets (row65 x a b c d) e.val
  selected : Profile x.val a.val b.val c.val d.val e.val
    (row62 x a) (row63 x a b) (row64 x a b c) (row65 x a b c d)
  seven_future : (rows.getD (base+65) []).take 3=[5,13,7] →
    ∃ w : Fin 19, ∃ A B C D : Fin 2,
      Terminal65ThirteenSevenFourth.ActualProfile rows base w A B C D
  eight_future : (rows.getD (base+65) []).take 3=[5,13,8] →
    ∃ w : Fin 19, ∃ A B C D : Fin 2,
      Terminal65ThirteenNext.EightActualProfile rows base w A B C D

theorem caps_phase61_six_four_six_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,6]) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e := by
  obtain ⟨x,a,b,c,d,e,p⟩ := actual_transport width rows hc base hb hentry
  obtain ⟨A,B,C,D,prior61⟩ := p.prior61
  obtain ⟨y,z,E,F,G,H,prior65⟩ := p.prior65
  have selected := six_prior A.val C.val _ _ _ _ _ prior61.scalar
  have source :
      (A.val=0 ∧ (rows.getD (base+65) []).take 3=[5,13,6]) ∨
      (A.val=0 ∧ (rows.getD (base+65) []).take 3=[5,13,7]) ∨
      (A.val=1 ∧ (rows.getD (base+65) []).take 3=[5,13,8]) := by
    rcases selected with ⟨ha,hq⟩ | ⟨ha,hq⟩ | ⟨ha,hq⟩
    · exact Or.inl ⟨ha,prior61.q65.trans hq⟩
    · exact Or.inr (Or.inl ⟨ha,prior61.q65.trans hq⟩)
    · exact Or.inr (Or.inr ⟨ha,prior61.q65.trans hq⟩)
  have zsource : (A.val=0 ∧ z.val=6) ∨ (A.val=0 ∧ z.val=7) ∨
      (A.val=1 ∧ z.val=8) := by
    rcases source with ⟨ha,hq⟩ | ⟨ha,hq⟩ | ⟨ha,hq⟩
    · exact Or.inl ⟨ha,prior65.third65_eq.trans (take_value _ _ 3 2 (by decide) hq)⟩
    · exact Or.inr (Or.inl ⟨ha,prior65.third65_eq.trans (take_value _ _ 3 2 (by decide) hq)⟩)
    · exact Or.inr (Or.inr ⟨ha,prior65.third65_eq.trans (take_value _ _ 3 2 (by decide) hq)⟩)
  have hy : y.val=13 :=
    prior65.second65_eq.trans (take_value _ _ 2 1 (by decide) prior61.pair65)
  have mode := mode65 y.val z.val E.val F.val G.val _ A.val prior65.selection hy zsource
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 4 hw5 _ p.q61 a p.acut
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 e p.ecut
  have link : ((row65 x a b c d).getD 3 0+e.val)/10=(x.val+a.val)/10 :=
    rec65.symm.trans ((prior65.carry65_eq.symm.trans mode).trans (prior61.acut.trans rec61))
  have members : (rows.getD (base+65) []).take 3∈[[5,13,6],[5,13,7],[5,13,8]] := by
    rcases source with ⟨_,hq⟩ | ⟨_,hq⟩ | ⟨_,hq⟩ <;> rw [hq] <;> simp
  have cropped : (rows.getD (base+65) []).take 3=(row65 x a b c d).take 3 := by
    have h := congrArg (List.take 3) p.q65
    simpa only [List.take_take] using h
  have future : Targets (row65 x a b c d) e.val := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [←cropped]
      exact members
    · intro hz hnine
      have actualThird : (rows.getD (base+65) []).getD 2 0=6 :=
        (take_value _ _ 4 2 (by decide) p.q65).trans hz
      have actualFourth : (rows.getD (base+65) []).getD 3 0=9 :=
        (take_value _ _ 4 3 (by decide) p.q65).trans hnine
      have entry := entry_of_value _ 6 members actualThird
      have ports65 := edge_ports width (base+65) _ _
        (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
      have entry4 : (rows.getD (base+65) []).take 4=[5,13,6,9] := by
        rw [take_succ_getD _ 3 (by
          rw [ports65.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4),entry,actualFourth]
        rfl
      exact Terminal65ThirteenNext.caps_phase65_thirteen_six_nine_excluded
        width rows hc base hb entry4
    · intro hz
      have actualThird : (rows.getD (base+65) []).getD 2 0=7 :=
        (take_value _ _ 4 2 (by decide) p.q65).trans hz
      have entry := entry_of_value _ 7 members actualThird
      have ports := Terminal65ThirteenSevenFourth.caps_phase65_thirteen_seven_fourth_ports
        width rows hc base hb entry
      have image := ports.1
      rw [take_value _ _ 4 3 (by decide) p.q65,←p.ecut] at image
      exact image
    · intro hz
      have actualThird : (rows.getD (base+65) []).getD 2 0=8 :=
        (take_value _ _ 4 2 (by decide) p.q65).trans hz
      have entry := entry_of_value _ 8 members actualThird
      have ports := Terminal65ThirteenNext.caps_phase65_thirteen_eight_ports
        width rows hc base hb entry
      have image :
          (((rows.getD (base+65) []).getD 3 0=9 ∨
             (rows.getD (base+65) []).getD 3 0=14) ∧
            highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1) ∨
          ((rows.getD (base+65) []).getD 3 0=10 ∧
            highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0) := by
        rcases ports.1 with ⟨hw,he,_⟩ | ⟨hw,he⟩
        · exact Or.inl ⟨hw,he⟩
        · exact Or.inr ⟨hw,he⟩
      rw [take_value _ _ 4 3 (by decide) p.q65,←p.ecut] at image
      exact image
  exact ⟨x,a,b,c,d,e,{
    trace := p
    targets := future
    selected := certificate x a b c d e link future
    seven_future := fun entry =>
      Terminal65ThirteenSevenFourth.caps_phase65_thirteen_seven_fourth_profile
        width rows hc base hb entry
    eight_future := fun entry =>
      Terminal65ThirteenNext.caps_phase65_thirteen_eight_profile width rows hc base hb entry }⟩

theorem caps_phase61_six_four_six_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,6]) :
    (rows.getD (base+61) []).getD 4 0∈[0,1,4,5,6,8,9,10,11,12,14,15,16,17] := by
  obtain ⟨x,a,b,c,d,e,p⟩ := caps_phase61_six_four_six_fifth_profile
    width rows hc base hb hentry
  simpa only [p.trace.xval] using profile_values _ _ _ _ _ _ _ _ _ _ p.selected

theorem caps_phase61_six_four_six_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,6,4,6]) :
    (rows.getD (base+61) []).getD 4 0≠2 ∧
      (rows.getD (base+61) []).getD 4 0≠3 := by
  have h := caps_phase61_six_four_six_fifth_values width rows hc base hb hentry
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

#print axioms caps_phase61_six_four_six_fifth_profile
#print axioms caps_phase61_six_four_six_fifth_values
#print axioms caps_phase61_six_four_six_small_fifth_excluded
end W20ScalarT240.Terminal61SixFourSixFifth
