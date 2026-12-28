import P196.W20ScalarT240.Terminal50NineLowCutsAlgebra
import P196.W20ScalarT240.Terminal49ThreeNineActual
import P196.W20ScalarT240.OuterThird53Ports
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal50NineLowCuts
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
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+a.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←ha]

private theorem fourth53_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+53) []).getD 2 0=14) :
    9≤(rows.getD (base+53) []).getD 3 0 := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, base=80*k.val := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have time53 : 53+80*k.val=base+53 := by omega
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have bounds := OuterThird53Ports.caps_fourth_obstructions width rows hw hc k
  dsimp only at bounds
  rw [time53,hthird] at bounds
  exact (bounds.1 (Or.inl (by decide))).1

/-- Both zero cuts refer to the same actual50/51 rows. The next omitted
inlets remain separately bound at50,51,52 throughout the contradiction. -/
theorem caps_phase50_0899_low_cuts_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+50) []).take 4=[0,8,9,9])
    (hcut50 : highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 4=0)
    (hcut51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4=0) :
    False := by
  have hw : 5≤width := caps_width_five width rows hc
  have ports := edge_ports width (base+50) _ _
    (actual_edge width rows hc _ (phase_lt base 50 hb (by decide)))
  let x0 := (rows.getD (base+50) []).getD 4 0
  have raw50 : (rows.getD (base+50) []).take 5=[0,8,9,9,x0] := by
    calc
      _ = (rows.getD (base+50) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
      _ = [0,8,9,9,x0] := congrArg (fun q : List Nat => q ++ [x0]) hentry
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw50]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have p50 : (rows.getD (base+50) []).take 5=[0,8,9,9,x.val] := raw50
  obtain ⟨b,braw,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5 := braw
  have p51 : (rows.getD (base+51) []).take 5=row51 x b := by
    change (rows.getD (base+51) []).take 5=
      (step 50 ((rows.getD (base+50) []).take 5) b.val).take 5 at e50
    simpa only [p50,row51] using e50
  obtain ⟨c,craw,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5 := craw
  have p52 : (rows.getD (base+52) []).take 5=row52 x b c := by
    change (rows.getD (base+52) []).take 5=
      (step 51 ((rows.getD (base+51) []).take 5) c.val).take 5 at e51
    simpa only [p51,row52] using e51
  obtain ⟨d,draw,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5 := draw
  have p53 : (rows.getD (base+53) []).take 4=row53 x b c d := by
    change (rows.getD (base+53) []).take 4=
      (step 52 ((rows.getD (base+52) []).take 5) d.val).take 4 at e52
    simpa only [p52,row53] using e52
  have link50 : highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 4=
      (x.val+b.val)/10 :=
    actual_cut4 width rows hc _ (phase_lt base 50 hb (by decide)) hw _ p50 b bcut
  have link51 := actual_cut4 width rows hc _
    (phase_lt base 51 hb (by decide)) hw _ p51 c ccut
  have selected := certificate x b c d (link50.symm.trans hcut50) (link51.symm.trans hcut51)
  have actual53 : (rows.getD (base+53) []).take 4=[12,14,14,7+d.val] :=
    p53.trans selected.2.2.2.2
  have third53 : (rows.getD (base+53) []).getD 2 0=14 :=
    take_value _ _ 4 2 (by decide) actual53
  have fourth53 : (rows.getD (base+53) []).getD 3 0=7+d.val :=
    take_value _ _ 4 3 (by decide) actual53
  have lower := fourth53_lower width rows hc base hb third53
  rw [fourth53] at lower
  have hd := d.isLt
  omega

private theorem refined_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (y : Fin 19) (a b c d : Fin 2)
    (p : Terminal49ThreeNine.ActualProfile rows base y a b c d)
    (hy : y.val=9 ∨ y.val=14) (ha : a.val=1) :
    c.val=1 ∧ (rows.getD (base+53) []).getD 2 0=15 := by
  have selected := selection_projection y.val a.val b.val c.val _ _ p.selected hy ha
  have old50 : (rows.getD (base+50) []).take 4=Terminal49ThreeNine.q50 y a :=
    p.prior.prior.q50
  have fixed50 := old50.trans (source_row50 y a hy ha)
  have cut50 : highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 4=0 :=
    p.prior.prior.bcut.symm.trans selected.1
  have nonzero : c.val≠0 := by
    intro hzero
    exact caps_phase50_0899_low_cuts_excluded width rows hc base hb fixed50 cut50
      (p.prior.prior.ccut.symm.trans hzero)
  have cone : c.val=1 := by
    have bound := c.isLt
    omega
  exact ⟨cone,by simpa only [cone] using selected.2.1⟩

theorem caps_phase49_nine_fourteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 3=[10,3,9])
    (hsource : (rows.getD (base+49) []).getD 3 0=9 ∨
      ((rows.getD (base+49) []).getD 3 0=14 ∧
        highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=1)) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2,
      Terminal49ThreeNine.ActualProfile rows base y a b c d ∧
      c.val=1 ∧ (rows.getD (base+53) []).getD 2 0=15 := by
  obtain ⟨y,a,b,c,d,p⟩ :=
    Terminal49ThreeNine.caps_phase49_three_nine_profile width rows hc base hb hentry
  have source : (y.val=9 ∨ y.val=14) ∧ a.val=1 := by
    rcases hsource with hnine | ⟨hfourteen,hcut⟩
    · have hy : y.val=9 := p.prior.prior.yval.trans hnine
      have old := Terminal49ThreeNine.source_pairs y.val a.val _ p.prior.prior.selected
      exact ⟨Or.inl hy,source_nine_cut y.val a.val old hy⟩
    · exact ⟨Or.inr (p.prior.prior.yval.trans hfourteen),p.prior.prior.acut.trans hcut⟩
  exact ⟨y,a,b,c,d,p,refined_selection width rows hc base hb y a b c d p source.1 source.2⟩

theorem caps_phase49_nine_return_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 3=[10,3,9])
    (hfourth : (rows.getD (base+49) []).getD 3 0=9) :
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4=1 ∧
    (rows.getD (base+53) []).getD 2 0=15 := by
  obtain ⟨y,a,b,c,d,p,hc1,hz⟩ :=
    caps_phase49_nine_fourteen_refined_profile width rows hc base hb hentry (Or.inl hfourth)
  exact ⟨p.prior.prior.ccut.symm.trans hc1,hz⟩

theorem caps_phase49_fourteen_high_return_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 3=[10,3,9])
    (hfourth : (rows.getD (base+49) []).getD 3 0=14)
    (hcut : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=1) :
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 4=1 ∧
    (rows.getD (base+53) []).getD 2 0=15 := by
  obtain ⟨y,a,b,c,d,p,hc1,hz⟩ :=
    caps_phase49_nine_fourteen_refined_profile width rows hc base hb hentry
      (Or.inr ⟨hfourth,hcut⟩)
  exact ⟨p.prior.prior.ccut.symm.trans hc1,hz⟩

#print axioms caps_phase50_0899_low_cuts_excluded
#print axioms caps_phase49_nine_fourteen_refined_profile
#print axioms caps_phase49_nine_return_fifteen
#print axioms caps_phase49_fourteen_high_return_fifteen
end W20ScalarT240.Terminal50NineLowCuts
