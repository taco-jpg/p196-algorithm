import P196.W20ScalarT240.Terminal53FourClosedAlgebra
import P196.W20ScalarT240.Terminal53CarryDomain
import P196.W20ScalarT240.Terminal57SevenClosedActual

namespace W20ScalarT240.Terminal53FourClosed
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤57) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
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

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k : Fin 3, base=80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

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

/-- Only the exterior checker is transported; the omitted suffix and scalar
inlet remain at the original time. Moving phase64 crops two cells to one. -/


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


structure ActualProfile (rows : List (List Nat)) (base : Nat) (b d : Fin 2) : Prop where
  history : OuterThird53Ports.CarryHistory 4
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3)
  cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=1
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 3
  cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=0
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3
  q53 : (rows.getD (base+53) []).take 3=[12,10,4]
  q54 : (rows.getD (base+54) []).take 3=[5,1,10]
  q55 : (rows.getD (base+55) []).take 3=[7,6,2]
  q56 : (rows.getD (base+56) []).take 3=[14,12,4]
  q57 : (rows.getD (base+57) []).take 2=[8,7]

theorem caps_phase53_four_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,4]) :
    ∃ b d : Fin 2, ActualProfile rows base b d := by
  have hw : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 : 53+80*lap.val=base+53 := by omega
  have time55 : 55+80*lap.val=base+55 := by omega
  have time56 : 56+80*lap.val=base+56 := by omega
  have history := OuterThird53Ports.caps_high_port_history width rows hw hc lap
  rw [time53,time55,time56] at history
  change OuterThird53Ports.CarryHistory ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) at history
  have third53 : (rows.getD (base+53) []).getD 2 0=4 :=
    take_value _ _ 3 2 (by decide) hentry
  rw [third53] at history
  have gates : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=1 ∧
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=0 := by
    simpa [OuterThird53Ports.CarryHistory] using history
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 3 (by decide) hw 3 (by decide)
  have a1 : a.val=1 := acut.trans gates.1
  have q54 : (rows.getD (base+54) []).take 3=row54 := by
    change (rows.getD (base+54) []).take 3=
      (step 53 ((rows.getD (base+53) []).take 3) a.val).take 3 at out53
    simpa only [hentry,a1,row54] using out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 3 (by decide) hw 3 (by decide)
  have q55 : (rows.getD (base+55) []).take 3=row55 b := by
    change (rows.getD (base+55) []).take 3=
      (step 54 ((rows.getD (base+54) []).take 3) b.val).take 3 at out54
    simpa only [q54,row55] using out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 3 (by decide) hw 3 (by decide)
  have c0 : c.val=0 := ccut.trans gates.2
  have q56 : (rows.getD (base+56) []).take 3=row56 b := by
    change (rows.getD (base+56) []).take 3=
      (step 55 ((rows.getD (base+55) []).take 3) c.val).take 3 at out55
    simpa only [q55,c0,row56] using out55
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 3 (by decide) hw 2 (by decide)
  have q57 : (rows.getD (base+57) []).take 2=row57 b d := by
    change (rows.getD (base+57) []).take 2=
      (step 56 ((rows.getD (base+56) []).take 3) d.val).take 2 at out56
    simpa only [q56,row57] using out56
  have trace := certificate b d
  exact ⟨b,d,{
    history := history, cut53 := gates.1, bcut := bcut, cut55 := gates.2,
    dcut := dcut, q53 := hentry, q54 := q54.trans trace.1,
    q55 := q55.trans trace.2.1, q56 := q56.trans trace.2.2.1,
    q57 := q57.trans trace.2.2.2 }⟩

theorem caps_phase53_ten_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,4]) : False := by
  obtain ⟨b,d,p⟩ := caps_phase53_four_profile width rows hc base hb hentry
  exact Terminal57SevenClosed.caps_phase57_seven_pair_excluded width rows hc base hb p.q57


private theorem take_three (q : List Nat) (h : 3≤q.length) :
    q.take 3=[q.getD 0 0,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at h
  | cons a q =>
    cases q with
    | nil => simp at h
    | cons b q =>
      cases q with
      | nil => simp at h
      | cons c q => rfl

theorem caps_phase53_third_ne_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+53) []).getD 2 0≠4 := by
  intro four
  have member := Terminal53CarryDomain.caps_phase53_pair_domain width rows hc base hb
  rw [four] at member
  have second : (rows.getD (base+53) []).getD 1 0=10 := by
    simpa [Terminal53CarryDomain.pairDomain] using member
  have domain : headDomain (base+53)=[12] := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head := caps_head_domain width rows hc (base+53) (phase_lt base 53 hb (by decide))
  rw [domain] at head
  have first : (rows.getD (base+53) []).getD 0 0=12 := by
    simpa only [headDigit,List.mem_singleton] using head
  have ports := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have hw := caps_width_five width rows hc
  have entry := take_three (rows.getD (base+53) []) (by rw [ports.1]; omega)
  rw [first,second,four] at entry
  exact caps_phase53_ten_four_excluded width rows hc base hb entry

#print axioms caps_phase53_four_profile
#print axioms caps_phase53_ten_four_excluded
#print axioms caps_phase53_third_ne_four
end W20ScalarT240.Terminal53FourClosed
