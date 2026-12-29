import P196.W20ScalarT240.Terminal53RemainingReturnAlgebra
import P196.W20ScalarT240.Terminal53FourClosedActual
import P196.W20ScalarT240.Terminal53SixMovingActual
import P196.W20ScalarT240.Terminal53FiveNineActual
import P196.W20ScalarT240.Terminal53FifteenReturnActual
import P196.W20ScalarT240.Terminal53SevenReturnActual

namespace W20ScalarT240.Terminal53RemainingReturn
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

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k : Fin 3, base=80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 5) (a b c d : Fin 2) : Prop where
  later57 : ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal57NineComplete.ActualProfile rows base z A B C D
  history : OuterThird53Ports.CarryHistory (sourcePair i).2
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3)
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 3
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3
  q53 : (rows.getD (base+53) []).take 3=row53 i
  q54 : (rows.getD (base+54) []).take 3=row54 i a
  q55 : (rows.getD (base+55) []).take 3=row55 i a b
  q56 : (rows.getD (base+56) []).take 3=row56 i a b c
  q57 : (rows.getD (base+57) []).take 2=row57 i a b c d
  pair57 : (rows.getD (base+57) []).take 2=[8,9]
  scalar : Result i.val a.val c.val (row56 i a b c)

theorem caps_phase53_remaining_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i : Fin 5) (hentry : (rows.getD (base+53) []).take 3=row53 i) :
    ∃ a b c d : Fin 2, ActualProfile rows base i a b c d := by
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
  have third53 : (rows.getD (base+53) []).getD 2 0=(sourcePair i).2 :=
    take_value _ _ 3 2 (by decide) hentry
  rw [third53] at history
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 3 (by decide) hw 3 (by decide)
  have q54 : (rows.getD (base+54) []).take 3=row54 i a := by
    change (rows.getD (base+54) []).take 3=
      (step 53 ((rows.getD (base+53) []).take 3) a.val).take 3 at out53
    simpa only [hentry,row54] using out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 3 (by decide) hw 3 (by decide)
  have q55 : (rows.getD (base+55) []).take 3=row55 i a b := by
    change (rows.getD (base+55) []).take 3=
      (step 54 ((rows.getD (base+54) []).take 3) b.val).take 3 at out54
    simpa only [q54,row55] using out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 3 (by decide) hw 3 (by decide)
  have q56 : (rows.getD (base+56) []).take 3=row56 i a b c := by
    change (rows.getD (base+56) []).take 3=
      (step 55 ((rows.getD (base+55) []).take 3) c.val).take 3 at out55
    simpa only [q55,row56] using out55
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 3 (by decide) hw 2 (by decide)
  have q57 : (rows.getD (base+57) []).take 2=row57 i a b c d := by
    change (rows.getD (base+57) []).take 2=
      (step 56 ((rows.getD (base+56) []).take 3) d.val).take 2 at out56
    simpa only [q56,row57] using out56
  have nested : OuterThird53Ports.CarryHistory (sourcePair i).2 a.val c.val d.val := by
    simpa only [acut,ccut,dcut] using history
  have pair57 := Terminal57TwoFullClosed.caps_phase57_nine_pair width rows hc base hb
  obtain ⟨z,A,B,C,D,later⟩ :=
    Terminal57NineComplete.caps_phase57_nine_complete_profile width rows hc base hb pair57
  have result := certificate i a b c d nested (q57.symm.trans pair57)
  exact ⟨a,b,c,d,{
    later57 := ⟨z,A,B,C,D,later⟩
    history := history
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q53 := hentry
    q54 := q54
    q55 := q55
    q56 := q56
    q57 := q57
    pair57 := pair57
    scalar := result }⟩

def SourceProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  (∃ i : Fin 5, ∃ a b c d : Fin 2, ActualProfile rows base i a b c d) ∨
  (∃ b d : Fin 2, Terminal53FiveNine.ActualProfile rows base b d) ∨
  (∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal53SevenReturn.ActualProfile rows base w a b c d) ∨
  (∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal53FifteenReturn.ActualProfile rows base w a b c d)

structure GlobalProfile (rows : List (List Nat)) (base : Nat) : Prop where
  later57 : ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal57NineComplete.ActualProfile rows base z A B C D
  source : SourceProfile rows base
  at56 : (rows.getD (base+56) []).take 3=[14,12,6] ∨
    (rows.getD (base+56) []).take 3=[14,12,15]

/-- The established ten-pair domain is composed with its existing exclusions
and return profiles. Every surviving source profile remains available. -/
theorem caps_phase53_all_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    GlobalProfile rows base := by
  have hw : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have pair57 := Terminal57TwoFullClosed.caps_phase57_nine_pair width rows hc base hb
  obtain ⟨z,A,B,C,D,later⟩ :=
    Terminal57NineComplete.caps_phase57_nine_complete_profile width rows hc base hb pair57
  have member := Terminal53CarryDomain.caps_phase53_pair_domain width rows hc base hb
  have domain : headDomain (base+53)=[12] := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head := caps_head_domain width rows hc (base+53) (phase_lt base 53 hb (by decide))
  rw [domain] at head
  have first : (rows.getD (base+53) []).getD 0 0=12 := by
    simpa only [headDigit,List.mem_singleton] using head
  have ports := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have pref : (rows.getD (base+53) []).take 3=
      [12,(rows.getD (base+53) []).getD 1 0,(rows.getD (base+53) []).getD 2 0] := by
    have p := take_three (rows.getD (base+53) []) (by rw [ports.1]; exact hw)
    simpa only [first] using p
  have entry_of_pair (s t : Nat)
      (hs : (rows.getD (base+53) []).getD 1 0=s)
      (ht : (rows.getD (base+53) []).getD 2 0=t) :
      (rows.getD (base+53) []).take 3=[12,s,t] := by
    simpa only [hs,ht] using pref
  have remaining_case (i : Fin 5)
      (hi : (rows.getD (base+53) []).take 3=row53 i) :
      SourceProfile rows base ∧
        ((rows.getD (base+56) []).take 3=[14,12,6] ∨
          (rows.getD (base+56) []).take 3=[14,12,15]) := by
    obtain ⟨a,b,c,d,p⟩ := caps_phase53_remaining_return_profile width rows hc base hb i hi
    have values := result_prefix _ _ _ _ p.scalar
    refine ⟨Or.inl ⟨i,a,b,c,d,p⟩,?_⟩
    rcases values with six | fifteen
    · exact Or.inl (p.q56.trans six)
    · exact Or.inr (p.q56.trans fifteen)
  have cover : SourceProfile rows base ∧
      ((rows.getD (base+56) []).take 3=[14,12,6] ∨
        (rows.getD (base+56) []).take 3=[14,12,15]) := by
    simp only [Terminal53CarryDomain.pairDomain,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at member
    rcases member with ⟨hy,hz⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩ |
      ⟨hy,hz⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩ | ⟨hy,hz⟩
    · apply remaining_case 0
      change (rows.getD (base+53) []).take 3=[12,10,2]
      exact entry_of_pair 10 2 hy hz
    · exact False.elim
        (Terminal53FourClosed.caps_phase53_third_ne_four width rows hc base hb hz)
    · obtain ⟨b,d,p⟩ := Terminal53FiveNine.caps_phase53_five_nine_profile
        width rows hc base hb (entry_of_pair 10 5 hy hz)
      exact ⟨Or.inr (Or.inl ⟨b,d,p⟩),Or.inl p.q56⟩
    · exact False.elim
        (Terminal53SixMoving.caps_phase53_third_ne_six width rows hc base hb hz)
    · obtain ⟨w,a,b,c,d,p⟩ := Terminal53SevenReturn.caps_phase53_seven_return_profile
        width rows hc base hb (entry_of_pair 10 7 hy hz)
      exact ⟨Or.inr (Or.inr (Or.inl ⟨w,a,b,c,d,p⟩)),Or.inr p.triple56⟩
    · apply remaining_case 1
      change (rows.getD (base+53) []).take 3=[12,14,10]
      exact entry_of_pair 14 10 hy hz
    · apply remaining_case 2
      change (rows.getD (base+53) []).take 3=[12,14,11]
      exact entry_of_pair 14 11 hy hz
    · apply remaining_case 3
      change (rows.getD (base+53) []).take 3=[12,14,12]
      exact entry_of_pair 14 12 hy hz
    · apply remaining_case 4
      change (rows.getD (base+53) []).take 3=[12,14,14]
      exact entry_of_pair 14 14 hy hz
    · obtain ⟨w,a,b,c,d,p⟩ := Terminal53FifteenReturn.caps_phase53_fifteen_profile
        width rows hc base hb (entry_of_pair 14 15 hy hz)
      have six : (rows.getD (base+56) []).take 3=[14,12,6] := by
        simpa only [List.take_take] using congrArg (List.take 3) p.fixed56
      exact ⟨Or.inr (Or.inr (Or.inr ⟨w,a,b,c,d,p⟩)),Or.inl six⟩
  exact {
    later57 := ⟨z,A,B,C,D,later⟩
    source := cover.1
    at56 := cover.2 }

theorem caps_phase56_six_or_fifteen_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+56) []).take 3=[14,12,6] ∨
      (rows.getD (base+56) []).take 3=[14,12,15] :=
  (caps_phase53_all_return_profile width rows hc base hb).at56

#print axioms caps_phase53_remaining_return_profile
#print axioms caps_phase53_all_return_profile
#print axioms caps_phase56_six_or_fifteen_prefix
end W20ScalarT240.Terminal53RemainingReturn
