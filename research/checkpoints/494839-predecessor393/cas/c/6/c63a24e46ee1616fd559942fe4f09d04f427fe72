import P196.W20ScalarT240.Terminal53RemainingReturnActual
import P196.W20ScalarT240.Terminal56SixProfileAlgebra
import P196.W20ScalarT240.Terminal56FifteenLowerAlgebra

namespace W20ScalarT240.Terminal56SixOrFifteen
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

private theorem source_bound (z : Nat) (h : z=6 ∨ z=15) : z≤18 := by
  rcases h with rfl | rfl <;> decide

private theorem large_values (v : Nat) (hv : v∈[0,1,2,3,5,7]) (hlo : 5≤v) :
    v=5 ∨ v=7 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  omega

private theorem six_value (v : Nat) (hv : v=5 ∨ v=7) (hlo : 6≤v) : v=7 := by
  omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z w : Fin 19) (d : Fin 2) : Prop where
  prior : Terminal53RemainingReturn.GlobalProfile rows base
  zval : z.val=(rows.getD (base+56) []).getD 2 0
  wval : w.val=(rows.getD (base+56) []).getD 3 0
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  source : z.val=6 ∨ z.val=15
  q56 : (rows.getD (base+56) []).take 4=[14,12,z.val,w.val]
  q57 : (rows.getD (base+57) []).take 3=
    (step 56 [14,12,z.val,w.val] d.val).take 3
  lower : 5≤(rows.getD (base+57) []).getD 2 0
  selected : (rows.getD (base+57) []).getD 2 0=5 ∨
    (rows.getD (base+57) []).getD 2 0=7
  six_selected : z.val=6 → (rows.getD (base+57) []).getD 2 0=7

/-- The moving56 suffix is actual cut4 on that same row. Its lower bound is
joined to the retained complete57 domain, with no added width assumption. -/
theorem caps_global_moving56_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ z w : Fin 19, ∃ d : Fin 2, ActualProfile rows base z w d := by
  have prior := Terminal53RemainingReturn.caps_phase53_all_return_profile
    width rows hc base hb
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  let z0 := (rows.getD (base+56) []).getD 2 0
  have zcases : z0=6 ∨ z0=15 := by
    rcases prior.at56 with six | fifteen
    · exact Or.inl (take_value _ _ 3 2 (by decide) six)
    · exact Or.inr (take_value _ _ 3 2 (by decide) fifteen)
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le (source_bound z0 zcases)⟩
  have zsource : z.val=6 ∨ z.val=15 := zcases
  have triple : (rows.getD (base+56) []).take 3=[14,12,z.val] := by
    rcases prior.at56 with six | fifteen
    · have hz : z.val=6 := take_value _ _ 3 2 (by decide) six
      simpa only [hz] using six
    · have hz : z.val=15 := take_value _ _ 3 2 (by decide) fifteen
      simpa only [hz] using fifteen
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  let w0 := (rows.getD (base+56) []).getD 3 0
  have raw56 : (rows.getD (base+56) []).take 4=[14,12,z.val,w0] := by
    calc
      _ = (rows.getD (base+56) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [ports56.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
      _ = [14,12,z.val,w0] := congrArg (fun q : List Nat => q ++ [w0]) triple
  have wb : w0≤18 := ports56.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw56]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q56 : (rows.getD (base+56) []).take 4=[14,12,z.val,w.val] := raw56
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=
      (step 56 [14,12,z.val,w.val] d.val).take 3 := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at out56
    simpa only [q56] using out56
  have value57 : (rows.getD (base+57) []).getD 2 0=
      ((step 56 [14,12,z.val,w.val] d.val).take 3).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q57
  have lower : 5≤(rows.getD (base+57) []).getD 2 0 := by
    rcases zsource with six | fifteen
    · rw [value57,six]
      exact Nat.le_trans (by decide : 5≤6) (Terminal56SixProfile.third_lower w d)
    · rw [value57,fifteen]
      exact Terminal56FifteenLower.third_lower w d
  obtain ⟨x,A,B,C,D,later⟩ := prior.later57
  have member : (rows.getD (base+57) []).getD 2 0∈[0,1,2,3,5,7] := by
    rw [←later.third57_eq]
    exact later.third57_values
  have selected := large_values _ member lower
  have six_selected : z.val=6 → (rows.getD (base+57) []).getD 2 0=7 := by
    intro six
    have stronger : 6≤(rows.getD (base+57) []).getD 2 0 := by
      rw [value57,six]
      exact Terminal56SixProfile.third_lower w d
    exact six_value _ selected stronger
  exact ⟨z,w,d,{
    prior := prior
    zval := rfl
    wval := rfl
    dcut := dcut
    source := zsource
    q56 := q56
    q57 := q57
    lower := lower
    selected := selected
    six_selected := six_selected }⟩

theorem caps_phase57_five_or_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+57) []).getD 2 0=5 ∨
      (rows.getD (base+57) []).getD 2 0=7 := by
  obtain ⟨z,w,d,p⟩ := caps_global_moving56_profile width rows hc base hb
  exact p.selected

theorem caps_phase57_five_or_seven_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+57) []).take 3=[8,9,5] ∨
      (rows.getD (base+57) []).take 3=[8,9,7] := by
  obtain ⟨z,w,d,p⟩ := caps_global_moving56_profile width rows hc base hb
  obtain ⟨x,A,B,C,D,later⟩ := p.prior.later57
  rcases p.selected with five | seven
  · exact Or.inl (later.prefix57.trans
      (congrArg (fun v : Nat => [8,9,v]) (later.third57_eq.trans five)))
  · exact Or.inr (later.prefix57.trans
      (congrArg (fun v : Nat => [8,9,v]) (later.third57_eq.trans seven)))

theorem caps_phase56_six_phase57_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+57) []).getD 2 0=7 := by
  obtain ⟨z,w,d,p⟩ := caps_global_moving56_profile width rows hc base hb
  have six : z.val=6 := p.zval.trans (take_value _ _ 3 2 (by decide) hentry)
  exact p.six_selected six

#print axioms caps_global_moving56_profile
#print axioms caps_phase57_five_or_seven
#print axioms caps_phase57_five_or_seven_prefix
#print axioms caps_phase56_six_phase57_seven
end W20ScalarT240.Terminal56SixOrFifteen
