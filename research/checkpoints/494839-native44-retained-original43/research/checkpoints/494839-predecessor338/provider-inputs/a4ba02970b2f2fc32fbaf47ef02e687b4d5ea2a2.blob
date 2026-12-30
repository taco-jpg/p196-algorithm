import P196.W20ScalarT240.Terminal56SixFifteenWidthEightAlgebra
import P196.W20ScalarT240.Terminal55ThreeFiveSevenActual

namespace W20ScalarT240.Terminal56SixFifteenWidthEight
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


private theorem physical_seventh (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 6 0=scalar t := by
  simpa only [tailDigit] using caps_scalar_tail 7 rows hc t ht

private theorem physical_cut7 (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 7=scalarCarry t := by
  have ports := edge_ports 7 t _ _ (actual_edge 7 rows hc t ht)
  simpa only [ports.1] using highCarryAt_length (rows.getD t []) (scalarCarry t)

private theorem physical_cut6 (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=
      (scalar t+scalarCarry t)/10 := by
  have ports := edge_ports 7 t _ _ (actual_edge 7 rows hc t ht)
  have hi : 6<(rows.getD t []).length := by rw [ports.1]; decide
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 6 =
        ((rows.getD t []).getD 6 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 7)/10 :=
      highCarryAt_eq _ _ 6 hi
    _ = (scalar t+scalarCarry t)/10 := by
      rw [physical_seventh rows hc t ht,physical_cut7 rows hc t ht]

private theorem physical_extend (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240)
    (p : List Nat) (hp : (rows.getD t []).take 6=p) :
    (rows.getD t []).take 7=p ++ [scalar t] := by
  have ports := edge_ports 7 t _ _ (actual_edge 7 rows hc t ht)
  calc
    _ = (rows.getD t []).take 6 ++ [(rows.getD t []).getD 6 0] :=
      take_succ_getD _ 6 (by rw [ports.1]; decide)
    _ = p ++ [scalar t] := by rw [hp,physical_seventh rows hc t ht]

private theorem high55_image
    (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2)
    (p : Terminal55ThreeFiveSeven.FifteenProfile rows base i y z g A B C D v f)
    (hf : f.val=1) :
    (rows.getD (base+56) []).take 6=[14,12,6,10,15,3] ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 := by
  have image : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=y.val :=
    (take_value _ _ 6 5 (by decide) p.q56).symm.trans p.prior.yval.symm
  have image1 : (high56 v).getD 5 0=y.val := by
    simpa only [high56,hf] using image
  have link : (v.val+1)/10=1 := by simpa only [hf] using p.link55
  have choices := selected_values _ _ _ p.selected
  have outputs : (high56 v).getD 5 0=3 ∨ (high56 v).getD 5 0=4 ∨
      (high56 v).getD 5 0=8 := by rw [image1]; exact choices
  have v11 := high_exit_source v p.vbound link outputs
  have q56 : (rows.getD (base+56) []).take 6=[14,12,6,10,15,3] := by
    have out := p.q56
    rw [v11,hf] at out
    exact out.trans (show (step 55 [7,6,3,5,7,11] 1).take 6=
      [14,12,6,10,15,3] from rfl)
  have y3 : y.val=3 := p.prior.yval.trans
    (take_value _ [14,12,6,10,15,3] 6 5 (by decide) q56)
  have a1 := selected_three _ _ _ p.selected y3
  exact ⟨q56,p.prior.later.acut.symm.trans a1⟩

private theorem small_cut_impossible (u a : Nat)
    (hu : u≤8) (ha : a≤1) (h : (u+a)/10=1) : False := by omega

private theorem small57_excluded (rows : List (List Nat))
    (hc : capsB 7 rows=true) (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (small : (rows.getD (base+57) []).getD 5 0≤8)
    (one : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1) :
    False := by
  have ports := edge_ports 7 (base+57) _ _
    (actual_edge 7 rows hc _ (phase_lt base 57 hb (by decide)))
  have rec := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 5
    (by rw [ports.1]; decide)
  rw [one] at rec
  exact small_cut_impossible _ _ small (ports.2.2.2.2.1 6) rec.symm

private theorem physical_move56 (rows : List (List Nat))
    (hc : capsB 7 rows=true) (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q56 : (rows.getD (base+56) []).take 6=[14,12,6,10,15,3]) :
    (rows.getD (base+57) []).getD 5 0=
      ((step 56 ([14,12,6,10,15,3] ++ [scalar (base+56)])
        (scalarCarry (base+56))).take 6).getD 5 0 := by
  have ht := phase_lt base 56 hb (by decide)
  have seven := physical_extend rows hc (base+56) ht _ q56
  obtain ⟨a,acut,out⟩ := actual_forward 7 rows hc base hb
    56 (by decide) 7 (by decide) (by decide) 6 (by decide)
  have terminal : a.val=scalarCarry (base+56) :=
    acut.trans (physical_cut7 rows hc _ ht)
  change (rows.getD (base+57) []).take 6=
    (step 56 ((rows.getD (base+56) []).take 7) a.val).take 6 at out
  rw [seven,terminal] at out
  exact take_value _ _ 6 5 (by decide) out

private theorem profile_zero
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2)
    (p : Terminal55ThreeFiveSeven.FifteenProfile rows 0 i y z g A B C D v f) :
    False := by
  have f1 : f.val=1 := p.fcut.trans (physical_cut6 rows hc 55 (by decide))
  obtain ⟨q56,cut57⟩ := high55_image rows 0 i y z g A B C D v f p f1
  have sixth := physical_move56 rows hc 0 (Or.inl rfl) q56
  have value57 : (rows.getD 57 []).getD 5 0=8 := sixth.trans zero_last56
  exact small57_excluded rows hc 0 (Or.inl rfl) (by rw [value57]; decide) cut57

private theorem profile_eighty
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2)
    (p : Terminal55ThreeFiveSeven.FifteenProfile rows 80 i y z g A B C D v f) :
    False := by
  have f1 : f.val=1 := p.fcut.trans (physical_cut6 rows hc 135 (by decide))
  obtain ⟨q56,cut57⟩ := high55_image rows 80 i y z g A B C D v f p f1
  have sixth := physical_move56 rows hc 80 (Or.inr (Or.inl rfl)) q56
  have value57 : (rows.getD 137 []).getD 5 0=5 := sixth.trans eighty_last56
  exact small57_excluded rows hc 80 (Or.inr (Or.inl rfl))
    (by rw [value57]; decide) cut57

private theorem profile_one_sixty
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2)
    (p : Terminal55ThreeFiveSeven.FifteenProfile rows 160 i y z g A B C D v f) :
    False := by
  have f0 : f.val=0 := p.fcut.trans (physical_cut6 rows hc 215 (by decide))
  have link : (v.val+0)/10=1 := by simpa only [f0] using p.link55
  have last9 := low_exit_last55 v p.vbound link
  have seven := physical_extend rows hc 215 (by decide) _ p.q55
  obtain ⟨a,acut,out⟩ := actual_forward 7 rows hc 160 (Or.inr (Or.inr rfl))
    55 (by decide) 7 (by decide) (by decide) 7 (by decide)
  have terminal : a.val=0 := acut.trans (physical_cut7 rows hc 215 (by decide))
  change (rows.getD 216 []).take 7=
    (step 55 ((rows.getD 215 []).take 7) a.val).take 7 at out
  rw [seven,terminal] at out
  have value56 : (rows.getD 216 []).getD 6 0=9 :=
    (take_value _ _ 7 6 (by decide) out).trans last9
  have physical : (rows.getD 216 []).getD 6 0=8 :=
    physical_seventh rows hc 216 (by decide)
  exact (by decide : (9 : Nat)≠8) (value56.symm.trans physical)

theorem caps_phase56_six_fifteen_width_seven_excluded
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15) : False := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    Terminal55ThreeFiveSeven.caps_phase56_six_fifteen_refined_profile
      7 rows hc base hb h56 h15
  rcases hb with rfl | rfl | rfl
  · exact profile_zero rows hc i y z g A B C D v f p
  · exact profile_eighty rows hc i y z g A B C D v f p
  · exact profile_one_sixty rows hc i y z g A B C D v f p

theorem caps_phase56_six_fifteen_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15) : 8≤width := by
  have hw7 := Terminal56SixSixth.caps_phase56_six_sixth_width_seven
    width rows hc base hb h56 (Or.inr h15)
  by_cases h7 : width=7
  · subst width
    exact False.elim (caps_phase56_six_fifteen_width_seven_excluded rows hc base hb h56 h15)
  · omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2) : Prop where
  prior : Terminal55ThreeFiveSeven.FifteenProfile rows base i y z g A B C D v f
  width_eight : 8≤width

theorem caps_phase56_six_fifteen_width_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
      ActualProfile width rows base i y z g A B C D v f := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    Terminal55ThreeFiveSeven.caps_phase56_six_fifteen_refined_profile
      width rows hc base hb h56 h15
  exact ⟨i,y,z,g,A,B,C,D,v,f,{
    prior := p
    width_eight := caps_phase56_six_fifteen_width_eight width rows hc base hb h56 h15 }⟩

#print axioms caps_phase56_six_fifteen_width_seven_excluded
#print axioms caps_phase56_six_fifteen_width_eight
#print axioms caps_phase56_six_fifteen_width_profile
end W20ScalarT240.Terminal56SixFifteenWidthEight
