import P196.W20ScalarT240.Terminal17ElevenClosedAlgebra
import P196.W20ScalarT240.Terminal17ElevenEightSelectedActual

namespace W20ScalarT240.Terminal17ElevenClosed
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤17) : base+t<240 := by omega

private theorem next_phase (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤16) :
    ((base+t)+1)%240=base+(t+1) := by
  have lt : base+(t+1)<240 := by omega
  have eq : (base+t)+1=base+(t+1) := by omega
  rw [eq,Nat.mod_eq_of_lt lt]

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using h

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

private theorem small_sum (value low high : Nat)
    (hl : low<10) (hh : high≤1) (hv : value=low+high) : value≤10 := by omega

private theorem separated_bounds (value : Nat) (hl : 10≤value) (hu : value≤6) :
    False := by omega

private theorem carry_gate (q : List Nat) (c i value oldCut newCut : Nat)
    (hi : i<q.length) (hv : q.getD i 0=value)
    (ho : highCarryAt q c i=oldCut) (hn : highCarryAt q c (i+1)=newCut) :
    (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q c i hi
  rw [hv,ho,hn] at h
  exact h.symm

private theorem phase14_eighth_cell
    (width : Nat) (rows : List (List Nat))
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (edge14 : edgeB width (base+14) (rows.getD (base+14) [])
      (rows.getD (base+15) [])=true) :
    (rows.getD (base+15) []).getD 7 0=
      lowDigitAt (rows.getD (base+14) []) (leftLow (base+14) (cut (base+14))) 7+
      highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 := by
  have hg : clock (base+14)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have ha : advance (base+14)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have lt7 : 7<width := Nat.lt_of_lt_of_le (by decide : 7<8) hw
  have h := edge14
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have output : (rawWindow width (base+14) (rows.getD (base+14) [])).getD 7 0=
      (rows.getD (base+15) []).getD 7 0 :=
    take_value _ _ width 7 lt7 hout.1
  have raw : (rawWindow width (base+14) (rows.getD (base+14) [])).getD 7 0=
      lowDigitAt (rows.getD (base+14) []) (leftLow (base+14) (cut (base+14))) 7+
      highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 := by
    have r := rawWindow_getD width (base+14) 7 (rows.getD (base+14) []) lt7
    simpa only [hg,Nat.one_ne_zero,show (7 : Nat)≠0 from by decide,↓reduceIte] using r
  exact output.symm.trans raw

private theorem phase15_eighth_upper_of_early
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (i : Fin 2) (y : Fin 19) (e b c d : Fin 2)
    (early : Terminal17ElevenEarlySixth.ActualEarlyProfile rows base i y e b c d)
    (q15seven : (rows.getD (base+15) []).take 7=[8,11,6,11,13,11,6]) :
    (rows.getD (base+15) []).getD 7 0≤10 := by
  have he := actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide))
  have edge14 : edgeB width (base+14) (rows.getD (base+14) [])
      (rows.getD (base+15) [])=true := by
    simpa only [next_phase base 14 hb (by decide)] using he
  have ports14 := edge_ports width (base+14) _ _ edge14
  have lt6 : 6<width := Nat.lt_of_lt_of_le (by decide : 6<8) hw
  have lt7 : 7<width := Nat.lt_of_lt_of_le (by decide : 7<8) hw
  have value15 : (rows.getD (base+15) []).getD 6 0=6 :=
    take_value _ _ 7 6 (by decide) q15seven
  have computed15 :
      (Terminal17ElevenEarlySixth.row15 i y e b).getD 6 0=6 :=
    (take_value _ _ 7 6 (by decide) early.q15).symm.trans value15
  have port := phase14_seventh_high_small i y e b early.gate13 computed15
  have value14 : (rows.getD (base+14) []).getD 6 0=
      (Terminal17ElevenEarlySixth.row14 i y e).getD 6 0 :=
    take_value _ _ 7 6 (by decide) early.q14
  have high_formula := highDigitAt_eq (rows.getD (base+14) [])
    (scalarCarry (base+14)) 6 (by rw [ports14.1]; exact lt6)
  rw [value14,←early.bcut] at high_formula
  have high_bound : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6≤1 := by
    rw [high_formula]
    exact port
  have low_bound : lowDigitAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 7<10 := by
    rw [lowDigitAt_eq _ _ 7 (by rw [ports14.1]; exact lt7)]
    exact Nat.mod_lt _ (by decide)
  exact small_sum _ _ _ low_bound high_bound
    (phase14_eighth_cell width rows base hb hw edge14)

#print axioms phase15_eighth_upper_of_early

theorem caps_low11_high13_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    False := by
  have hw8 := Terminal17ElevenWidth.caps_low11_high13_eleven_width_eight
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨z,u,v,A,B,C,D,s,E,old⟩ :=
    Terminal17ElevenEightSelected.caps_low11_high13_eleven_eight_selected_profile
      width rows hc base hb k11 hentry h13one hv
  obtain ⟨i,y,e,b,c,d,early⟩ := old.early
  have bound15 := phase15_eighth_upper_of_early
    width rows hc base hb hw8 i y e b c d early old.q15
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have lt7 : 7<width := Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  let n := (rows.getD (base+15) []).getD 7 0
  have q15eight : (rows.getD (base+15) []).take 8=[8,11,6,11,13,11,6,n] := by
    calc
      _ = (rows.getD (base+15) []).take 7 ++ [n] :=
        take_succ_getD _ 7 (by rw [ports15.1]; exact lt7)
      _ = [8,11,6,11,13,11,6,n] := congrArg (fun p : List Nat => p ++ [n]) old.q15
  obtain ⟨f,fraw,t15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 8 (by decide) hw8 8 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8 := fraw
  have gate15 : (n+f.val)/10=1 := carry_gate
    (rows.getD (base+15) []) (scalarCarry (base+15)) 7 n 1 f.val
    (by rw [ports15.1]; exact lt7) rfl old.cut15 fcut.symm
  change (rows.getD (base+16) []).take 8=
    (step 15 ((rows.getD (base+15) []).take 8) f.val).take 8 at t15
  rw [q15eight] at t15
  have value16 : (rows.getD (base+16) []).getD 7 0=
      (step 15 [8,11,6,11,13,11,6,n] f.val).getD 7 0 := by
    have h := congrArg (fun p : List Nat => p.getD 7 0) t15
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 7<8 from by decide,↓reduceIte] using h
  have image16 := value16.trans (phase15_eighth_image n f.val)
  have cover16 := phase16_eighth_small n f.val
    ((rows.getD (base+16) []).getD 7 0) bound15 (Nat.le_of_lt_succ f.isLt) gate15 image16
  have source_cover : s.val=0 ∨ s.val=1 ∨ s.val=9 := by
    simpa only [old.from16.xval] using cover16
  have image_upper := phase17_seventh_small s.val E.val source_cover
    (Nat.le_of_lt_succ E.isLt)
  have upper : z.val≤6 := by
    rw [old.late.zval,old.from16.image]
    exact image_upper
  exact separated_bounds z.val (four_sevenths_lower z.val A.val u.val old.selected) upper

#print axioms caps_low11_high13_eleven_excluded
end W20ScalarT240.Terminal17ElevenClosed
