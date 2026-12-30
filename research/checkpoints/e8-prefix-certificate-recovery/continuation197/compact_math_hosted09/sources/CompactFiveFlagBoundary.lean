import CompactCheck

/-! Source-only boundary consequence of the first five ORIGINAL zero-cut
compatibility flags. The five displayed values are temporal heads, not a
five-cell spatial prefix. No return certificate or positive seed is claimed. -/
namespace Rec0Rotation.CompactFiveFlagBoundary
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private abbrev inlet (P : List Nat) (c i : Nat) : Nat :=
  entering c P i

private theorem inlet_zero (P : List Nat) (c : Nat) :
    inlet P c 0 = c := rfl

private theorem inlet_end (P : List Nat) (c : Nat) :
    inlet P c P.length = (norm 10 P c).2 := by
  simp only [inlet, entering, List.take_length]

private theorem inlet_succ (P : List Nat) (c i : Nat)
    (hi : i < P.length) :
    inlet P c (i+1) = (gv P i + inlet P c i) / 10 := by
  simpa only [inlet, digitAt, gv] using
    (cell_carry (X := P) c (p := i) hi).1.symm

private theorem norm_value (P : List Nat) (c i : Nat)
    (hi : i < P.length) :
    gv (norm 10 P c).1 i = (gv P i + inlet P c i) % 10 := by
  simpa only [inlet, digitAt, gv] using
    (cell_carry (X := P) c (p := i) hi).2.symm

private theorem inlet_bound (P : List Nat) (c i : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hc : c ≤ 1) :
    inlet P c i ≤ 1 := by
  exact norm_carry_le_one 10 (by decide) (P.take i) c
    (fun v hv => hP v (List.mem_of_mem_take hv)) hc

private theorem value_bound (P : List Nat) (i : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) : gv P i ≤ 18 := by
  simpa only [digitAt, gv] using digitAt_bound (X := P) hP i

private theorem mirror_value (P : List Nat) (hs : P.reverse = P)
    (i : Nat) (hi : i < P.length) :
    gv P (P.length-1-i) = gv P i := by
  calc
    gv P (P.length-1-i) = gv P.reverse i := (gv_reverse P i hi).symm
    _ = gv P i := congrArg (fun Q => gv Q i) hs

private theorem head_value (D : List Nat) (a : Nat)
    (h : D.head? = some a) : gv D 0 = a := by
  have hh : D[0]? = some a := by
    cases D <;> simpa using h
  simpa only [gv] using congrArg (fun o : Option Nat => o.getD 0) hh

private theorem tail_length (D : List Nat) :
    D.tail.length = D.length-1 := by
  cases D <;> rfl

private theorem tail_value (D : List Nat) (i : Nat) :
    gv D.tail i = gv D (1+i) := by
  rw [show D.tail = D.drop 1 by cases D <;> rfl]
  simp only [gv, List.getElem?_drop]

private theorem paired_head (D : List Nat) (hD : 0 < D.length) :
    gv (pairs D) 0 = gv D 0 + gv D (D.length-1) := by
  simpa only [digitAt, gv, Nat.sub_zero] using
    (digitAt_pairs (Z := D) (p := 0) hD)

private theorem paired_tail_head (D : List Nat) (hD : 2 ≤ D.length) :
    gv (pairs D.tail) 0 = gv D 1 + gv D (D.length-1) := by
  have ht : 0 < D.tail.length := by rw [tail_length]; omega
  have hi : 1 + (D.length-1-1) = D.length-1 := by omega
  rw [paired_head D.tail ht]
  simp only [tail_value, tail_length, Nat.add_zero, hi]

private theorem paired_append_head (D : List Nat) (d : Nat)
    (hD : 0 < D.length) :
    gv (pairs (D ++ [d])) 0 = gv D 0 + d := by
  have hp := paired_head (D ++ [d]) (by simp)
  have he : (D ++ [d]).length-1 = D.length := by simp
  rw [gv_append_left D [d] 0 hD, he,
    gv_append_right D [d] D.length (Nat.le_refl _)] at hp
  simpa only [Nat.sub_self, gv] using hp

private theorem digits_tail (D : List Nat)
    (hD : ∀ d ∈ D, d < 10) : ∀ d ∈ D.tail, d < 10 := by
  cases D with
  | nil => simp
  | cons a T =>
    intro d hd
    exact hD d (List.mem_cons_of_mem a hd)

private theorem outgoing_at_head (P : List Nat) (c : Nat)
    (hs : P.reverse = P) (hl : 0 < P.length) :
    (norm 10 P c).2 =
      (gv P 0 + inlet P c (P.length-1)) / 10 := by
  have h := inlet_succ P c (P.length-1) (by omega)
  have he : P.length-1+1 = P.length := by omega
  have hm : gv P (P.length-1) = gv P 0 := by
    simpa only [Nat.sub_zero] using mirror_value P hs 0 hl
  simpa only [he, inlet_end, hm] using h

private theorem normalized_pair_head (P : List Nat) (c : Nat)
    (hs : P.reverse = P) (hl : 0 < P.length) :
    gv (pairs (norm 10 P c).1) 0 =
      (gv P 0+c)%10 + (gv P 0+inlet P c (P.length-1))%10 := by
  have hd : 0 < (norm 10 P c).1.length := by rw [norm_length]; exact hl
  have hm : gv P (P.length-1) = gv P 0 := by
    simpa only [Nat.sub_zero] using mirror_value P hs 0 hl
  rw [paired_head _ hd, norm_length, norm_value P c 0 hl,
    norm_value P c (P.length-1) (by omega), inlet_zero, hm]

private theorem normalized_tail_head (P : List Nat) (c : Nat)
    (hl : 2 ≤ P.length) :
    gv (pairs (norm 10 P c).1.tail) 0 =
      (gv P 1+inlet P c 1)%10 +
        (gv P (P.length-1)+inlet P c (P.length-1))%10 := by
  have hd : 2 ≤ (norm 10 P c).1.length := by rw [norm_length]; exact hl
  rw [paired_tail_head _ hd, norm_length, norm_value P c 1 (by omega),
    norm_value P c (P.length-1) (by omega)]

private theorem normalized_append_head (P : List Nat) (c d : Nat)
    (hl : 0 < P.length) :
    gv (pairs ((norm 10 P c).1 ++ [d])) 0 = (gv P 0+c)%10+d := by
  have hd : 0 < (norm 10 P c).1.length := by rw [norm_length]; exact hl
  rw [paired_append_head _ d hd, norm_value P c 0 hl, inlet_zero]

private theorem boundary_scalar (a beta X z1 Z Y z3 W : Nat)
    (ha : a ≤ 18) (hb : beta ≤ 1) (h1 : z1 ≤ 1) (h3 : z3 ≤ 1)
    (hX : X = (a+1)%10+7+(a+beta)/10)
    (hZ : Z = (X+1)%10+(X+z1)%10)
    (ho1 : (X+z1)/10 = 1) (hZb : Z ≤ 9)
    (hY : Y = Z+6)
    (hW : W = (Y+1)%10+(Y+z3)%10)
    (ho3 : (Y+z3)/10 = 1) (hWb : W ≤ 9) (hWm : W%10 = 0) :
    (a = 3 ∨ a = 12) ∧ X = 11 ∧ Z = 3 ∧ Y = 9 ∧ W = 0 ∧
      z1 = 0 ∧ z3 = 1 := by
  have hq : (a+beta)/10 ≤ 1 := by omega
  have hXb : 7 ≤ X ∧ X ≤ 17 := by omega
  have hYb : 6 ≤ Y ∧ Y ≤ 15 := by omega
  have hW0 : W = 0 := by omega
  have hY9 : Y = 9 := by omega
  have hz3 : z3 = 1 := by omega
  have hZ3 : Z = 3 := by omega
  have hX11 : X = 11 := by omega
  have hz1 : z1 = 0 := by omega
  have ha' : a = 3 ∨ a = 12 := by
    have hqa_bound : (a+1)/10 ≤ 1 := by omega
    have hqa : (a+1)/10 = 0 ∨ (a+1)/10 = 1 := by omega
    have hqb : (a+beta)/10 = 0 ∨ (a+beta)/10 = 1 := by omega
    have hmoda := Nat.mod_add_div (a+1) 10
    have hmodb := Nat.mod_add_div (a+beta) 10
    have hremb : (a+beta)%10 < 10 := Nat.mod_lt _ (by omega)
    rcases hqa with hqa | hqa <;> rcases hqb with hqb | hqb
    all_goals
      simp only [hqa, hqb, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hmoda hmodb hX
      omega
  exact ⟨ha', hX11, hZ3, hY9, hW0, hz1, hz3⟩

private theorem boundary_from_steps (C0 C1 C2 C3 C4 : List Nat)
    (hs0 : C0.reverse = C0) (hb0 : ∀ v ∈ C0, v ≤ 18)
    (hl0 : 4 ≤ C0.length)
    (s0 : C1 = pairs (norm 10 C0 1).1.tail)
    (s1 : C2 = pairs (norm 10 C1 1).1)
    (s2 : C3 = pairs ((norm 10 C2 0).1 ++ [6]))
    (s3 : C4 = pairs (norm 10 C3 1).1)
    (o0 : (norm 10 C0 1).2 = 1)
    (d0 : (norm 10 C0 1).1.head? = some 8)
    (o1 : (norm 10 C1 1).2 = 1)
    (o2 : (norm 10 C2 0).2 = 0)
    (o3 : (norm 10 C3 1).2 = 1)
    (o4 : (norm 10 C4 0).2 = 0)
    (d4 : (norm 10 C4 0).1.head? = some 0) :
    [gv C0 0, gv C1 0, gv C2 0, gv C3 0, gv C4 0] = [17,11,3,9,0] ∧
      (gv C0 1 = 3 ∨ gv C0 1 = 12) ∧
      inlet C1 1 (C1.length-1) = 0 ∧ inlet C3 1 (C3.length-1) = 1 := by
  have l1 : C1.length = C0.length-1 := by
    rw [s0, length_pairs, tail_length, norm_length]
  have l2 : C2.length = C1.length := by rw [s1, length_pairs, norm_length]
  have l3 : C3.length = C2.length+1 := by
    simpa only [length_pairs, List.length_append, norm_length,
      List.length_singleton] using congrArg List.length s2
  have l4 : C4.length = C3.length := by rw [s3, length_pairs, norm_length]
  have hs1 : C1.reverse = C1 := by rw [s0]; exact pairs_reverse _
  have hs2 : C2.reverse = C2 := by rw [s1]; exact pairs_reverse _
  have hs3 : C3.reverse = C3 := by rw [s2]; exact pairs_reverse _
  have hs4 : C4.reverse = C4 := by rw [s3]; exact pairs_reverse _
  have hb1 : ∀ v ∈ C1, v ≤ 18 := by
    rw [s0]
    exact MovingWall.NineWire.pairs_bound _
      (digits_tail _ (norm_digit_lt 10 (by decide) C0 1))
  have hb3 : ∀ v ∈ C3, v ≤ 18 := by
    rw [s2]
    apply MovingWall.NineWire.pairs_bound
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact norm_digit_lt 10 (by decide) C2 0 v hv
    · have he : v = 6 := by simpa only [List.mem_singleton] using hv
      omega
  have hh0 : gv C0 0 ≤ 18 := value_bound C0 0 hb0
  have hz0 : inlet C0 1 (C0.length-1) ≤ 1 :=
    inlet_bound C0 1 _ hb0 (by decide)
  have hout0 := outgoing_at_head C0 1 hs0 (by omega)
  have hhead0 := head_value (norm 10 C0 1).1 8 d0
  rw [norm_value C0 1 0 (by omega), inlet_zero] at hhead0
  have h17 : gv C0 0 = 17 := by omega
  have hi1 : inlet C0 1 1 = 1 := by
    have h := inlet_succ C0 1 0 (by omega)
    simpa only [inlet_zero, h17, show (17+1)/10 = 1 by decide] using h
  have hm0 : gv C0 (C0.length-1) = gv C0 0 := by
    simpa only [Nat.sub_zero] using mirror_value C0 hs0 0 (by omega)
  have hm1 : gv C0 (C0.length-2) = gv C0 1 := by
    have h := mirror_value C0 hs0 1 (by omega)
    have he : C0.length-1-1 = C0.length-2 := by omega
    simpa only [he] using h
  have hlast : inlet C0 1 (C0.length-1) =
      (gv C0 1 + inlet C0 1 (C0.length-2))/10 := by
    have h := inlet_succ C0 1 (C0.length-2) (by omega)
    have he : C0.length-2+1 = C0.length-1 := by omega
    simpa only [he, hm1] using h
  have hX : gv C1 0 =
      (gv C0 1+1)%10+7+(gv C0 1+inlet C0 1 (C0.length-2))/10 := by
    have h := normalized_tail_head C0 1 (by omega)
    rw [hi1, hm0, h17] at h
    have hr : (17+inlet C0 1 (C0.length-1))%10 =
        7+inlet C0 1 (C0.length-1) := by omega
    rw [hr, hlast] at h
    rw [s0]
    omega
  have hZ : gv C2 0 =
      (gv C1 0+1)%10+(gv C1 0+inlet C1 1 (C1.length-1))%10 := by
    rw [s1]
    exact normalized_pair_head C1 1 hs1 (by omega)
  have ho1 : (gv C1 0+inlet C1 1 (C1.length-1))/10 = 1 :=
    (outgoing_at_head C1 1 hs1 (by omega)).symm.trans o1
  have hZb : gv C2 0 ≤ 9 := by
    have h := outgoing_at_head C2 0 hs2 (by omega)
    omega
  have hY : gv C3 0 = gv C2 0+6 := by
    have h := normalized_append_head C2 0 6 (by omega)
    have hm : gv C2 0%10 = gv C2 0 := Nat.mod_eq_of_lt (by omega)
    rw [s2]
    simpa only [Nat.add_zero, hm] using h
  have hW : gv C4 0 =
      (gv C3 0+1)%10+(gv C3 0+inlet C3 1 (C3.length-1))%10 := by
    rw [s3]
    exact normalized_pair_head C3 1 hs3 (by omega)
  have ho3 : (gv C3 0+inlet C3 1 (C3.length-1))/10 = 1 :=
    (outgoing_at_head C3 1 hs3 (by omega)).symm.trans o3
  have hWb : gv C4 0 ≤ 9 := by
    have h := outgoing_at_head C4 0 hs4 (by omega)
    omega
  have hWm : gv C4 0%10 = 0 := by
    have h := head_value (norm 10 C4 0).1 0 d4
    rw [norm_value C4 0 0 (by omega), inlet_zero, Nat.add_zero] at h
    exact h
  obtain ⟨ha,hX11,hZ3,hY9,hW0,hz1,hz3⟩ :=
    boundary_scalar (gv C0 1) (inlet C0 1 (C0.length-2))
      (gv C1 0) (inlet C1 1 (C1.length-1)) (gv C2 0)
      (gv C3 0) (inlet C3 1 (C3.length-1)) (gv C4 0)
      (value_bound C0 1 hb0)
      (inlet_bound C0 1 _ hb0 (by decide))
      (inlet_bound C1 1 _ hb1 (by decide))
      (inlet_bound C3 1 _ hb3 (by decide))
      hX hZ ho1 hZb hY hW ho3 hWb hWm
  refine ⟨?_, ha, hz1, hz3⟩
  simp only [h17, hX11, hZ3, hY9, hW0]

private theorem first_port_zero :
    donorPort 0 0 = ({lo := 1, hi := 1, delay := 8} : W20Spatial.Port) := by
  decide +kernel

private theorem first_port_one :
    donorPort 0 1 = ({lo := 1, hi := 1, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem first_port_two :
    donorPort 0 2 = ({lo := 0, hi := 0, delay := 6} : W20Spatial.Port) := by
  decide +kernel

private theorem first_port_three :
    donorPort 0 3 = ({lo := 1, hi := 1, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem first_port_four :
    donorPort 0 4 = ({lo := 0, hi := 0, delay := 0} : W20Spatial.Port) := by
  decide +kernel

private theorem original_next (C : List Nat) (t : Nat) :
    (compactRun 0 C (t+1)).1 =
      compactStep t (donorPort 0 t) (compactRun 0 C t).1 := rfl

private theorem original_flag (C : List Nat)
    (hf : (compactRun 0 C 5).2 = true) (t : Nat) (ht : t < 5) :
    compactOK t (donorPort 0 t) (compactRun 0 C t).1 = true := by
  apply (compactOK_iff 0 t _).mpr
  simpa only [compactRun_fst] using (compactRun_snd 0 C 5).mp hf t ht

/-- The first five original zero-cut flags force a temporal head trace,
the initial second coefficient, and the actual pre-final carries at times1/3.
There is no fixed-return hypothesis or conclusion. -/
theorem compact_zero_five_flags_force_boundary
    (C : List Nat) (hs : C.reverse = C) (hb : ∀ a ∈ C, a ≤ 18)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 5).2 = true) :
    [gv C 0, gv (compactRun 0 C 1).1 0, gv (compactRun 0 C 2).1 0,
      gv (compactRun 0 C 3).1 0, gv (compactRun 0 C 4).1 0] = [17,11,3,9,0] ∧
      (gv C 1 = 3 ∨ gv C 1 = 12) ∧
      (norm 10 ((compactRun 0 C 1).1.take
        ((compactRun 0 C 1).1.length-1)) 1).2 = 0 ∧
      (norm 10 ((compactRun 0 C 3).1.take
        ((compactRun 0 C 3).1.length-1)) 1).2 = 1 := by
  generalize hC1 : (compactRun 0 C 1).1 = C1
  generalize hC2 : (compactRun 0 C 2).1 = C2
  generalize hC3 : (compactRun 0 C 3).1 = C3
  generalize hC4 : (compactRun 0 C 4).1 = C4
  have s0 : C1 = pairs (norm 10 C 1).1.tail := by
    have h := original_next C 0
    rw [hC1] at h
    simpa only [compactRun, compactStep, first_port_zero,
      show 0%4 = 0 by decide, if_true] using h
  have s1 : C2 = pairs (norm 10 C1 1).1 := by
    have h := original_next C 1
    rw [hC2, hC1] at h
    simpa only [compactStep, first_port_one,
      show 1%4 ≠ 0 by decide, show 1%2 ≠ 0 by decide, if_false] using h
  have s2 : C3 = pairs ((norm 10 C2 0).1 ++ [6]) := by
    have h := original_next C 2
    rw [hC3, hC2] at h
    simpa only [compactStep, first_port_two,
      show 2%4 ≠ 0 by decide, show 2%2 = 0 by decide, if_false, if_true] using h
  have s3 : C4 = pairs (norm 10 C3 1).1 := by
    have h := original_next C 3
    rw [hC4, hC3] at h
    simpa only [compactStep, first_port_three,
      show 3%4 ≠ 0 by decide, show 3%2 ≠ 0 by decide, if_false] using h
  have f0 : (norm 10 C 1).2 = 1 ∧ (norm 10 C 1).1.head? = some 8 := by
    have h := original_flag C hf 0 (by decide)
    simpa only [compactRun, first_port_zero, compactOK,
      show 0%4 = 0 by decide, if_true, Bool.and_eq_true, decide_eq_true_eq] using h
  have f1 : (norm 10 C1 1).2 = 1 := by
    have h := original_flag C hf 1 (by decide)
    rw [hC1] at h
    simpa only [first_port_one, compactOK, show 1%4 ≠ 0 by decide,
      if_false, Bool.and_true, decide_eq_true_eq] using h
  have f2 : (norm 10 C2 0).2 = 0 := by
    have h := original_flag C hf 2 (by decide)
    rw [hC2] at h
    simpa only [first_port_two, compactOK, show 2%4 ≠ 0 by decide,
      if_false, Bool.and_true, decide_eq_true_eq] using h
  have f3 : (norm 10 C3 1).2 = 1 := by
    have h := original_flag C hf 3 (by decide)
    rw [hC3] at h
    simpa only [first_port_three, compactOK, show 3%4 ≠ 0 by decide,
      if_false, Bool.and_true, decide_eq_true_eq] using h
  have f4 : (norm 10 C4 0).2 = 0 ∧ (norm 10 C4 0).1.head? = some 0 := by
    have h := original_flag C hf 4 (by decide)
    rw [hC4] at h
    simpa only [first_port_four, compactOK, show 4%4 = 0 by decide,
      if_true, Bool.and_eq_true, decide_eq_true_eq] using h
  have h := boundary_from_steps C C1 C2 C3 C4 hs hb hl
    s0 s1 s2 s3 f0.1 f0.2 f1 f2 f3 f4.1 f4.2
  simpa only [inlet, entering] using h

#print axioms compact_zero_five_flags_force_boundary
end Rec0Rotation.CompactFiveFlagBoundary
