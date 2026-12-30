import P196.W20ScalarT240.Terminal53TenElevenSixSourceActual
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53SixthNineHigh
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

private theorem phase_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (s : Nat) (hs : s≤52) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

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

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem moving_sixth (t z d : Nat) (ht : t=6 ∨ t=15) :
    ((step 52 [13,17,t,13,16,9,z] d).take 6).getD 5 0=
      (z+1)%10+(9+(z+d)/10)%10 := by
  rcases ht with rfl | rfl <;> rfl

private theorem nine_quotient_zero (d : Nat) (hd : d≤1)
    (h : (9+d)/10=0) : d=0 := by
  omega

theorem caps_phase52_seventh_nine_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (t : Nat) (ht : t=6 ∨ t=15)
    (q52 : (rows.getD (base+52) []).take 7=[13,17,t,13,16,9,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1 := by
  have e51 := phase_edge width rows hc base hb 51 (by decide)
  have e52 := phase_edge width rows hc base hb 52 (by decide)
  have p52 := edge_ports width (base+52) _ _ e52
  have source_length : (rows.getD (base+52) []).length=width := p52.1
  have hw7 : 7≤width := by
    have hl := congrArg List.length q52
    simp only [List.length_take,source_length,List.length_cons,List.length_nil] at hl
    omega
  have hval : (rows.getD (base+52) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q52
  have hi : 6<(rows.getD (base+52) []).length := by rw [source_length]; omega
  have hrec := highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 hi
  rw [cut52,hval] at hrec
  have hdBound := highCarryAt_le_one (rows.getD (base+52) [])
    (scalarCarry (base+52)) 7 p52.2.2.1 (scalarCarry_le_one _)
  have hd : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=0 :=
    nine_quotient_zero _ hdBound hrec.symm
  have lo : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7=1 := by
    unfold lowCarryAt
    rw [q52]
    rcases ht with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rfl
  have prev : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=9 := by
    have heq := highDigitAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 hi
    rw [hval,hd] at heq
    exact heq
  have eA : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    simpa only [show base+52-1=base+51 by omega] using e51
  have clockA : clock (base+52-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+52-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have p53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (by omega))
  have htBound := highCarryAt_le_one (rows.getD (base+53) [])
    (scalarCarry (base+53)) 6 p53.2.2.1 (scalarCarry_le_one _)
  by_cases hz : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0
  · have targetZero : highCarryAt (rows.getD (base+53) [])
        (scalarCarry ((base+52+1)%240)) (7-1)=0 := by
      rw [Nat.mod_eq_of_lt (show base+52+1<240 by omega)]
      simpa only [Nat.add_assoc] using hz
    exact False.elim (MovingColumnDualTrap.moving_no_dual_trap
      width (base+52) (rows.getD (base+51) []) (rows.getD (base+52) [])
      (rows.getD (base+53) []) eA e52 clockA advanceA clockB advanceB
      7 (by decide) hw7 lo hd targetZero prev)
  · omega

/-- The existing actual52 cut6 is linked to a distinct actual52 cut7.
The source seventh cell is determined from the same moving52 output cell. -/
theorem caps_phase52_sixth_nine_to_seventh_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width) (t : Nat) (ht : t=6 ∨ t=15)
    (q52 : (rows.getD (base+52) []).take 6=[13,17,t,13,16,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0)
    (nine53 : (rows.getD (base+53) []).getD 5 0=9) :
    ∃ d : Fin 2,
      d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7 ∧
      d.val=0 ∧
      (rows.getD (base+52) []).take 7=[13,17,t,13,16,9,9] ∧
      (rows.getD (base+53) []).take 6=
        (step 52 [13,17,t,13,16,9,9] d.val).take 6 := by
  have e52 := phase_edge width rows hc base hb 52 (by decide)
  have p52 := edge_ports width (base+52) _ _ e52
  have hi : 6<(rows.getD (base+52) []).length := by
    rw [p52.1]
    omega
  let z := (rows.getD (base+52) []).getD 6 0
  have zb : z≤18 := getD_bound _ 6 p52.2.2.1
  have q52seven : (rows.getD (base+52) []).take 7=[13,17,t,13,16,9,z] := by
    rw [take_succ_getD _ 6 hi,q52] <;> rfl
  obtain ⟨d,dcut,out52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcutH : d.val=highCarryAt (rows.getD (base+52) [])
      (scalarCarry (base+52)) 7 := dcut
  change (rows.getD (base+53) []).take 6=
    (step 52 ((rows.getD (base+52) []).take 7) d.val).take 6 at out52
  rw [q52seven] at out52
  have cutLink : (z+d.val)/10=0 := by
    have h := highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 hi
    rw [cut52,←dcutH] at h
    exact h.symm
  have image := take_value _ ((step 52 [13,17,t,13,16,9,z] d.val).take 6)
    6 5 (by decide) out52
  rw [moving_sixth t z d.val ht,cutLink] at image
  have residue : (z+1)%10+9=9 := by
    exact image.symm.trans nine53
  have z9 : z=9 := by omega
  have d0 : d.val=0 := by
    have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
    rw [z9] at cutLink
    omega
  refine ⟨d,dcut,d0,?_,?_⟩
  · simpa only [z9] using q52seven
  · simpa only [z9] using out52

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (d : Fin 2) : Prop where
  prior : Terminal53TenElevenSixSource.ActualProfile width rows base
  third52 : t.val=6 ∨ t.val=15
  tval : t.val=(rows.getD (base+52) []).getD 2 0
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7
  dzero : d.val=0
  cut52_link : (9+d.val)/10=0
  q52six : (rows.getD (base+52) []).take 6=[13,17,t.val,13,16,9]
  q52seven : (rows.getD (base+52) []).take 7=[13,17,t.val,13,16,9,9]
  q53six : (rows.getD (base+53) []).take 6=[12,14,10,11,6,9]
  forward52 : (rows.getD (base+53) []).take 6=
    (step 52 [13,17,t.val,13,16,9,9] d.val).take 6
  cut53six : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1

/-- The original caller retains the complete generic52 profile. The equality
case forces an actual seventh source cell and a distinct cut7 witness. -/
theorem caps_phase53_ten_eleven_sixth_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (entry53 : (rows.getD (base+53) []).take 5=[12,14,10,11,6])
    (nine53 : (rows.getD (base+53) []).getD 5 0=9) :
    ∃ t : Fin 19, ∃ d : Fin 2, ActualProfile width rows base t d := by
  have prior := Terminal53TenElevenSixSource.caps_phase53_ten_eleven_six_profile
    width rows hc base hb entry56 entry53
  obtain ⟨t,ht,q52six⟩ :
      ∃ t : Fin 19, (t.val=6 ∨ t.val=15) ∧
        (rows.getD (base+52) []).take 6=[13,17,t.val,13,16,9] := by
    rcases prior.q52 with h | h
    · exact ⟨6,Or.inl rfl,h⟩
    · exact ⟨15,Or.inr rfl,h⟩
  obtain ⟨d,dcut,d0,q52seven,out52⟩ :=
    caps_phase52_sixth_nine_to_seventh_nine width rows hc base hb
      prior.width7 t.val ht q52six prior.cut52six nine53
  have h53 := caps_phase52_seventh_nine_cut width rows hc base hb
    t.val ht q52seven prior.cut52six
  have p53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (by omega))
  have hi : 5<(rows.getD (base+53) []).length := by
    rw [p53.1]
    have hw7 := prior.width7
    omega
  have q53six : (rows.getD (base+53) []).take 6=[12,14,10,11,6,9] := by
    rw [take_succ_getD _ 5 hi,entry53,nine53] <;> rfl
  refine ⟨t,d,?_⟩
  exact {
    prior := prior
    third52 := ht
    tval := (take_value _ _ 6 2 (by decide) q52six).symm
    dcut := dcut
    dzero := d0
    cut52_link := by omega
    q52six := q52six
    q52seven := q52seven
    q53six := q53six
    forward52 := out52
    cut53six := h53 }

theorem caps_phase53_ten_eleven_sixth_nine_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (entry53 : (rows.getD (base+53) []).take 5=[12,14,10,11,6])
    (nine53 : (rows.getD (base+53) []).getD 5 0=9) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1 := by
  obtain ⟨t,d,h⟩ := caps_phase53_ten_eleven_sixth_nine_profile
    width rows hc base hb entry56 entry53 nine53
  exact h.cut53six

#print axioms caps_phase52_seventh_nine_cut
#print axioms caps_phase52_sixth_nine_to_seventh_nine
#print axioms caps_phase53_ten_eleven_sixth_nine_profile
#print axioms caps_phase53_ten_eleven_sixth_nine_cut
end W20ScalarT240.Terminal53SixthNineHigh
