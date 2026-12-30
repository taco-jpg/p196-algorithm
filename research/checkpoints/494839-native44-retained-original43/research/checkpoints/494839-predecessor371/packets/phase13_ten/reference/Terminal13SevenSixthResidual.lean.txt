import P196.W20ScalarT240.Terminal13SevenNineIncomingActual
import P196.W20ScalarT240.Terminal13LowThreeSevenSixth

namespace W20ScalarT240.Terminal13SevenSixthResidual
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source6 (k j i : Fin 2) (p : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p]
def image5 (k j i : Fin 2) (p b : Nat) : List Nat :=
  (step 12 (source6 k j i p) b).take 5
def source7 (k j i : Fin 2) (p q : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p,q]
def image6 (k j i : Fin 2) (p q c : Nat) : List Nat :=
  (step 12 (source7 k j i p q) c).take 6

private theorem bit_cases : ∀ i : Fin 2, i=0 ∨ i=1 := by
  decide +kernel

/-- The six-cell source retains its actual inward carry at cut6. -/
theorem image5_value (k j i : Fin 2) (p b : Nat) :
    (image5 k j i p b).getD 4 0=
      (p+i.val)%10+(3+9*i.val+(p+b)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

/-- The next source cell and its actual cut7 stay separate. -/
theorem image6_value (k j i : Fin 2) (p q c : Nat) :
    (image6 k j i p q c).getD 5 0=
      (q+(p+i.val)/10)%10+(p+(q+c)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

private theorem small_high_digit (p b : Nat) (hb : b≤1)
    (hp : p=4 ∨ p=13) : (p+b)%10≤5 := by
  rcases hp with rfl | rfl <;> omega

theorem image6_upper (k j i : Fin 2) (p q : Fin 19) (b c : Fin 2)
    (cut6 : b.val=(q.val+c.val)/10) (hp : p.val=4 ∨ p.val=13) :
    (image6 k j i p.val q.val c.val).getD 5 0≤14 := by
  rw [image6_value,←cut6]
  exact Nat.add_le_add
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10)))
    (small_high_digit p.val b.val (Nat.le_of_lt_succ b.isLt) hp)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤13) : base+s<240 := by
  omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

private theorem source_shape (k j y a : Nat) (q : List Nat)
    (h : Terminal11ZeroFiveFifthClosed.SourceCase k j y a q) :
    ∃ J I : Fin 2, q=[3,14,1+9*k,5+9*J.val,3+9*I.val] := by
  rcases h with h | h | h | h
  · exact ⟨0,0,h.2.2.2⟩
  · exact ⟨0,1,h.2.2.2⟩
  · exact ⟨1,0,h.2.2.2⟩
  · exact ⟨1,1,h.2.2.2⟩

/-- No sixth13 premise is used. The incoming sixth12 is4 or13. -/
theorem caps_low11_phase13_seven_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7) :
    ∃ J I : Fin 2, ∃ P : Fin 19, ∃ B : Fin 2,
      (rows.getD (base+12) []).take 6=source6 k11 J I P.val ∧
      P.val=(rows.getD (base+12) []).getD 5 0 ∧
      B.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
      (P.val=4 ∨ P.val=13) := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨j,y,a,b,c,d,_yy,_aa,_ba,_ca,_da,_q11,_h11,_h13,
    source,_q13,_q14,_q15,_h14⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase11_zero_five_good_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  obtain ⟨J,I,q12five⟩ := source_shape k11.val j.val y.val a.val _ source
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc _ (phase_lt base 12 hb (by decide)))
  let p0 := (rows.getD (base+12) []).getD 5 0
  have q12six0 : (rows.getD (base+12) []).take 6=source6 k11 J I p0 := by
    rw [take_succ_getD _ 5
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q12five]
    rfl
  have pb : p0≤18 := ports.2.2.1 p0
    (List.mem_of_mem_take (by rw [q12six0]; simp [source6]))
  let P : Fin 19 := ⟨p0,Nat.lt_succ_of_le pb⟩
  have q12six : (rows.getD (base+12) []).take 6=source6 k11 J I P.val := q12six0
  obtain ⟨B,bb,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 6 (by decide) hw 5 (by decide)
  have bcut : B.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 := bb
  have q13five : (rows.getD (base+13) []).take 5=image5 k11 J I P.val B.val := by
    change (rows.getD (base+13) []).take 5=
      (step 12 ((rows.getD (base+12) []).take 6) B.val).take 5 at forward12
    simpa only [q12six,image5] using forward12
  have value : (image5 k11 J I P.val B.val).getD 4 0=7 :=
    (take_value (rows.getD (base+13) []) (image5 k11 J I P.val B.val)
      5 4 (by decide) q13five).symm.trans hfifth
  rw [image5_value] at value
  have pp := Terminal13SevenNineIncoming.sixth_cases I P B value
  exact ⟨J,I,P,B,q12six,rfl,bcut,pp⟩

private theorem scalar_twelve_ne_four_thirteen (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+12)≠4 ∧ scalar (base+12)≠13 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- The source12 physical tail rules out width6 for the whole fifth7 arm. -/
theorem caps_low11_phase13_seven_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7) : 7≤width := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨J,I,P,B,_q12,pv,_bb,pp⟩ :=
    caps_low11_phase13_seven_incoming width rows hc base hb k11 hentry hfifth
  by_cases hw7 : 7≤width
  · exact hw7
  · have eq6 : width=6 := by omega
    subst width
    have tail := caps_scalar_tail 6 rows hc (base+12) (phase_lt base 12 hb (by decide))
    change (rows.getD (base+12) []).getD 5 0=scalar (base+12) at tail
    have physical : scalar (base+12)=P.val := tail.symm.trans pv.symm
    rcases pp with pp | pp
    · exact False.elim ((scalar_twelve_ne_four_thirteen base hb).1 (physical.trans pp))
    · exact False.elim ((scalar_twelve_ne_four_thirteen base hb).2 (physical.trans pp))

theorem caps_low11_phase13_seven_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7) :
    (rows.getD (base+13) []).getD 5 0≤14 := by
  have hw := caps_low11_phase13_seven_width_seven width rows hc base hb k11 hentry hfifth
  obtain ⟨J,I,P,B,q12six,_pv,bcut,pp⟩ :=
    caps_low11_phase13_seven_incoming width rows hc base hb k11 hentry hfifth
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc _ (phase_lt base 12 hb (by decide)))
  let q0 := (rows.getD (base+12) []).getD 6 0
  have q12seven0 : (rows.getD (base+12) []).take 7=source7 k11 J I P.val q0 := by
    rw [take_succ_getD _ 6
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q12six]
    rfl
  have qb : q0≤18 := ports.2.2.1 q0
    (List.mem_of_mem_take (by rw [q12seven0]; simp [source7]))
  let Q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  have q12seven : (rows.getD (base+12) []).take 7=source7 k11 J I P.val Q.val := q12seven0
  obtain ⟨C,cc,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 7 (by decide) hw 6 (by decide)
  have ccut : C.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 := cc
  have q13six : (rows.getD (base+13) []).take 6=image6 k11 J I P.val Q.val C.val := by
    change (rows.getD (base+13) []).take 6=
      (step 12 ((rows.getD (base+12) []).take 7) C.val).take 6 at forward12
    simpa only [q12seven,image6] using forward12
  have value6 : (rows.getD (base+12) []).getD 6 0=Q.val := rfl
  have rec6 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6=
      ((rows.getD (base+12) []).getD 6 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
  have cut6 : B.val=(Q.val+C.val)/10 := by
    rw [value6,←ccut,←bcut] at rec6
    exact rec6
  have upper := image6_upper k11 J I P Q B C cut6 pp
  rw [take_value (rows.getD (base+13) []) (image6 k11 J I P.val Q.val C.val)
    6 5 (by decide) q13six]
  exact upper

private theorem fifth_seven_cut (k a : Nat)
    (p : Terminal13LowFifth.FifthCover k 7 a) : a=1 := by
  unfold Terminal13LowFifth.FifthCover at p
  omega

private theorem quotient_lower (x a : Nat) (ha : a≤1)
    (q : (x+a)/10=1) : 9≤x := by omega

private theorem remaining_values (x : Nat)
    (lo : 9≤x) (hi : x≤14) (not9 : x≠9) (not13 : x≠13) :
    x=10 ∨ x=11 ∨ x=12 ∨ x=14 := by omega

/-- Whole original low11 caller: the fifth7 branch retains only four
sixth coefficients. The accepted ninth and thirteenth exclusions are reused. -/
theorem caps_low11_phase13_seven_sixth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7) :
    7≤width ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=1 ∧
    ((rows.getD (base+13) []).getD 5 0=10 ∨
     (rows.getD (base+13) []).getD 5 0=11 ∨
     (rows.getD (base+13) []).getD 5 0=12 ∨
     (rows.getD (base+13) []).getD 5 0=14) := by
  have hw := caps_low11_phase13_seven_width_seven width rows hc base hb k11 hentry hfifth
  have upper := caps_low11_phase13_seven_sixth_upper width rows hc base hb k11 hentry hfifth
  have cover := Terminal13LowFifth.caps_phase13_low_fifth_cover width rows hc base hb
    (Nat.le_trans (by decide) hw) k11 hentry
  rw [hfifth] at cover
  have one := fifth_seven_cut _ _ cover
  have ports := edge_ports width (base+13) _ _
    (actual_edge width rows hc _ (phase_lt base 13 hb (by decide)))
  have rec5 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=
      ((rows.getD (base+13) []).getD 5 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)/10 :=
    highCarryAt_eq _ _ 5
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw)
  have lower := quotient_lower _ _ (ports.2.2.2.2.1 6) (rec5.symm.trans one)
  have not9 : (rows.getD (base+13) []).getD 5 0≠9 := by
    intro hn
    exact Terminal13SevenNineIncoming.caps_low11_phase13_seven_nine_excluded
      width rows hc base hb k11 hentry hfifth hn
  have not13 : (rows.getD (base+13) []).getD 5 0≠13 := by
    intro hn
    apply Terminal13LowThreeSevenSixth.caps_low11_phase13_three_seven_sixth_excluded
      width rows hc base hb k11 1 0 hentry
    · change (rows.getD (base+13) []).getD 4 0=7
      exact hfifth
    · change (rows.getD (base+13) []).getD 5 0=13
      exact hn
  exact ⟨hw,one,remaining_values _ lower upper not9 not13⟩

#print axioms image5_value
#print axioms image6_value
#print axioms image6_upper
#print axioms caps_low11_phase13_seven_incoming
#print axioms caps_low11_phase13_seven_width_seven
#print axioms caps_low11_phase13_seven_sixth_upper
#print axioms caps_low11_phase13_seven_sixth_cover
end W20ScalarT240.Terminal13SevenSixthResidual
