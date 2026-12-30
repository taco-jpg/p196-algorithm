import P196.Boundaries.UniformCaps.NeutralNineCap.Dynamics
import P196.Boundaries.UniformCaps.UniformCapAccounting.Forced

/-! Modulo-eleven transport for the neutral-nine right collar.

The existing generic normalization charge and the existing two-predecessor
argument are reused.  This interface is nonresetting: the accepted collar
forces complementary, rather than equal, directional carries.  Its new
offset is independent of that transmitted carry modulo eleven.
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The full accepted collar determines the actual high exit. -/
theorem accepted_neutral_opposition (f : CapFrame) (c : Nat) (Q Z : List Nat)
    (hf : Shape f) (hc : c≤1) (hQ : Q≠[]) (hZ : Z≠[])
    (ha : Accept (rightFrame f c (9*c) 9) ([9,9]++Q) ([9,9]++Z)) :
    c+exitCarry Q.reverse f.highIn=1 := by
  have hHs : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by
    have hs := hf.highSum
    omega
  have hms : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by
    have hs := hf.targetSum
    omega
  cases Q with
  | nil => exact False.elim (hQ rfl)
  | cons x T =>
    cases Z with
    | nil => exact False.elim (hZ rfl)
    | cons y U =>
      have hop : c+(x+exitCarry T.reverse f.highIn)/10=1 := by
        rcases hHs with hH|hH <;> rcases hms with hm|hm
        · exact (accepted_head_equations f false false c x y T U
            hc hf.highIn hH hm ha).1
        · exact (accepted_head_equations f false true c x y T U
            hc hf.highIn hH hm ha).1
        · exact (accepted_head_equations f true false c x y T U
            hc hf.highIn hH hm ha).1
        · exact (accepted_head_equations f true true c x y T U
            hc hf.highIn hH hm ha).1
      simpa only [List.reverse_cons,exit_append,exitCarry] using hop

def neutralChargeOffset (f : CapFrame) (s : Int) : Int :=
  paritySign f.targetLeft.length *
    (paritySign f.highLeft0.length +
      s*((f.lowHead0.headD 0:Int)+paritySign f.highLeft0.length *
        (alternatingSum f.highRight0-(f.highIn:Int))) -
      alternatingSum (List.replicate f.targetLeft.length 9)) -
    s*alternatingSum f.targetRight

/-- Exact physical right-port charge for the nonresetting collar.  The
actual outgoing low carry cancels against the physical low pad.  The
transmitted neutral carry contributes either zero or a multiple of eleven.
No reset hypothesis, omitted boundary, or supplied high exit is used. -/
theorem neutral_right_frame_charge (f : CapFrame) (c : Nat) (Q Z : List Nat)
    (hf : Shape f) (hF : RightFields f) (hc : c≤1)
    (hopp : c+exitCarry Q.reverse f.highIn=1)
    (hlen : Q.length=Z.length)
    (ha : Accept (rightFrame f c (9*c) 9) ([9,9]++Q) ([9,9]++Z)) :
    alternatingSum Z%11 =
      (chargeCoefficient f*alternatingSum Q+
        neutralChargeOffset f (paritySign Q.length))%11 := by
  let X := [9,9]++Q
  have hQ : bounded Q := by
    intro x hx
    exact ha.1 x (List.mem_append_right [9,9] hx)
  have hQr : bounded Q.reverse := by
    intro x hx
    exact hQ x (List.mem_reverse.mp hx)
  have hb := exit_bound Q.reverse f.highIn hf.highIn hQr
  have hn := nine_carry (exitCarry Q.reverse f.highIn) hb
  have hx : exitCarry X.reverse f.highIn=exitCarry Q.reverse f.highIn := by
    simp only [X,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exit_append,exitCarry,hn]
  have he : exitCarry X c≤1 := exit_bound X c hc ha.1
  have hpad : (if exitCarry X c=0 then f.lowHead0 else f.lowHead1)=
      [f.lowHead0.headD 0+exitCarry X c] := by
    have hb' : exitCarry X c=0 ∨ exitCarry X c=1 := by omega
    rcases hb' with hb'|hb'
    · simpa only [hb',ite_true,Nat.add_zero] using hF.1
    · simpa only [hb',Nat.one_ne_zero,ite_false] using hF.2.1
  have hwin := ha.2.2.1
  change window X c f.highIn
    (if exitCarry X c=0 then f.lowHead0 else f.lowHead1)
    (if exitCarry X.reverse f.highIn=0 then List.replicate f.highLeft0.length (9*c)
      else List.replicate f.highLeft0.length (9*c))
    (if exitCarry X c=0 then f.highRight0 else f.highRight1) =
    List.replicate f.targetLeft.length 9++([9,9]++Z)++f.targetRight at hwin
  simp only [ite_self,hpad,hF.2.2] at hwin
  have hw := window_charge X [f.lowHead0.headD 0+exitCarry X c]
    (List.replicate f.highLeft0.length (9*c)) f.highRight0 c f.highIn
    (by simpa only [List.length_cons,List.length_nil,List.length_replicate]
      using hf.highSum.symm)
  rw [hwin,hx] at hw
  simp only [X,alternatingSum_append,alternatingSum,List.length_append,
    List.length_cons,List.length_nil,List.length_replicate,paritySign_add,paritySign,
    Int.ofNat_add,Int.sub_zero,Int.sub_self,Int.neg_neg,Int.one_mul,
    Int.zero_add,Int.add_zero,Int.mul_zero,Int.zero_mul,Int.neg_mul,Int.mul_one] at hw
  rw [← hlen] at hw
  have hHs : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by
    have hs := hf.highSum
    omega
  have hcs : c=0 ∨ c=1 := by omega
  unfold chargeCoefficient neutralChargeOffset
  rcases paritySign_cases Q.length with hs|hs <;>
    rcases paritySign_cases f.targetLeft.length with hm|hm <;>
    rcases hHs with hH|hH <;> rcases hcs with rfl|rfl <;>
    simp only [hs,hm,hH,Nat.mul_zero,Nat.mul_one,List.replicate_zero,List.replicate_succ,
      alternatingSum,paritySign,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,
      Int.neg_neg,Int.sub_zero,Int.zero_add,Int.add_zero,Int.zero_mul,
      Int.mul_zero] at hw ⊢ <;> omega

def neutralPhaseOffset (width t : Nat) : Int :=
  neutralChargeOffset (tableFrame (t%76)) (paritySign width)

def ReturningNeutralRightCap (C : Nat → Nat) (Q : Nat → List Nat) : Prop :=
  ∀ t, t<228 → C t≤1 ∧
    Accept (rightFrame (tableFrame (t%76)) (C t) (9*C t) 9)
      ([9,9]++Q t) ([9,9]++Q ((t+1)%228))

private theorem neutral_table_right_fields :
    ∀ i : Fin 76, RightFields (tableFrame i) := by decide +kernel

/-- The charge law is attached to the exact original table and the genuine
227-to-zero return. Positive constant width supplies both collar heads. -/
theorem returning_neutral_charge_step (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) :
    alternatingSum (Q ((t+1)%228))%11 =
      (phaseCoefficient t*alternatingSum (Q t)+
        neutralPhaseOffset (Q 0).length t)%11 := by
  have hs := h t ht
  have hn : (t+1)%228<228 := Nat.mod_lt _ (by decide)
  have hQ : Q t≠[] := by
    intro hz
    have he := hW t ht
    rw [hz] at he
    simp only [List.length_nil] at he
    omega
  have hZ : Q ((t+1)%228)≠[] := by
    intro hz
    have he := hW ((t+1)%228) hn
    rw [hz] at he
    simp only [List.length_nil] at he
    omega
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hop := accepted_neutral_opposition (tableFrame (t%76)) (C t)
    (Q t) (Q ((t+1)%228)) hf hs.1 hQ hZ hs.2
  have hc := neutral_right_frame_charge (tableFrame (t%76)) (C t)
    (Q t) (Q ((t+1)%228)) hf
    (neutral_table_right_fields ⟨t%76,Nat.mod_lt _ (by decide)⟩) hs.1 hop
    ((hW t ht).trans (hW ((t+1)%228) hn).symm) hs.2
  simpa only [phaseCoefficient,neutralPhaseOffset,hW t ht] using hc

def neutralPhaseResidue (width t : Nat) : Int :=
  if t%2=1 then neutralPhaseOffset width ((t+227)%228)%11
  else (phaseCoefficient ((t+227)%228)*neutralPhaseOffset width ((t+226)%228)+
    neutralPhaseOffset width ((t+227)%228))%11

/-- Every row has a forced residue: an even predecessor resets the charge,
or the preceding even frame resets it and one odd frame propagates it. -/
theorem returning_neutral_all_phase_charge (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (t : Fin 228) :
    alternatingSum (Q t)%11=neutralPhaseResidue (Q 0).length t := by
  let p := (t.val+227)%228
  let q := (t.val+226)%228
  have hp : p<228 := Nat.mod_lt _ (by decide)
  have hq : q<228 := Nat.mod_lt _ (by decide)
  have ht := t.isLt
  have hpn : (p+1)%228=t.val := by dsimp [p]; omega
  have hqn : (q+1)%228=p := by dsimp [p,q]; omega
  have hP := returning_neutral_charge_step C Q hW hpos h p hp
  rw [hpn] at hP
  unfold neutralPhaseResidue
  by_cases ho : t.val%2=1
  · have he : p%2=0 := by dsimp [p]; omega
    have hz := phaseCoefficient_even p he
    simpa only [ho,ite_true,hz,Int.zero_mul,Int.zero_add,p] using hP
  · have he : q%2=0 := by dsimp [q]; omega
    have hz := phaseCoefficient_even q he
    have hQ := returning_neutral_charge_step C Q hW hpos h q hq
    rw [hqn,hz] at hQ
    simp only [Int.zero_mul,Int.zero_add] at hQ
    simp only [ho,ite_false]
    change alternatingSum (Q t.val)%11=
      (phaseCoefficient p*neutralPhaseOffset (Q 0).length q+
        neutralPhaseOffset (Q 0).length p)%11
    rcases phaseCoefficient_cases p with hC|hC|hC <;>
      rw [hC] at hP ⊢ <;> omega

def neutralEvenResidues : List Int :=
  [8,6,2,9,8,9,8,6,8,9,8,6,2,9,8,9,2,9,8,9,8,6,2,9,8,6,2,9,8,9,8,9,8,9,8,6,
   2,9,8,6,2,9,8,9,8,6,8,9,8,6,2,9,8,9,2,9,8,9,8,6,2,9,8,6,2,9,8,9,8,9,8,9,
   8,6,2,9]

def neutralOddResidues : List Int :=
  [1,3,7,0,1,0,1,3,1,0,1,3,7,0,1,0,7,0,1,0,1,3,7,0,1,3,7,0,1,0,1,0,1,0,1,3,
   7,0,1,3,7,0,1,0,1,3,1,0,1,3,7,0,1,0,7,0,1,0,1,3,7,0,1,3,7,0,1,0,1,0,1,0,
   1,3,7,0]

/-- The physical offset has period76; the228 return only selects which
predecessor is wrapped. Prove that reduction symbolically before checking
the finite table, so the same76 cases are not recomputed for three laps. -/
private theorem neutral_phase_residue_mod76 (width t : Nat) :
    neutralPhaseResidue width t=neutralPhaseResidue width (t%76) := by
  have hm : ∀ a : Nat, (a%228)%76=a%76 :=
    fun a => Nat.mod_mod_of_dvd a (by decide : 76∣228)
  have hparity : (t%76)%2=t%2 := Nat.mod_mod_of_dvd t (by decide : 2∣76)
  have hp : ((t+227)%228)%76=(((t%76)+227)%228)%76 := by
    simp only [hm,Nat.mod_add_mod]
  have hq : ((t+226)%228)%76=(((t%76)+226)%228)%76 := by
    simp only [hm,Nat.mod_add_mod]
  simp only [neutralPhaseResidue,neutralPhaseOffset,phaseCoefficient,hparity,hp,hq]

private theorem neutral_original_residue_table : ∀ p : Fin 2, ∀ t : Fin 76,
    neutralPhaseResidue p t =
      (if p.val=0 then neutralEvenResidues else neutralOddResidues).getD t.val 0 := by
  decide +kernel

private theorem neutral_residue_rows_avoid_nines : ∀ t : Fin 76,
    neutralEvenResidues.getD t 0≠0 ∧ neutralOddResidues.getD t 0≠9 := by decide +kernel

theorem neutral_phase_residue_table (width : Nat) (t : Fin 228) :
    neutralPhaseResidue width t =
      (if width%2=0 then neutralEvenResidues else neutralOddResidues).getD (t.val%76) 0 := by
  have hs : paritySign width=paritySign (width%2) := by
    simp only [paritySign_mod,Nat.mod_mod]
  have he : neutralPhaseResidue width t=neutralPhaseResidue (width%2) t := by
    simp only [neutralPhaseResidue,neutralPhaseOffset,hs]
  rw [he,neutral_phase_residue_mod76 (width%2) t.val]
  exact neutral_original_residue_table ⟨width%2,Nat.mod_lt _ (by decide)⟩
    ⟨t.val%76,Nat.mod_lt _ (by decide)⟩

theorem returning_neutral_charge_table (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (t : Fin 228) :
    alternatingSum (Q t)%11=
      (if (Q 0).length%2=0 then neutralEvenResidues else neutralOddResidues).getD
        (t.val%76) 0 := by
  rw [returning_neutral_all_phase_charge C Q hW hpos h t]
  exact neutral_phase_residue_table (Q 0).length t

/-- The exact root constraint is 8 for even cap width and 1 for odd cap
width. The source and target are isolated caps, so this is not a charge
condition borrowed from the full central seam. -/
theorem returning_neutral_root_charge (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) :
    alternatingSum (Q 0)%11=if (Q 0).length%2=0 then 8 else 1 := by
  have hr := returning_neutral_charge_table C Q hW hpos h ⟨0,by decide⟩
  by_cases he : (Q 0).length%2=0 <;>
    simpa [he,neutralEvenResidues,neutralOddResidues] using hr

private theorem alternating_nines (n : Nat) :
    alternatingSum (List.replicate n 9)=if n%2=0 then 0 else 9 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,alternatingSum,ih]
    by_cases he : n%2=0
    · have hn : (n+1)%2≠0 := by omega
      simp only [he,hn,ite_true,ite_false,Int.sub_zero] <;> omega
    · have hn : (n+1)%2=0 := by omega
      simp only [he,hn,ite_true,ite_false,Int.sub_self] <;> omega

/-- The original border charge forbids a wholly-nine cap at EVERY phase,
for either positive width parity. This strengthens the local exceptional
class exclusion without assuming any particular transmitted carry. -/
theorem returning_neutral_never_pure_nine (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (t : Fin 228) :
    Q t≠List.replicate (Q t).length 9 := by
  intro hn
  have hr := returning_neutral_charge_table C Q hW hpos h t
  have hv := neutral_residue_rows_avoid_nines ⟨t.val%76,Nat.mod_lt _ (by decide)⟩
  have ha := congrArg alternatingSum hn
  rw [alternating_nines,hW t t.isLt] at ha
  by_cases he : (Q 0).length%2=0
  · simp only [he,ite_true] at ha hr
    have hz : neutralEvenResidues.getD (t.val%76) 0=0 := by omega
    exact hv.1 hz
  · simp only [he,ite_false] at ha hr
    have hz : neutralOddResidues.getD (t.val%76) 0=9 := by omega
    exact hv.2 hz

#print axioms accepted_neutral_opposition
#print axioms neutral_right_frame_charge
#print axioms returning_neutral_charge_step
#print axioms returning_neutral_all_phase_charge
#print axioms neutral_phase_residue_table
#print axioms returning_neutral_charge_table
#print axioms returning_neutral_root_charge
#print axioms returning_neutral_never_pure_nine
end NeutralNineCap
