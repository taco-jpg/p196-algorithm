import P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkRotation
import P196.Boundaries.UniformCaps.UniformCapAccounting.Charge

/-! Modulo-nine mass obstruction for the already catalogued eight-cell band
at the original physical right boundary.  Every padding, target crop and
actual carry is retained.  The returned-cap conclusions are limited to304
and912 steps; this arithmetic alone permits a2736-step return.
-/
namespace NeutralNineCap.EightBulkMass

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Full physical mass offset, before any reduction modulo nine. -/
def physicalOffset (t : Nat) : Int :=
  let f := tableFrame (t%76)
  2*((word t).sum:Int)-((word (next t)).sum:Int)+
    (lowIn t:Int)+(f.highIn:Int)-(highIn t:Int)+
    (f.lowHead0.headD 0:Int)+(f.highLeft0.length:Int)*(highA t:Int)+
    (f.highRight0.sum:Int)-(f.targetLeft.length:Int)*(vPrev t:Int)-
    (f.targetRight.sum:Int)

private theorem right_fields : ∀ i : Fin 76,
    let f := tableFrame i.val
    f.lowHead0=[f.lowHead0.headD 0] ∧
    f.lowHead1=[f.lowHead0.headD 0+1] ∧
    f.highRight1=f.highRight0 := by
  decide +kernel

/-- The actual low exit cancels its physical low pad.  The complete reversed
collar resets the actual high exit after any bounded suffix.  No cap width,
nonempty suffix, or independently supplied outgoing carry is assumed. -/
theorem right_cap_mass_step (t : Nat) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R) (word (next t)++Z)) :
    (Z.sum:Int)%9=(2*(R.sum:Int)+physicalOffset t)%9 := by
  let f := tableFrame (t%76)
  let X := word t++R
  have hf : Shape f := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hF := right_fields ⟨t%76,Nat.mod_lt _ (by decide)⟩
  change f.lowHead0=[f.lowHead0.headD 0] ∧
    f.lowHead1=[f.lowHead0.headD 0+1] ∧ f.highRight1=f.highRight0 at hF
  have hR : bounded R := by
    intro x hx
    exact ha.1 x (List.mem_append_right (word t) hx)
  have hx : exitCarry X.reverse f.highIn=highIn t :=
    right_collar_high_exit t R f.highIn hR hf.highIn
  have he : exitCarry X (lowIn t)≤1 := exit_bound X (lowIn t) (low_in_le t) ha.1
  have hpad : (if exitCarry X (lowIn t)=0 then f.lowHead0 else f.lowHead1)=
      [f.lowHead0.headD 0+exitCarry X (lowIn t)] := by
    have hb : exitCarry X (lowIn t)=0 ∨ exitCarry X (lowIn t)=1 := by omega
    rcases hb with hb|hb
    · simpa only [hb,ite_true,Nat.add_zero] using hF.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hF.2.1
  have hwin := ha.2.2.1
  change window X (lowIn t) f.highIn
    (if exitCarry X (lowIn t)=0 then f.lowHead0 else f.lowHead1)
    (if exitCarry X.reverse f.highIn=0 then List.replicate f.highLeft0.length (highA t)
      else List.replicate f.highLeft0.length (highA t))
    (if exitCarry X (lowIn t)=0 then f.highRight0 else f.highRight1) =
    List.replicate f.targetLeft.length (vPrev t)++(word (next t)++Z)++f.targetRight at hwin
  simp only [ite_self,hpad,hF.2.2] at hwin
  have hlen : (digits X (lowIn t)++[f.lowHead0.headD 0+exitCarry X (lowIn t)]).length =
      (List.replicate f.highLeft0.length (highA t)++
        ((digits X.reverse f.highIn).reverse++f.highRight0)).length := by
    simp only [List.length_append,List.length_reverse,digits_length,
      List.length_cons,List.length_nil,List.length_replicate]
    have hs := hf.highSum
    omega
  have hs := congrArg List.sum hwin
  change (List.zipWith (·+·)
    (digits X (lowIn t)++[f.lowHead0.headD 0+exitCarry X (lowIn t)])
    (List.replicate f.highLeft0.length (highA t)++
      ((digits X.reverse f.highIn).reverse++f.highRight0))).sum =
    (List.replicate f.targetLeft.length (vPrev t)++(word (next t)++Z)++f.targetRight).sum at hs
  rw [Agent2Exterior.sum_zipWith_add _ _ hlen] at hs
  have hl := Agent2Exterior.normalize_sum_mod9 X (lowIn t)
  have hh := Agent2Exterior.normalize_sum_mod9 X.reverse f.highIn
  simp only [exterior_normalize_eq] at hl hh
  rw [hx] at hh
  simp only [Agent2Exterior.sum_append,Agent2Exterior.sum_reverse,
    List.sum_cons,List.sum_nil,List.sum_replicate_nat,X,Nat.add_zero] at hs hl hh
  have hH : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by
    have hp := hf.highSum
    omega
  have hM : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by
    have hp := hf.targetSum
    omega
  change (Z.sum:Int)%9=(2*(R.sum:Int)+
    (2*((word t).sum:Int)-((word (next t)).sum:Int)+
      (lowIn t:Int)+(f.highIn:Int)-(highIn t:Int)+
      (f.lowHead0.headD 0:Int)+(f.highLeft0.length:Int)*(highA t:Int)+
      (f.highRight0.sum:Int)-(f.targetLeft.length:Int)*(vPrev t:Int)-
      (f.targetRight.sum:Int)))%9
  rcases hH with hH|hH <;> rcases hM with hM|hM <;>
    simp only [hH,hM,Nat.zero_mul,Nat.one_mul,Int.ofNat_zero,Int.ofNat_one,
      Int.zero_mul,Int.one_mul] at hs ⊢ <;> omega

/- The following literal residues are bound to the complete physical offset
by a kernel check below.  They are not an assumed arithmetic certificate. -/
private def offsetData : List Nat := [
  6,8,0,8,0,8,6,0,8,1,5,1,8,1,8,4,
  6,8,6,8,3,8,5,0,1,0,4,0,4,0,2,0,
  7,0,4,0,7,1,8,1,2,1,2,1,8,0,1,0,
  7,0,1,0,1,5,4,0,4,0,1,0,2,8,6,8,
  0,8,0,8,1,1,8,1,5,1,8,7,3,8,6,8,
  6,8,3,4,4,0,1,0,4,0,4,2,7,0,7,0,
  4,0,7,1,8,1,2,1,2,1,8,0,1,0,7,0,
  1,8,1,0,4,0,4,0,1,1,0,8,6,8,0,8,
  0,0,8,1,8,1,5,1,3,8,3,8,6,8,6,8,
  5,0,4,0,1,0,4,5,4,0,7,0,7,0,4,7,
  2,1,8,1,2,1,2,0,1,0,1,0,7,0,5,0,
  1,0,4,0,4,0,2,8,0,8,6,8,0,3,5,1,
  8,1,8,1,5,4,6,8,3,8,6,8,6,4,4,0,
  4,0,1,0,2,0,4,0,7,0,7,0,7,1,2,1,
  8,1,2,3,7,0,1,0,1,0,7,5,4,0,1,0,
  4,0,4,1,0,8,0,8,6,8,1,1,5,1,8,1,
  8,1,3,8,6,8,3,8,6,7,1,0,4,0,4,0,
  1,2,7,0,4,0,7,0,7,7,2,1,2,1,8,1,
  8,0,7,0,1,0,1,0,5,0,4,0,1,0,4,4]

def massOffset (t : Nat) : Nat := offsetData.getD (t%304) 0

private theorem offset_table : ∀ t : Fin 304,
    physicalOffset t.val%9=(massOffset t.val:Int) := by
  decide +kernel

private theorem physicalOffset_reduce (t : Nat) :
    physicalOffset (t%304)=physicalOffset t := by
  have h76 : (t%304)%76=t%76 := by omega
  have hn : EightBulkRotation.next (t%304)=EightBulkRotation.next t := by
    unfold EightBulkRotation.next
    omega
  simp only [physicalOffset,word,lowIn,highIn,highA,highWord,vPrev,
    EightBulkRotation.phase,shift,Nat.mod_mod,h76,hn]

/-- Every offset residue comes from the original literal frame and the
actual eight-cell ports at that absolute phase. -/
theorem physical_offset_residue (t : Nat) :
    physicalOffset t%9=(massOffset t:Int) := by
  have h := offset_table ⟨t%304,Nat.mod_lt _ (by decide)⟩
  change physicalOffset (t%304)%9=(massOffset (t%304):Int) at h
  rw [physicalOffset_reduce] at h
  simpa only [massOffset,Nat.mod_mod] using h

theorem right_cap_mass_step_nat (t : Nat) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R) (word (next t)++Z)) :
    Z.sum%9=(2*R.sum+massOffset t)%9 := by
  have hm := right_cap_mass_step t R Z ha
  have ho := physical_offset_residue t
  omega

/-- The residue forecast follows every absolute original-frame edge. -/
def forecast (x : Nat) : Nat → Nat
  | 0 => x%9
  | n+1 => (2*forecast x n+massOffset n)%9

private theorem forecast_lt (x n : Nat) : forecast x n<9 := by
  cases n <;> exact Nat.mod_lt _ (by decide)

private theorem forecast_reduce (x : Nat) : ∀ n,
    forecast x n=forecast (x%9) n := by
  intro n
  induction n with
  | zero => simp only [forecast,Nat.mod_mod]
  | succ n ih => simp only [forecast,ih]

private theorem monodromy304_data : ∀ x : Fin 9,
    forecast x.val 304=(7*x.val+2)%9 := by
  decide +kernel

/-- The full304-edge cap-mass map is7s+2 modulo nine. -/
theorem mass_monodromy304 (x : Nat) : forecast x 304=(7*x+2)%9 := by
  have h := monodromy304_data ⟨x%9,Nat.mod_lt _ (by decide)⟩
  change forecast (x%9) 304=(7*(x%9)+2)%9 at h
  rw [forecast_reduce x 304,h]
  omega

private theorem massOffset_add304 (t : Nat) : massOffset (304+t)=massOffset t := by
  have hm : (304+t)%304=t%304 := by omega
  simp only [massOffset,hm]

private theorem forecast_append304 (x : Nat) : ∀ n,
    forecast x (304+n)=forecast (forecast x 304) n := by
  intro n
  induction n with
  | zero =>
      change forecast x 304=(forecast x 304)%9
      exact (Nat.mod_eq_of_lt (forecast_lt x 304)).symm
  | succ n ih =>
      change (2*forecast x (304+n)+massOffset (304+n))%9=
        (2*forecast (forecast x 304) n+massOffset n)%9
      rw [ih,massOffset_add304]

/-- Three full304-edge blocks add six to every cap-mass residue. -/
theorem mass_monodromy912 (x : Nat) : forecast x 912=(x+6)%9 := by
  have h1 := forecast_append304 x 608
  have h2 := forecast_append304 (forecast x 304) 304
  have h3 := mass_monodromy304 x
  have h4 := mass_monodromy304 (forecast x 304)
  have h5 := mass_monodromy304 (forecast (forecast x 304) 304)
  change forecast x 912=forecast (forecast x 304) 608 at h1
  change forecast (forecast x 304) 608=
    forecast (forecast (forecast x 304) 304) 304 at h2
  omega

/-- Complete actual right-frame acceptance, with the last edge returning to
row zero.  The source and successor cap lists may have arbitrary widths. -/
def ReturningRightCaps (period : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t, t<period → Accept (rightFrameAt t)
    (word t++R t) (word (next t)++R ((t+1)%period))

private def massState (period : Nat) (R : Nat → List Nat) (t : Nat) : Nat :=
  (R (t%period)).sum%9

private theorem returning_mass_step (period : Nat) (R : Nat → List Nat)
    (h : ReturningRightCaps period R) (t : Nat) (ht : t<period) :
    massState period R (t+1)=(2*massState period R t+massOffset t)%9 := by
  have hm := right_cap_mass_step_nat t (R t) (R ((t+1)%period)) (h t ht)
  simp only [massState,Nat.mod_eq_of_lt ht]
  omega

private theorem returning_mass_forecast (period : Nat) (R : Nat → List Nat)
    (h : ReturningRightCaps period R) : ∀ n, n≤period →
    massState period R n=forecast (R 0).sum n := by
  intro n
  induction n with
  | zero =>
      intro _
      simp only [massState,forecast,Nat.zero_mod]
  | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hs := returning_mass_step period R h n (by omega)
      simpa only [forecast,hp] using hs

private theorem closed_mass_forecast (period : Nat) (R : Nat → List Nat)
    (h : ReturningRightCaps period R) : forecast (R 0).sum period=(R 0).sum%9 := by
  have hm := returning_mass_forecast period R h period (by omega)
  simpa only [massState,Nat.mod_self] using hm.symm

/-- No actual right caps of any widths close after the specified304-step
bulk clock.  This includes the physical303-to-zero edge and exterior guard. -/
theorem no_returning_right_caps304 (R : Nat → List Nat) :
    ¬ ReturningRightCaps 304 R := by
  intro h
  have hc := closed_mass_forecast 304 R h
  have hm := mass_monodromy304 (R 0).sum
  omega

/-- No actual right caps of any widths close after912 steps, the common
multiple of the304-step bulk and456-step fixture clocks.  No claim about
all temporal multiples is made; nine304-step laps pass this mass test. -/
theorem no_returning_right_caps912 (R : Nat → List Nat) :
    ¬ ReturningRightCaps 912 R := by
  intro h
  have hc := closed_mass_forecast 912 R h
  have hm := mass_monodromy912 (R 0).sum
  omega

#print axioms right_cap_mass_step
#print axioms physical_offset_residue
#print axioms right_cap_mass_step_nat
#print axioms mass_monodromy304
#print axioms mass_monodromy912
#print axioms no_returning_right_caps304
#print axioms no_returning_right_caps912

end NeutralNineCap.EightBulkMass
