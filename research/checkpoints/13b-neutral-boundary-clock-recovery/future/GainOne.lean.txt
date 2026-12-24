import P196.NeutralNineBoundaryClock.StrictBands
import P196.NeutralNineBoundaryClock.Neighbor

/-! Exclusion of unit odd absorption in an actual returning neutral LEFT20
cap whose odd edges keep the actual carry. The preceding even edge, both
computed low carries, and the original moving crop are all retained. -/
namespace NeutralNineBoundaryClock.GainOne

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem odd_unit_output (P P' A : List Nat) (z r t : Nat)
    (hw' : P'.length=20)
    (hp : P=(A++[z])++[4+10*leftCarry P t]++List.replicate r 9)
    (hpre : exitCarry (A++[z]) (tableFrame (t%76)).lowIn=leftCarry P t)
    (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hgain : tailNines P'=r+move t+1) (hr' : tailNines P'≤19) :
    let a := exitCarry A (tableFrame (t%76)).lowIn
    a≤1 ∧ (z+a)/10=leftCarry P t ∧
      ∃ B, P'=B++[(z+a)%10+(z+leftCarry P t)%10]++
        List.replicate (tailNines P') 9 := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let a := exitCarry A f.lowIn
  let B := NeutralRunInverse.aligned A f.lowIn ((z+c)/10)
  let y := (z+a)%10+(z+c)%10
  change a≤1 ∧ (z+a)/10=c ∧
    ∃ D, P'=D++[y]++List.replicate (tailNines P') 9
  have hc : c≤1 := exit_bound (P++[9,9]) _ (low_in_bound t) h.1
  have hA : bounded A := by
    intro u hu
    apply h.1 u
    rw [hp]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hu)))
  have ha : a≤1 := exit_bound A f.lowIn (low_in_bound t) hA
  have hlow : (z+a)/10=c := by
    rw [exit_append] at hpre
    exact hpre
  have hraw := odd_defect_raw P P' (A++[z]) (4+10*c) r t hp ho h
  change targetWord t P'=
    NeutralRunInverse.aligned (A++[z]) f.lowIn ((4+10*c+(1-c))/10)++
      [(4+10*c+exitCarry (A++[z]) f.lowIn)%10+(4+10*c+(1-c))%10]++
        List.replicate (r+3) 9 at hraw
  have hh : (4+10*c+(1-c))/10=c := by omega
  have hd : (4+10*c+exitCarry (A++[z]) f.lowIn)%10+
      (4+10*c+(1-c))%10=9 := by
    change exitCarry (A++[z]) f.lowIn=c at hpre
    rw [hpre]
    omega
  rw [hh,hd] at hraw
  have hsplit : NeutralRunInverse.aligned (A++[z]) f.lowIn c=B++[y] := by
    rw [aligned_append]
    simp [NeutralRunInverse.aligned,digits,exitCarry,B,y,a]
  rw [hsplit] at hraw
  have hrep : [9]++List.replicate (r+3) 9=List.replicate (r+4) 9 := by
    rw [show r+4=(r+3)+1 by omega,List.replicate_succ]
    rfl
  have hfull : targetWord t P'=(B++[y])++List.replicate (r+4) 9 := by
    simpa only [List.append_assoc,hrep] using hraw
  have hnot : tailNines P'≠P'.length := by omega
  have htail : tailNines (targetWord t P')=3-move t+tailNines P' := by
    rw [target_tail,tailNines_append,if_neg hnot]
  have hm := move_bound t
  have hcount : tailNines P'+(3-move t)=r+4 := by omega
  have hy : y≠9 := by
    intro hy9
    have hh9 : tailNines (B++[9])=1+tailNines B := by
      simpa only [List.replicate_succ,List.replicate_zero] using tailNines_append_nines B 1
    rw [hfull,hy9,tailNines_append_nines,hh9] at htail
    omega
  refine ⟨ha,hlow,?_⟩
  rcases tailNines_decompose P' with hall | ⟨D,w,hw,hp'⟩
  · have he := congrArg List.length hall
    simp only [hw',List.length_replicate] at he
    omega
  · have htarget : targetWord t P'=
        (f.targetLeft++D++[w])++List.replicate (tailNines P'+(3-move t)) 9 := by
      calc
        _ = f.targetLeft++(D++[w]++List.replicate (tailNines P') 9)++
            List.replicate (3-move t) 9 := by
          rw [target_as_nines]
          exact congrArg (fun W : List Nat =>
            f.targetLeft++W++List.replicate (3-move t) 9) hp'
        _ = _ := by simp only [List.append_assoc,List.replicate_append_replicate]
    have heq : (B++[y])++List.replicate (r+4) 9=
        (f.targetLeft++D++[w])++List.replicate (r+4) 9 := by
      calc
        _ = targetWord t P' := hfull.symm
        _ = _ := by rw [htarget,hcount]
    have hpref := (List.append_left_inj (List.replicate (r+4) 9)).mp heq
    have hwy : w=y := by simpa using (congrArg List.getLast? hpref).symm
    exact ⟨D,by simpa only [hwy] using hp'⟩

private theorem no_gain_after_even (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (he : t%2=0) :
    tailNines (P ((t+2)%228))≠tailNines (P (t+1))+move (t+1)+1 := by
  intro hg
  have h1 : t+1<228 := by omega
  have ho : (t+1)%2=1 := by omega
  have hm1 : (t+1)%228=t+1 := Nat.mod_eq_of_lt h1
  let j := (t+2)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hpar : j%2=0 := by
    have hmod : j%2=(t+2)%2 :=
      Nat.mod_mod_of_dvd (t+2) (by decide : 2∣228)
    omega
  have hfirst : Accept (leftFrameAt t (leftCarry (P t) t))
      (P t++[9,9]) (P (t+1)++[9,9]) := by
    simpa only [hm1] using hL t ht
  have hsecond : Accept (leftFrameAt (t+1) (leftCarry (P (t+1)) (t+1)))
      (P (t+1)++[9,9]) (P j++[9,9]) := by
    simpa only [j,Nat.add_assoc] using hL (t+1) h1
  have hsame : leftCarry (P j) j=leftCarry (P (t+1)) (t+1) := by
    simpa only [j,Nat.add_assoc] using hC (t+1) h1 ho
  let c := leftCarry (P (t+1)) (t+1)
  let r := tailNines (P (t+1))
  have hc : c≤1 := exit_bound (P (t+1)++[9,9]) _ (low_in_bound (t+1)) hsecond.1
  have hrj := NonSaturation.tail_at_most_nineteen P hw hL j hj
  have hr : r≤18 := by
    change tailNines (P j)=r+move (t+1)+1 at hg
    omega
  have hgain : tailNines (P (t+1))+move (t+1)<tailNines (P j) := by
    change tailNines (P j)=r+move (t+1)+1 at hg
    change r+move (t+1)<tailNines (P j)
    omega
  obtain ⟨A,x,hxn,hp,hband⟩ := StrictBands.left20_strict_bands P hw hL hC t ht he
  obtain ⟨E,hmid,hRun,hFlip⟩ :=
    even_defect_transport (P t) (P (t+1)) A x (tailNines (P t)) t
      (hw t ht) (hw (t+1) h1) hp hxn he hfirst hsecond.1
  obtain ⟨A0,hp0,hlen0,hpre0⟩ := NeutralNineOddAbsorption.odd_positive_gain
    (P (t+1)) (P j) (t+1) (hw (t+1) h1) (hw j hj) ho hsecond hgain
  have hpeq : (E++[oppositeBand x])++List.replicate r 9=
      (A0++[4+10*c])++List.replicate r 9 := hmid.symm.trans hp0
  have hlast := (List.append_left_inj (List.replicate r 9)).mp hpeq
  have hspecial : oppositeBand x=4+10*c := by simpa using congrArg List.getLast? hlast
  have hx : x=4 ∨ x=14 := by
    unfold oppositeBand at hspecial
    split at hspecial <;> omega
  obtain ⟨D,z,hz4,hz14,hmid'⟩ := Neighbor.even_special_neighbor
    (P t) (P (t+1)) A x (tailNines (P t)) t (hw t ht) (hw (t+1) h1)
      hp hx he hfirst hsecond.1 hr
  have hpnew : P (t+1)=(D++[z])++[4+10*c]++List.replicate r 9 := by
    simpa only [hspecial,List.append_assoc,List.cons_append,List.nil_append] using hmid'
  have hprefix : D++[z]=A0 := by
    have hh := (List.append_left_inj (List.replicate r 9)).mp (hpnew.symm.trans hp0)
    exact (List.append_left_inj [4+10*c]).mp hh
  have hpre : exitCarry (D++[z]) (tableFrame ((t+1)%76)).lowIn=c := by
    rw [hprefix]
    exact hpre0
  obtain ⟨ha,hlow,B,hout⟩ :=
    odd_unit_output (P (t+1)) (P j) D z r (t+1) (hw j hj) hpnew hpre ho
      hsecond hg hrj
  obtain ⟨F,y,hyn,hpy,hbands⟩ := StrictBands.left20_strict_bands P hw hL hC j hj hpar
  have hlast' := (List.append_left_inj (List.replicate (tailNines (P j)) 9)).mp
    (hpy.symm.trans hout)
  have hy : y=(z+exitCarry D (tableFrame ((t+1)%76)).lowIn)%10+(z+c)%10 := by
    simpa using congrArg List.getLast? hlast'
  rw [hsame,hy] at hbands
  rcases hbands with h0 | h1 <;> omega

/-- Unit gain is impossible on every actual odd edge of the independent
228-cycle. In particular t=227 uses its true target0, not a76-row alias. -/
theorem left20_no_unit_odd_gain (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (ho : t%2=1) :
    tailNines (P ((t+1)%228))≠tailNines (P t)+move t+1 := by
  have hp : 0<t := by omega
  have hprev : t-1<228 := by omega
  have he : (t-1)%2=0 := by omega
  have hnext : t-1+1=t := by omega
  have hnext2 : t-1+2=t+1 := by omega
  simpa only [hnext,hnext2] using no_gain_after_even P hw hL hC (t-1) hprev he

#print axioms left20_no_unit_odd_gain
end NeutralNineBoundaryClock.GainOne
