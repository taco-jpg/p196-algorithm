import P196.NeutralNineBoundaryClock.Core
import P196.NeutralNineBoundaryClock.NonSaturation

/-! Actual even boundary transport and its next-odd-edge restriction.
The complete even window is the existing TailBudget normalization.
No scalar reset at9 or dense inverse-route replacement is assumed. -/
namespace NeutralNineBoundaryClock

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem carry_at_defect (P A : List Nat) (x r t : Nat)
    (hp : P=A++[x]++List.replicate r 9) (h : bounded (P++[9,9])) :
    let a := exitCarry A (tableFrame (t%76)).lowIn
    x≤18 ∧ a≤1 ∧ leftCarry P t=(x+a)/10 := by
  let f := tableFrame (t%76)
  let a := exitCarry A f.lowIn
  change x≤18 ∧ a≤1 ∧ leftCarry P t=(x+a)/10
  have hQ : P++[9,9]=(A++[x])++List.replicate (r+2) 9 := by
    rw [hp]
    have hn : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=_
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn]
  have hA : bounded A := by
    intro y hy
    exact h y (by rw [hQ]; exact List.mem_append_left _ (List.mem_append_left _ hy))
  have hx : x≤18 := h x (by rw [hQ]; simp)
  have ha : a≤1 := exit_bound A f.lowIn (low_in_bound t) hA
  have hc : (x+a)/10≤1 := by omega
  refine ⟨hx,ha,?_⟩
  change exitCarry (P++[9,9]) f.lowIn=(x+a)/10
  rw [hQ,exit_append,exit_append]
  change exitCarry (List.replicate (r+2) 9) ((x+a)/10)=(x+a)/10
  exact nine_exit _ _ hc

/-- Across an actual even edge, the last non-nine survives the physical
crop with coefficient x+10 or x-10. Its actual carry flips. The target
bound is supplied by the next actual cap edge, not a relaxed output. -/
theorem even_defect_transport (P P' A : List Nat) (x r t : Nat)
    (hw : P.length=20) (hw' : P'.length=20)
    (hp : P=A++[x]++List.replicate r 9) (hn : x≠9) (he : t%2=0)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hb' : bounded (P'++[9,9])) :
    ∃ A', P'=A'++[oppositeBand x]++List.replicate (tailNines P') 9 ∧
      tailNines P'+1=r+move t ∧
      leftCarry P' (t+1)=1-leftCarry P t := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hH : (highPrefix f j).length=1 := by
    simpa only [he,if_pos rfl] using high_prefix_length t j
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hH
  have hHL : f.highLeft0.length=1 := by
    simpa only [parity76,he,if_pos rfl] using (table_facts t).2.1
  have hR : f.highRight0.length=0 := by
    have hs : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
    omega
  have hQ : P++[9,9]=A++x::List.replicate (r+2) 9 := by
    rw [hp]
    have hn' : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=_
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn',List.singleton_append,List.cons_append,List.nil_append]
  have hA : bounded A := by
    intro y hy
    exact h.1 y (by rw [hQ]; exact List.mem_append_left _ hy)
  have hx : x≤18 := h.1 x (by rw [hQ]; simp)
  have ha := exit_bound A f.lowIn hf.lowIn hA
  have hs := oppositeBand_scalar x (exitCarry A f.lowIn) hx hn ha
  have hl := congrArg List.length hp
  simp only [List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,hw] at hl
  have hr : r≤19 := by omega
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hb,hR,List.replicate_zero] at hwin
  obtain ⟨B,hB,hraw⟩ := even_nonnine_window A x (r+2) f.lowIn b hA hx hn hf.lowIn
  have hcarry : exitCarry (A++x::List.replicate (r+2) 9) f.lowIn=c := by
    change _=exitCarry (P++[9,9]) f.lowIn
    rw [hQ]
  rw [hcarry] at hraw
  rw [hQ,hraw] at hwin
  have hrt : tailNines (targetWord t P')=r+2 := by
    rw [← hwin]
    exact tailNines_last_nonnine B (oppositeBand x) (r+2) hs.2.2.1
  have hm := move_bound t
  have hcrop := target_crop_tail t P'
  have htb := target_tail t P'
  rw [hw',hrt] at hcrop
  rw [hrt] at htb
  have hrun : tailNines P'+1=r+move t := by omega
  rcases tailNines_decompose P' with hall | ⟨A',y,hy,hp'⟩
  · have hlen := congrArg List.length hall
    simp only [hw',List.length_replicate] at hlen
    omega
  · have htarget : targetWord t P'=
        (f.targetLeft++A'++[y])++
          List.replicate (tailNines P'+(3-move t)) 9 := by
      calc
        _ = f.targetLeft++(A'++[y]++List.replicate (tailNines P') 9)++
            List.replicate (3-move t) 9 := by
          rw [target_as_nines]
          exact congrArg (fun W : List Nat =>
            f.targetLeft++W++List.replicate (3-move t) 9) hp'
        _ = _ := by simp only [List.append_assoc,List.replicate_append_replicate]
    have hcount : tailNines P'+(3-move t)=r+2 := by omega
    have hfull : (B++[oppositeBand x])++List.replicate (r+2) 9=
        (f.targetLeft++A'++[y])++List.replicate (r+2) 9 := by
      calc
        _ = targetWord t P' := hwin
        _ = _ := by rw [htarget,hcount]
    have hprefix := (List.append_left_inj (List.replicate (r+2) 9)).mp hfull
    have hyx : y=oppositeBand x := by
      simpa using (congrArg List.getLast? hprefix).symm
    subst y
    refine ⟨A',hp',hrun,?_⟩
    have hsrc := carry_at_defect P A x r t hp h.1
    have htgt := carry_at_defect P' A' (oppositeBand x) (tailNines P') (t+1) hp' hb'
    dsimp only at hsrc htgt
    rcases hsrc with ⟨hxs,has,hcs⟩
    rcases htgt with ⟨hxt,hat,hct⟩
    unfold oppositeBand at hct
    split at hct <;> omega


/-- Two consecutive original edges constrain the even-source defect when
the intervening odd edge preserves its actual carry. Odd absorption is
allowed; its boundary case is x=4 or x=14 at the appropriate source. -/
theorem even_then_same_odd_defect (P P' P'' A : List Nat) (x r t : Nat)
    (hw : P.length=20) (hw' : P'.length=20)
    (hp : P=A++[x]++List.replicate r 9) (hn : x≠9) (he : t%2=0)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (h' : Accept (leftFrameAt (t+1) (leftCarry P' (t+1)))
      (P'++[9,9]) (P''++[9,9]))
    (hC : leftCarry P'' (t+2)=leftCarry P' (t+1)) :
    (leftCarry P t=0 ∧ 4≤x ∧ x≤8) ∨
      (leftCarry P t=1 ∧ 10≤x ∧ x≤14) := by
  obtain ⟨A',hp',hrun,hflip⟩ :=
    even_defect_transport P P' A x r t hw hw' hp hn he h h'.1
  have hc := carry_at_defect P A x r t hp h.1
  dsimp only at hc
  rcases hc with ⟨hx,ha,hc⟩
  have hn' := (oppositeBand_scalar x 0 hx hn (by decide)).2.2.1
  have ho : (t+1)%2=1 := by omega
  have hC' : leftCarry P'' ((t+1)+1)=leftCarry P' (t+1) := by simpa only [Nat.add_assoc] using hC
  have hband := odd_same_carry_defect P' P'' A' (oppositeBand x)
    (tailNines P') (t+1) hp' hn' ho h' hC'
  unfold oppositeBand at hband
  split at hband <;> rcases hband with hband | hband <;> omega

/-- An actual returning LEFT20 cap with same-carry odd edges has a
non-nine boundary in these two strict bands at every even source row.
The final pair226-to227-to0 is included without identifying cap words
at phases separated by76. -/
theorem left20_even_defect_bands (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (he : t%2=0) :
    ∃ A x, x≠9 ∧ P t=A++[x]++List.replicate (tailNines (P t)) 9 ∧
      ((leftCarry (P t) t=0 ∧ 4≤x ∧ x≤8) ∨
       (leftCarry (P t) t=1 ∧ 10≤x ∧ x≤14)) := by
  rcases tailNines_decompose (P t) with hall | ⟨A,x,hx,hp⟩
  · have hl := congrArg List.length hall
    simp only [hw t ht,List.length_replicate] at hl
    have hp20 : P t=List.replicate 20 9 := by simpa only [← hl] using hall
    exact False.elim (NonSaturation.no_nine_row P hw hL t ht hp20)
  · have h1 : t+1<228 := by omega
    have hm1 : (t+1)%228=t+1 := Nat.mod_eq_of_lt h1
    have hm2 : ((t+2)%228)%76=(t+2)%76 :=
      Nat.mod_mod_of_dvd (t+2) (by decide : 76∣228)
    have hfirst : Accept (leftFrameAt t (leftCarry (P t) t))
        (P t++[9,9]) (P (t+1)++[9,9]) := by
      simpa only [hm1] using hL t ht
    have hsecond : Accept (leftFrameAt (t+1) (leftCarry (P (t+1)) (t+1)))
        (P (t+1)++[9,9]) (P ((t+2)%228)++[9,9]) := by
      simpa only [Nat.add_assoc] using hL (t+1) h1
    have hc : leftCarry (P ((t+2)%228)) (t+2)=leftCarry (P (t+1)) (t+1) := by
      have hodd : (t+1)%2=1 := by omega
      simpa only [Nat.add_assoc,leftCarry,hm2] using hC (t+1) h1 hodd
    refine ⟨A,x,hx,hp,?_⟩
    exact even_then_same_odd_defect (P t) (P (t+1)) (P ((t+2)%228))
      A x (tailNines (P t)) t (hw t ht) (hw (t+1) h1) hp hx he hfirst hsecond hc

#print axioms even_defect_transport
#print axioms even_then_same_odd_defect
#print axioms left20_even_defect_bands
end NeutralNineBoundaryClock
