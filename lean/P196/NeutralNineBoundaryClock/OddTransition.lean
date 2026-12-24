import P196.NeutralNineBoundaryClock.Even

/-! Necessary odd boundary transitions for the actual neutral LEFT20
cycle. The absorbing branch records strict run growth; the full inverse
Route remains separately available from the actual Accept premise. This
necessary projection does not identify9 holds with non-neutral moves. -/
namespace NeutralNineBoundaryClock

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem aligned_one (A : List Nat) (x l h : Nat) :
    NeutralRunInverse.aligned (A++[x]) l h =
      NeutralRunInverse.aligned A l ((x+h)/10)++
        [(x+exitCarry A l)%10+(x+h)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

/-- Complete physical output at the old last defect, before the original
target crop. Both normalizations remain those of the actual word. -/
theorem odd_defect_raw (P P' A : List Nat) (x r t : Nat)
    (hp : P=A++[x]++List.replicate r 9) (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    let c := leftCarry P t
    let a := exitCarry A (tableFrame (t%76)).lowIn
    let B := NeutralRunInverse.aligned A (tableFrame (t%76)).lowIn ((x+(1-c))/10)
    targetWord t P'=B++[(x+a)%10+(x+(1-c))%10]++List.replicate (r+3) 9 := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hQ : P++[9,9]=(A++[x])++List.replicate (r+2) 9 := by
    rw [hp]
    have hn : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=_
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn]
  have hA : bounded (A++[x]) := by
    intro y hy
    exact h.1 y (by rw [hQ]; exact List.mem_append_left _ hy)
  have hcA := exit_bound (A++[x]) f.lowIn hf.lowIn hA
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hpre : exitCarry (A++[x]) f.lowIn=c := by
    change _=exitCarry (P++[9,9]) f.lowIn
    rw [hQ]
    simpa only [exit_append] using
      (nine_exit (r+2) (exitCarry (A++[x]) f.lowIn) hcA).symm
  have hHlen : (highPrefix f j).length=0 := by
    have hn : ¬t%2=0 := by omega
    simpa only [if_neg hn] using high_prefix_length t j
  have hH : highPrefix f j=[] := List.length_eq_zero_iff.mp hHlen
  have hHL : f.highLeft0.length=0 := by
    have hn : ¬(t%76)%2=0 := by rw [parity76]; omega
    simpa only [if_neg hn] using (table_facts t).2.1
  have hR : f.highRight0.length=1 := by
    have hs : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
    omega
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hH,hR] at hwin
  change window (P++[9,9]) f.lowIn (1-c) [9*(1-c)] [] [9*c]=targetWord t P' at hwin
  rw [hQ,odd_suffix_window (A++[x]) f.lowIn c (r+2) hc hpre,aligned_one] at hwin
  exact hwin.symm

/-- On a same-carry odd edge, exactly the boundary coefficient4+10*c
is absorbed. Otherwise the run changes only by the move and the next
boundary is the actual normalized coefficient y. -/
theorem odd_defect_transition (P P' A : List Nat) (x r t : Nat)
    (hw : P.length=20) (hw' : P'.length=20)
    (hp : P=A++[x]++List.replicate r 9) (hn : x≠9) (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hsame : leftCarry P' (t+1)=leftCarry P t)
    (hn' : P'≠List.replicate 20 9) :
    let c := leftCarry P t
    let a := exitCarry A (tableFrame (t%76)).lowIn
    let y := (x+a)%10+(x+(1-c))%10
    (x=4+10*c ∧ r+move t<tailNines P') ∨
    (x≠4+10*c ∧ tailNines P'=r+move t ∧ a≤1 ∧
      (x+a)/10=c ∧ y≠9 ∧
      ∃ A', P'=A'++[y]++List.replicate (tailNines P') 9) := by
  let c := leftCarry P t
  let a := exitCarry A (tableFrame (t%76)).lowIn
  let B := NeutralRunInverse.aligned A (tableFrame (t%76)).lowIn ((x+(1-c))/10)
  let y := (x+a)%10+(x+(1-c))%10
  change (x=4+10*c ∧ r+move t<tailNines P') ∨
    (x≠4+10*c ∧ tailNines P'=r+move t ∧ a≤1 ∧
      (x+a)/10=c ∧ y≠9 ∧
      ∃ A', P'=A'++[y]++List.replicate (tailNines P') 9)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : c≤1 := exit_bound (P++[9,9]) _ hf.lowIn h.1
  have hc' : leftCarry P' (t+1)≤1 := by omega
  have heq := odd_boundary_equations P P' A x r t hp ho h hc'
  change x≤18 ∧ a≤1 ∧ exitCarry B (nextLow t)≤1 ∧
    (x+a)/10=c ∧ (y+exitCarry B (nextLow t))/10=leftCarry P' (t+1) at heq
  rcases heq with ⟨hx,ha,hb,hl,ht⟩
  have ht' : (y+exitCarry B (nextLow t))/10=c := by simpa only [hsame] using ht
  have hm := move_bound t
  have hr : tailNines P=r := by rw [hp]; exact tailNines_last_nonnine A x r hn
  have hnot : tailNines P'≠P'.length := by
    intro he
    apply hn'
    simpa only [hw'] using (tailNines_eq_length P').mp he
  have htail : tailNines (targetWord t P')=3-move t+tailNines P' := by
    rw [target_tail,tailNines_append,if_neg hnot]
  have hraw := odd_defect_raw P P' A x r t hp ho h
  change targetWord t P'=B++[y]++List.replicate (r+3) 9 at hraw
  by_cases hy : y=9
  · have hlast : tailNines (B++[9])=1+tailNines B := by
      simpa only [List.replicate_succ,List.replicate_zero] using tailNines_append_nines B 1
    have hfull : tailNines (targetWord t P')=r+3+(1+tailNines B) := by
      rw [hraw,hy,tailNines_append_nines,hlast]
    have hgain : r+move t<tailNines P' := by omega
    obtain ⟨A0,hp0,_,_⟩ := NeutralNineOddAbsorption.odd_positive_gain P P' t hw hw' ho h
      (by simpa only [hr] using hgain)
    rw [hr] at hp0
    have hsameP : (A++[x])++List.replicate r 9=
        (A0++[4+10*c])++List.replicate r 9 := by
      exact hp.symm.trans hp0
    have hprefix := (List.append_left_inj (List.replicate r 9)).mp hsameP
    have hspecial : x=4+10*c := by simpa using congrArg List.getLast? hprefix
    exact Or.inl ⟨hspecial,hgain⟩
  · have hfull : tailNines (targetWord t P')=r+3 := by
      rw [hraw]
      exact tailNines_last_nonnine B y (r+3) hy
    have hrun : tailNines P'=r+move t := by omega
    have hspecial : x≠4+10*c := by
      intro hs
      dsimp only [y] at ht' hy
      omega
    apply Or.inr
    refine ⟨hspecial,hrun,ha,hl,hy,?_⟩
    rcases tailNines_decompose P' with hall | ⟨A',z,hz,hp'⟩
    · have he := congrArg List.length hall
      simp only [hw',List.length_replicate] at he
      exact False.elim (hn' (by simpa only [← he] using hall))
    · have htarget : targetWord t P'=
          ((tableFrame (t%76)).targetLeft++A'++[z])++
            List.replicate (tailNines P'+(3-move t)) 9 := by
        calc
          _ = (tableFrame (t%76)).targetLeft++
              (A'++[z]++List.replicate (tailNines P') 9)++
                List.replicate (3-move t) 9 := by
            rw [target_as_nines]
            exact congrArg (fun W : List Nat =>
              (tableFrame (t%76)).targetLeft++W++List.replicate (3-move t) 9) hp'
          _ = _ := by simp only [List.append_assoc,List.replicate_append_replicate]
      have hcount : tailNines P'+(3-move t)=r+3 := by omega
      have heq : (B++[y])++List.replicate (r+3) 9=
          ((tableFrame (t%76)).targetLeft++A'++[z])++List.replicate (r+3) 9 := by
        calc
          _ = targetWord t P' := hraw.symm
          _ = _ := by rw [htarget,hcount]
      have hprefix := (List.append_left_inj (List.replicate (r+3) 9)).mp heq
      have hzy : z=y := by simpa using (congrArg List.getLast? hprefix).symm
      exact ⟨A',by simpa only [hzy] using hp'⟩

#print axioms odd_defect_raw
#print axioms odd_defect_transition
end NeutralNineBoundaryClock
