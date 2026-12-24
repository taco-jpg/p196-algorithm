import P196.NeutralNineTailBudget.Main

/-! Actual neutral LEFT20 odd absorption. The complete scalar neutral-cell
classification is reused from NeutralRunInverse; no new finite census is
performed. The result retains the original accepted physical window and
its actual carry. This source awaits its own build and official replay. -/
namespace NeutralNineOddAbsorption

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem mixed_predecessor (s c : Nat) (hs : s<4) (hc : c≤1)
    (ht : tick s=state c (1-c)) :
    tile s=4+10*c ∧ leftBit s=c := by
  have hcase : c=0 ∨ c=1 := by omega
  rcases hcase with rfl | rfl
  · have h : (s+1)%4=1 := by simpa [tick,state] using ht
    have hz : s=0 := by omega
    subst s
    decide
  · have h : (s+1)%4=3 := by simpa [tick,state] using ht
    have hz : s=2 := by omega
    subst s
    decide

private theorem defect_scalar (x a c : Nat)
    (hx : x≤18) (ha : a≤1) (hc : c≤1) (hn : x≠9)
    (hl : (x+a)/10=c)
    (hy : (x+a)%10+(x+(1-c))%10=9) :
    x=4+10*c ∧ a=c := by
  have hh : 1-c≤1 := by omega
  have hb : (x+(1-c))/10≤1 := by omega
  let s := state a ((x+(1-c))/10)
  have hs : s<4 := state_bound a _ ha hb
  have h := (neutral_cell x a (1-c) hx ha hh).mp hy
  rcases h with h | h
  · exact False.elim (hn h.1)
  · have ht : tick s=state c (1-c) := by
      simpa only [s,hl] using h.2.symm
    have hm := mixed_predecessor s c hs hc ht
    refine ⟨h.1.trans hm.1,?_⟩
    exact (decode_state a ((x+(1-c))/10) ha hb).1.symm.trans hm.2

private theorem aligned_append_one (A : List Nat) (x l h : Nat) :
    NeutralRunInverse.aligned (A++[x]) l h =
      NeutralRunInverse.aligned A l ((x+h)/10)++
        [(x+exitCarry A l)%10+(x+h)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

/-- A genuine odd gain beyond the crop contribution must absorb the
rightmost non-nine coefficient. Its coefficient and incoming low carry
are forced by the existing four-state neutral inverse grammar. -/
theorem odd_positive_gain (P P' : List Nat) (t : Nat)
    (hw : P.length=20) (hw' : P'.length=20) (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hgain : tailNines P+move t<tailNines P') :
    ∃ A, P=A++[4+10*leftCarry P t]++List.replicate (tailNines P) 9 ∧
      A.length+1+tailNines P=20 ∧
      exitCarry A (tableFrame (t%76)).lowIn=leftCarry P t := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  let r := tailNines P
  change ∃ A, P=A++[4+10*c]++List.replicate r 9 ∧
    A.length+1+r=20 ∧ exitCarry A f.lowIn=c
  change r+move t<tailNines P' at hgain
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hHlen : (highPrefix f j).length=0 := by
    have hn : ¬t%2=0 := by omega
    simpa only [if_neg hn] using high_prefix_length t j
  have hH : highPrefix f j=[] := List.length_eq_zero_iff.mp hHlen
  have hHL : f.highLeft0.length=0 := by
    have hn : ¬(t%76)%2=0 := by rw [parity76]; omega
    simpa only [if_neg hn] using (table_facts t).2.1
  have hSum : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
  have hR : f.highRight0.length=1 := by omega
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hH,hR] at hwin
  change window (P++[9,9]) f.lowIn (1-c) [9*(1-c)] [] [9*c]=targetWord t P' at hwin
  have hm := move_bound t
  have hpref := tailNines_prefix_min f.targetLeft P'
  have htarget : tailNines (targetWord t P')=3-move t+tailNines (f.targetLeft++P') :=
    target_tail t P'
  have hmore : r+3<tailNines (targetWord t P') := by omega
  have hnext : tailNines P'≤20 := by
    simpa only [hw'] using tailNines_bound P'
  rcases tailNines_decompose P with hp | ⟨A,x,hn,hp⟩
  · have hl := congrArg List.length hp
    simp only [List.length_replicate,hw] at hl
    change 20=r at hl
    omega
  · change P=A++[x]++List.replicate r 9 at hp
    have hr2 : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=List.replicate (r+2) 9
      exact List.replicate_append_replicate
    have hQ : P++[9,9]=(A++[x])++List.replicate (r+2) 9 := by
      rw [hp]
      simp only [List.append_assoc,hr2]
    have hA : bounded A := by
      intro y hy
      exact h.1 y (by rw [hQ]; exact List.mem_append_left _ (List.mem_append_left _ hy))
    have hx : x≤18 := h.1 x (by rw [hQ]; simp)
    let a := exitCarry A f.lowIn
    have ha : a≤1 := exit_bound A f.lowIn hf.lowIn hA
    have hca : (x+a)/10≤1 := by omega
    have hce : c=(x+a)/10 := by
      change exitCarry (P++[9,9]) f.lowIn=(x+a)/10
      rw [hQ,exit_append,exit_append]
      change exitCarry (List.replicate (r+2) 9) ((x+a)/10)=(x+a)/10
      exact nine_exit (r+2) ((x+a)/10) hca
    have hpre : exitCarry (A++[x]) f.lowIn=c := by
      rw [exit_append]
      change (x+a)/10=c
      exact hce.symm
    have hodd := odd_suffix_window (A++[x]) f.lowIn c (r+2) hc hpre
    rw [hQ,hodd,aligned_append_one] at hwin
    let B := NeutralRunInverse.aligned A f.lowIn ((x+(1-c))/10)
    let y := (x+a)%10+(x+(1-c))%10
    change B++[y]++List.replicate (r+3) 9=targetWord t P' at hwin
    have hy : y=9 := by
      by_cases hy : y=9
      · exact hy
      · have hcount : tailNines (targetWord t P')=r+3 := by
          rw [← hwin]
          exact tailNines_last_nonnine B y (r+3) hy
        omega
    have hd := defect_scalar x a c hx ha hc hn hce.symm hy
    refine ⟨A,?_,?_,hd.2⟩
    · simpa only [hd.1] using hp
    · have hl := congrArg List.length hp
      simp only [List.length_append,List.length_cons,List.length_nil,
        List.length_replicate,hw] at hl
      omega

/-- The same restriction on every actual independent row of the original
228-cycle, retaining the literal final227-to0 edge. -/
theorem left20_positive_gain_defect (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hc : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1)
    (hgain : tailNines (P t)+move t<tailNines (P ((t+1)%228))) :
    ∃ A, P t=A++[4+10*leftCarry (P t) t]++List.replicate (tailNines (P t)) 9 ∧
      A.length+1+tailNines (P t)=20 ∧
      exitCarry A (tableFrame (t%76)).lowIn=leftCarry (P t) t :=
  odd_positive_gain (P t) (P ((t+1)%228)) t (hw t ht)
    (hw _ (Nat.mod_lt _ (by decide))) ho (hc t ht) hgain

#print axioms odd_positive_gain
#print axioms left20_positive_gain_defect
end NeutralNineOddAbsorption
