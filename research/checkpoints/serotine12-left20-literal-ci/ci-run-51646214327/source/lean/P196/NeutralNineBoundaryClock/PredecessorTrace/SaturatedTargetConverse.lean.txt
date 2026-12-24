import P196.NeutralNineOddAbsorption.Route

/-! Converse for the complete physical odd edge into a target with one
leading coefficient and nineteen trailing nines. The two outer output
equations retain the original moving crop. The actual high-exit guard
is an explicit premise: a neutral inverse route alone does not supply it.
No projected cycle or returning cap is inferred from one accepted edge. -/
namespace NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Restore all original acceptance obligations from the complete aligned
odd output. In particular, the original high-exit guard is retained. -/
theorem odd_accept_of_aligned (P P' : List Nat) (t : Nat)
    (ho : t%2=1) (hb : bounded P)
    (hg : highGuard (tableFrame (t%76))
      (exitCarry (P++[9,9]).reverse (1-leftCarry P t))=true)
    (hraw : NeutralRunInverse.aligned P (tableFrame (t%76)).lowIn
      (1-leftCarry P t)++List.replicate 3 9=targetWord t P') :
    Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]) := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hQ : bounded (P++[9,9]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hb x hx
    · simp only [List.mem_cons,List.mem_singleton] at hx
      omega
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn hQ
  have hcp : exitCarry P f.lowIn≤1 := exit_bound P f.lowIn hf.lowIn hb
  have hpre : exitCarry P f.lowIn=c := by
    change exitCarry P f.lowIn=exitCarry (P++[9,9]) f.lowIn
    rw [exit_append]
    change exitCarry P f.lowIn=exitCarry (List.replicate 2 9) (exitCarry P f.lowIn)
    exact (nine_exit 2 (exitCarry P f.lowIn) hcp).symm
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
  refine ⟨hQ,?_,?_,?_⟩
  · simpa only [leftFrameAt,PeriodicCapGluing.leftFrame,highGuard] using hg
  · have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
        (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
          targetWord t P' := by
      rw [hH,hR]
      change window (P++List.replicate 2 9) f.lowIn (1-c)
        [9*(1-c)] [] [9*c]=targetWord t P'
      rw [odd_suffix_window P f.lowIn c 2 hc hpre]
      exact hraw
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using hwin
  · simp only [leftFrameAt,PeriodicCapGluing.leftFrame,ite_self]

/-- A complete neutral route of length eighteen and the two actual outer
output equations reconstruct the whole accepted odd moving edge. The low
inlet, suffix reverse exit, total carry, crop, and prefix guard are all
computed from the same source word and original exterior frame. -/
theorem odd_moving_accept_of_outer_route (P : List Nat) (t a b x : Nat)
    (B : List Nat) (ho : t%2=1) (hm : move t=1)
    (hb : bounded P) (hP : P=[a,b]++B) (hB : B.length=18)
    (hg : highGuard (tableFrame (t%76))
      (exitCarry (P++[9,9]).reverse (1-leftCarry P t))=true)
    (hr : NeutralRunInverse.Route
      (state ((b+(a+(tableFrame (t%76)).lowIn)/10)/10)
        (exitCarry B.reverse (1-leftCarry P t)))
      B (state (leftCarry P t) (1-leftCarry P t)))
    (hfirst : (a+(tableFrame (t%76)).lowIn)%10+
      (a+(b+exitCarry B.reverse (1-leftCarry P t))/10)%10=
        (tableFrame (t%76)).targetLeft.headD 0)
    (hsecond : (b+(a+(tableFrame (t%76)).lowIn)/10)%10+
      (b+exitCarry B.reverse (1-leftCarry P t))%10=x) :
    Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (([x]++List.replicate 19 9)++[9,9]) := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let l := f.lowIn
  let v := exitCarry B.reverse (1-c)
  let u := exitCarry [a,b] l
  have hAB : bounded [a,b] := by
    intro y hy
    exact hb y (by rw [hP]; exact List.mem_append_left B hy)
  have hBB : bounded B := by
    intro y hy
    exact hb y (by rw [hP]; exact List.mem_append_right [a,b] hy)
  have hl : l≤1 := low_in_bound t
  have hu : u≤1 := exit_bound [a,b] l hl hAB
  have hQ : bounded (P++[9,9]) := by
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact hb y hy
    · simp only [List.mem_cons,List.mem_singleton] at hy
      omega
  have hc : c≤1 := exit_bound (P++[9,9]) l hl hQ
  have hcomp : 1-c≤1 := by omega
  have hv : v≤1 := exit_bound B.reverse (1-c) hcomp (by simpa [bounded] using hBB)
  have hr' : NeutralRunInverse.Route (state u v) B (state c (1-c)) := hr
  have hn := (neutral_ports_iff B u v c (1-c) hu hv hc hcomp hBB).mpr hr'
  have hprefix : NeutralRunInverse.aligned [a,b] l v=
      [f.targetLeft.headD 0,x] := by
    change [(a+l)%10+(a+(b+v)/10)%10,
      (b+(a+l)/10)%10+(b+v)%10]=_
    rw [hfirst,hsecond]
  have haligned : NeutralRunInverse.aligned P l (1-c)=
      [f.targetLeft.headD 0,x]++List.replicate 18 9 := by
    rw [hP,aligned_append]
    change NeutralRunInverse.aligned [a,b] l v++
      NeutralRunInverse.aligned B u (1-c)=_
    rw [hprefix,hn.2.2,hB]
  have hTLlen : f.targetLeft.length=1 := (table_facts t).2.2.1.trans hm
  obtain ⟨d,hTL⟩ := List.length_eq_one_iff.mp hTLlen
  have hTL' : f.targetLeft=[f.targetLeft.headD 0] := by rw [hTL]; rfl
  apply odd_accept_of_aligned P ([x]++List.replicate 19 9) t ho hb hg
  change NeutralRunInverse.aligned P l (1-c)++List.replicate 3 9=_
  rw [haligned,target_as_nines,hm]
  change ([f.targetLeft.headD 0,x]++List.replicate 18 9)++List.replicate 3 9=
    f.targetLeft++([x]++List.replicate 19 9)++List.replicate 2 9
  rw [hTL']
  simp only [List.append_assoc,List.replicate_append_replicate,
    List.cons_append,List.nil_append]

#print axioms odd_accept_of_aligned
#print axioms odd_moving_accept_of_outer_route
end NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget
