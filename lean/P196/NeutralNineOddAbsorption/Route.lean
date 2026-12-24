import P196.NeutralNineOddAbsorption.Core

/-! The complete source suffix absorbed by an actual odd neutral LEFT edge
obeys the existing NeutralRunInverse grammar. This is a physical adapter,
not a new grammar or a classification of cap existence. -/
namespace NeutralNineOddAbsorption

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem aligned_length (P : List Nat) (l h : Nat) :
    (NeutralRunInverse.aligned P l h).length=P.length := by
  simp [NeutralRunInverse.aligned,digits_length]

private theorem odd_aligned_window (P P' : List Nat) (t : Nat)
    (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    NeutralRunInverse.aligned P (tableFrame (t%76)).lowIn (1-leftCarry P t)++
      List.replicate 3 9=targetWord t P' := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hP : bounded P := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hcp : exitCarry P f.lowIn≤1 := exit_bound P f.lowIn hf.lowIn hP
  have he : exitCarry P f.lowIn=c := by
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
  have hSum : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
  have hR : f.highRight0.length=1 := by omega
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hH,hR] at hwin
  change window (P++List.replicate 2 9) f.lowIn (1-c)
    [9*(1-c)] [] [9*c]=targetWord t P' at hwin
  rw [odd_suffix_window P f.lowIn c 2 hc he] at hwin
  exact hwin

/-- The final `r_next-move` source coefficients are an actual neutral
inverse route. Its ports are computed from the genuine surrounding source;
the endpoint uses the true low exit and complementary high inlet. -/
theorem odd_target_suffix_route (P P' : List Nat) (t : Nat)
    (hw : P.length=20) (hw' : P'.length=20) (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    ∃ A B, P=A++B ∧ B.length=tailNines P'-move t ∧
      NeutralRunInverse.Route
        (state (exitCarry A (tableFrame (t%76)).lowIn)
          (exitCarry B.reverse (1-leftCarry P t)))
        B (state (leftCarry P t) (1-leftCarry P t)) := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let n := tailNines P'-move t
  let A := P.take (20-n)
  let B := P.drop (20-n)
  have hn : n≤20 := by
    have hb := tailNines_bound P'
    rw [hw'] at hb
    dsimp only [n]
    omega
  have hP : P=A++B := (List.take_append_drop (20-n) P).symm
  have hBlen : B.length=n := by
    dsimp only [B]
    rw [List.length_drop,hw]
    omega
  have hpb : bounded P := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hAb : bounded A := fun x hx => hpb x (by rw [hP]; exact List.mem_append_left _ hx)
  have hBb : bounded B := fun x hx => hpb x (by rw [hP]; exact List.mem_append_right _ hx)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hcp : exitCarry P f.lowIn≤1 := exit_bound P f.lowIn hf.lowIn hpb
  have he : exitCarry P f.lowIn=c := by
    change exitCarry P f.lowIn=exitCarry (P++[9,9]) f.lowIn
    rw [exit_append]
    change exitCarry P f.lowIn=exitCarry (List.replicate 2 9) (exitCarry P f.lowIn)
    exact (nine_exit 2 (exitCarry P f.lowIn) hcp).symm
  have hlo : exitCarry B (exitCarry A f.lowIn)=c := by
    rw [← exit_append,← hP]
    exact he
  have hm := move_bound t
  have hwin := odd_aligned_window P P' t ho h
  have hraw := congrArg tailNines hwin
  rw [tailNines_append_nines,target_tail] at hraw
  change 3+tailNines (NeutralRunInverse.aligned P f.lowIn (1-c))=
    3-move t+tailNines (f.targetLeft++P') at hraw
  have hmin := tailNines_prefix_min f.targetLeft P'
  have hlong : n≤tailNines (NeutralRunInverse.aligned P f.lowIn (1-c)) := by
    dsimp only [n]
    omega
  let L := NeutralRunInverse.aligned A f.lowIn (exitCarry B.reverse (1-c))
  let R := NeutralRunInverse.aligned B (exitCarry A f.lowIn) (1-c)
  have halign : NeutralRunInverse.aligned P f.lowIn (1-c)=L++R := by
    rw [hP,aligned_append]
  have hRlen : R.length=n := (aligned_length B _ _).trans hBlen
  have hRmin := tailNines_prefix_min L R
  have hRtail : tailNines R=R.length := by
    rw [halign] at hlong
    omega
  have hR := (tailNines_eq_length R).mp hRtail
  have ha : exitCarry A f.lowIn≤1 := exit_bound A f.lowIn hf.lowIn hAb
  have hh : 1-c≤1 := by omega
  have hroute := actual_to_route B (exitCarry A f.lowIn) (1-c) ha hh hBb
    (by simpa only [R,aligned_length] using hR)
  rw [hlo] at hroute
  exact ⟨A,B,hP,hBlen,hroute⟩

/-- Every genuine positive odd gain absorbs a strictly longer suffix than
the old terminal-nine run, and that whole suffix obeys the existing route. -/
theorem left20_absorbed_suffix_route (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hc : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1)
    (hgain : tailNines (P t)+move t<tailNines (P ((t+1)%228))) :
    ∃ A B, P t=A++B ∧ B.length=tailNines (P ((t+1)%228))-move t ∧
      tailNines (P t)<B.length ∧
      NeutralRunInverse.Route
        (state (exitCarry A (tableFrame (t%76)).lowIn)
          (exitCarry B.reverse (1-leftCarry (P t) t)))
        B (state (leftCarry (P t) t) (1-leftCarry (P t) t)) := by
  obtain ⟨A,B,hP,hB,hroute⟩ := odd_target_suffix_route
    (P t) (P ((t+1)%228)) t (hw t ht)
    (hw _ (Nat.mod_lt _ (by decide))) ho (hc t ht)
  exact ⟨A,B,hP,hB,by omega,hroute⟩

#print axioms odd_target_suffix_route
#print axioms left20_absorbed_suffix_route
end NeutralNineOddAbsorption
