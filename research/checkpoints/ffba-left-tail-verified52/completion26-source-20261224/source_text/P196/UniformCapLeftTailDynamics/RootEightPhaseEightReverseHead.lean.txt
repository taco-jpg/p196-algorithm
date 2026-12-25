import P196.UniformCapLeftTailDynamics.RootEightPhaseEightSixteenPrefix

/-! A shared physical head consequence of the phase-nine reverse guard.
The terminal parameter is retained; no return is assigned to a prefix. -/
namespace UniformCapLeftTailDynamics.PhaseEightSixteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase8_reverse_one_head_at_least_ten
    (T : List Nat) (w : Nat) (hT : bounded T)
    (hTr : exitCarry T.reverse 0=1)
    (hW : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hL : bounded (phase8Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) w))
    (hLr : exitCarry (phase8Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) w).reverse 1=1) :
    T≠[] ∧ 10≤T.headD 0 := by
  cases T with
  | nil =>
    simp [exitCarry] at hTr
  | cons t S =>
    have hS : bounded S := by
      intro x hx
      exact hT x (List.mem_cons_of_mem _ hx)
    have hs : exitCarry S.reverse 0≤1 :=
      exit_bound S.reverse 0 (by decide) (by simpa [bounded] using hS)
    have ht : (t+exitCarry S.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
    have htlo : 9≤t := by omega
    have htnine : t≠9 := by
      intro heq
      subst t
      have hs1 : exitCarry S.reverse 0=1 := by omega
      have hWform :
          N152CarrySeparation.NeutralRunInverse.aligned (9::S) 0 0 =
          9::N152CarrySeparation.NeutralRunInverse.aligned S 0 0 := by
        rw [aligned_cons]
        simp only [hs1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      rw [hWform] at hW hL hLr
      let A := N152CarrySeparation.NeutralRunInverse.aligned S 0 0
      change bounded (9::A) at hW
      change bounded (phase8Prefix (9::A) w) at hL
      change exitCarry (phase8Prefix (9::A) w).reverse 1=1 at hLr
      have hwrev : exitCarry (9::A).reverse 0≤1 :=
        exit_bound (9::A).reverse 0 (by decide) (by
          intro x hx
          exact hW x (by simpa only [List.mem_reverse] using hx))
      let B := List.zipWith (fun a b : Nat => a+b)
        (digits A 1++[w+exitCarry (9::A) 1])
        (digits (9::A).reverse 0).reverse
      have hLform : phase8Prefix (9::A) w =
          (7+exitCarry (9::A).reverse 0)::B := by
        dsimp only [B]
        simp only [phase8Prefix,digits,List.cons_append,List.zipWith_cons_cons,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]
      rw [hLform] at hL hLr
      have hB : bounded B := by
        intro x hx
        exact hL x (List.mem_cons_of_mem _ hx)
      have hb : exitCarry B.reverse 1≤1 :=
        exit_bound B.reverse 1 (by decide) (by simpa [bounded] using hB)
      have hl : (7+exitCarry (9::A).reverse 0+exitCarry B.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hLr
      omega
    constructor
    · exact List.cons_ne_nil _ _
    · change 10≤t
      omega

#print axioms phase8_reverse_one_head_at_least_ten
end UniformCapLeftTailDynamics.PhaseEightSixteenPrefix
