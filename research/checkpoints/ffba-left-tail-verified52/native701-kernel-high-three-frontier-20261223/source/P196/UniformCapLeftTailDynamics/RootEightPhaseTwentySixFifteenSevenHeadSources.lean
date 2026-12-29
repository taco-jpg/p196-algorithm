import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightFifteenSevenSuffix

/-! The SAME fifteen-seven phase25 suffix is peeled through the complete
phase26 residual map. Both original ports and the exact remaining source
word, inlet and pad are retained. No finite census or branch exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightFifteenSevenSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixFifteenSevenHeadSources

abbrev FifteenSevenFirstSuffixRows (w r a y s : Nat) : Prop :=
  (w=9 ∧ r=1 ∧ a=9 ∧ y=6+s) ∨
  (w=10 ∧ r=0 ∧ a=0 ∧ y=7) ∨
  (w=10 ∧ r=1 ∧ a=1 ∧ y=8) ∨
  (w=11 ∧ r=0 ∧ a=2 ∧ y=9) ∨
  (w=14 ∧ r=1 ∧ a=9 ∧ y=6+s) ∨
  (w=15 ∧ r=0 ∧ a=10 ∧ y=8) ∨
  (w=15 ∧ r=1 ∧ a=11 ∧ y=9)

private theorem fifteen_seven_suffix_head_scalar
    (w r a y s : Nat) (hwlo : 9≤w) (hwhi : w≤15)
    (hr : r≤1) (hs : s≤1)
    (hquot : (w+r)/10=1)
    (hcoeff : a=w%10+(w+r)%10)
    (hy : y≤9)
    (hhead : y=(a+1)%10+(6+(a+s)/10)) :
    FifteenSevenFirstSuffixRows w r a y s := by
  by_cases hw9 : w=9
  · have hr1 : r=1 := by omega
    have ha9 : a=9 := by
      simpa only [hw9,hr1,Nat.reduceAdd,Nat.reduceMod] using hcoeff
    have hsquot : (9+s)/10=s := by omega
    have hy6 : y=6+s := by
      simpa only [ha9,Nat.reduceAdd,Nat.reduceMod,hsquot,Nat.zero_add] using hhead
    exact Or.inl ⟨hw9,hr1,ha9,hy6⟩
  · have hw10 : 10≤w := by omega
    have hm0 : w%10=w-10 := by omega
    have hm1 : (w+r)%10=w+r-10 := by omega
    have halin : a+20=2*w+r := by
      rw [hm0,hm1] at hcoeff
      omega
    have ha11 : a≤11 := by omega
    by_cases ha8 : a≤8
    · have ham : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      have haq : (a+s)/10=0 := Nat.div_eq_of_lt (by omega)
      have hy7 : y=a+7 := by
        rw [ham,haq] at hhead
        omega
      have ha2 : a≤2 := by omega
      by_cases hwEq : w=10
      · have hrCases : r=0 ∨ r=1 := by omega
        rcases hrCases with hr0|hr1
        · exact Or.inr (Or.inl ⟨hwEq,hr0,by omega,by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hwEq,hr1,by omega,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by omega,by omega,by omega,by omega⟩)))
    · have ha9lo : 9≤a := by omega
      by_cases ha9 : a=9
      · have hw14 : w=14 := by omega
        have hr1 : r=1 := by omega
        have hsquot : (9+s)/10=s := by omega
        have hy6 : y=6+s := by
          simpa only [ha9,Nat.reduceAdd,Nat.reduceMod,hsquot,Nat.zero_add] using hhead
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hw14,hr1,ha9,hy6⟩))))
      · have hw15 : w=15 := by omega
        have hrCases : r=0 ∨ r=1 := by omega
        rcases hrCases with hr0|hr1
        · have ha10 : a=10 := by omega
          have ham : (a+1)%10=1 := by omega
          have haq : (a+s)/10=1 := by omega
          have hy8 : y=8 := by
            rw [ham,haq] at hhead
            omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hw15,hr0,ha10,hy8⟩)))))
        · have ha11Eq : a=11 := by omega
          have ham : (a+1)%10=2 := by omega
          have haq : (a+s)/10=1 := by omega
          have hy9 : y=9 := by
            rw [ham,haq] at hhead
            omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨hw15,hr1,ha11Eq,hy9⟩)))))

theorem phase26_fifteen_seven_head_sources
    (W Y : List Nat) (hW : bounded W) (hY : bounded Y)
    (hN : bounded (aligned W 0 0))
    (hWr : exitCarry W.reverse 0=1)
    (hYr : exitCarry Y.reverse 1=0)
    (hmap : Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0)) :
    (Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0)) ∧
    exitCarry W.reverse 0=1 ∧ exitCarry Y.reverse 1=0 ∧
    (W.headD 0=9 ∨ W.headD 0=10 ∨ W.headD 0=11 ∨
      W.headD 0=14 ∨ W.headD 0=15) ∧
    ∃ w Z y T N a, bounded Z ∧ bounded T ∧ bounded N ∧
      W=w::Z ∧ Y=y::T ∧ N=aligned Z (w/10) 0 ∧
      aligned W 0 0=a::N ∧
      a=w%10+(w+exitCarry Z.reverse 0)%10 ∧
      FifteenSevenFirstSuffixRows w (exitCarry Z.reverse 0) a y
        (exitCarry N.reverse 0) ∧
      T++[16]=phase38Scan N ((a+1)/10)
        ((a+exitCarry N.reverse 0)%10) := by
  refine ⟨hmap,hWr,hYr,?_⟩
  obtain ⟨hWne,hWlo,hWhi⟩ :=
    phase26_fifteen_suffix_head_bounds W Y hW hN hWr hYr hmap
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons w Z =>
    have hZ : bounded Z := fun b hb => hW b (List.mem_cons_of_mem w hb)
    have hwlo : 9≤w := by simpa only [List.headD_cons] using hWlo
    have hwhi : w≤15 := by simpa only [List.headD_cons] using hWhi
    let r := exitCarry Z.reverse 0
    have hr : r≤1 := exit_bound Z.reverse 0 (by decide)
      (fun b hb => hZ b (List.mem_reverse.mp hb))
    have hquot : (w+r)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hWr
    let a := w%10+(w+r)%10
    let N := aligned Z (w/10) 0
    have hword : aligned (w::Z) 0 0=a::N := by
      simp only [aligned_cons,Nat.add_zero,a,N,r]
    have hNb : bounded N := by
      intro b hb
      apply hN b
      rw [hword]
      exact List.mem_cons_of_mem a hb
    let s := exitCarry N.reverse 0
    have hs : s≤1 := exit_bound N.reverse 0 (by decide)
      (fun b hb => hNb b (List.mem_reverse.mp hb))
    cases Y with
    | nil =>
      have hbad : (1:Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hYr
      exact False.elim ((by decide : (1:Nat)≠0) hbad)
    | cons y T =>
      have hT : bounded T := fun b hb => hY b (List.mem_cons_of_mem y hb)
      have hyquot : (y+exitCarry T.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
      have hy : y≤9 := by omega
      have hCells : y::(T++[16])=
          ((a+1)%10+(6+(a+s)/10))::
            paddedScan N ((a+1)/10) 0 ((a+s)%10) 8 := by
        change (y::T)++[16]=paddedScan (aligned (w::Z) 0 0) 1 0
          (6+exitCarry (aligned (w::Z) 0 0).reverse 0) 8 at hmap
        simpa only [hword,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.cons_append,s] using hmap
      have hRows : FifteenSevenFirstSuffixRows w r a y s :=
        fifteen_seven_suffix_head_scalar w r a y s hwlo hwhi hr hs
          hquot rfl hy (List.cons.inj hCells).1
      have hCover : w=9 ∨ w=10 ∨ w=11 ∨ w=14 ∨ w=15 := by
        rcases hRows with h9|h10z|h10o|h11|h14|h15z|h15o
        · exact Or.inl h9.1
        · exact Or.inr (Or.inl h10z.1)
        · exact Or.inr (Or.inl h10o.1)
        · exact Or.inr (Or.inr (Or.inl h11.1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h14.1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h15z.1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h15o.1)))
      refine ⟨by simpa only [List.headD_cons] using hCover,
        w,Z,y,T,N,a,hZ,hT,hNb,rfl,rfl,rfl,hword,rfl,hRows,?_⟩
      change T++[16]=paddedScan N ((a+1)/10) 0 ((a+s)%10) 8
      exact (List.cons.inj hCells).2

#print axioms fifteen_seven_suffix_head_scalar
#print axioms phase26_fifteen_seven_head_sources
end PhaseTwentySixFifteenSevenHeadSources
end UniformCapLeftTailDynamics
