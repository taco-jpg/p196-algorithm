import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Generic next-output10 restriction on the SAME K/L/T words after the
phase24 fourth11 cut. The source heads and the entire terminal4 residual
remain correlated. No v3/v7 premise or independent suffix choice is used.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyFourThreeSevenTenSources

private theorem fifth_ten_cell_zero
    (a d : Nat) (ha : a≤18) (hd : d≤1)
    (h : a%10+(6+(a+d)/10)=10) : a=4 ∨ a=13 := by
  have hbits : (a+d)/10=0 ∨ (a+d)/10=1 := by omega
  rcases hbits with h0|h1
  · have hlt : a<10 := by omega
    have hm : a%10=a := Nat.mod_eq_of_lt hlt
    exact Or.inl (by omega)
  · by_cases hlt : a<10
    · have hm : a%10=a := Nat.mod_eq_of_lt hlt
      omega
    · have hm : a%10=a-10 := by omega
      exact Or.inr (by omega)

private theorem fifth_ten_cell_one
    (a d : Nat) (ha : a≤18) (hd : d≤1)
    (h : (a+1)%10+(5+(a+d)/10)=10) : a=4 ∨ a=13 := by
  have hbits : (a+d)/10=0 ∨ (a+d)/10=1 := by omega
  rcases hbits with h0|h1
  · by_cases hlt : a+1<10
    · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt hlt
      exact Or.inl (by omega)
    · have ha9 : a=9 := by omega
      have hh : (5:Nat)=10 := by
        have he := h
        rw [h0] at he
        simpa only [ha9,Nat.reduceAdd,Nat.reduceMod] using he
      exact False.elim ((by decide : (5:Nat)≠10) hh)
  · have hlo : 10≤a+1 := by omega
    have hm : (a+1)%10=a+1-10 := by omega
    exact Or.inr (by omega)

private theorem aligned_terminal_four_nonempty
    (C N T : List Nat) (l i p : Nat)
    (hN : N=aligned C l 1)
    (hstate : p+i=4+exitCarry N.reverse 0)
    (hmap : T++[4]=paddedScan N i 0 p 2) : C≠[] := by
  intro hn
  have hNnil : N=[] := by
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hN
  have hs : p+i=4 := by
    simpa only [hNnil,List.reverse_nil,exitCarry,Nat.add_zero] using hstate
  have hh : (4:Nat)=(2+i)+p := by
    simpa only [hNnil,paddedScan,digits,exitCarry,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons] using
      congrArg (fun X : List Nat => X.reverse.headD 0) hmap
  omega

abbrev FifthTenRows (K L T : List Nat) (z : Nat) : Prop :=
  ∃ k C N, K=k::C ∧ bounded C ∧ bounded N ∧ C≠[] ∧
    ((z=3 ∧ k=2 ∧ exitCarry C.reverse 1=0 ∧
      N=aligned C 0 1 ∧ L=4::N ∧
      T++[4]=paddedScan N 0 0 (4+exitCarry N.reverse 0) 2) ∨
     (z=3 ∧ k=6 ∧ exitCarry C.reverse 1=1 ∧
      N=aligned C 0 1 ∧ L=13::N ∧
      T++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2) ∨
     (z=7 ∧ k=12 ∧ exitCarry C.reverse 1=0 ∧
      N=aligned C 1 1 ∧ L=4::N ∧
      T++[4]=paddedScan N 0 0 (4+exitCarry N.reverse 0) 2) ∨
     (z=7 ∧ k=16 ∧ exitCarry C.reverse 1=1 ∧
      N=aligned C 1 1 ∧ L=13::N ∧
      T++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2))

theorem phase24_three_seven_ten_sources
    (K L T : List Nat) (z : Nat) (hK : bounded K) (hL : bounded L)
    (hLword : L=aligned K 0 1)
    (hRows :
      (z=3 ∧ exitCarry K.reverse 1=0 ∧
        (10::T)++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
      (z=7 ∧ exitCarry K.reverse 1=1 ∧
        (10::T)++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) :
    L=aligned K 0 1 ∧
    ((z=3 ∧ exitCarry K.reverse 1=0 ∧
        (10::T)++[4]=paddedScan L 0 0 (6+exitCarry L.reverse 0) 2) ∨
     (z=7 ∧ exitCarry K.reverse 1=1 ∧
        (10::T)++[4]=paddedScan L 1 0 (5+exitCarry L.reverse 0) 2)) ∧
      FifthTenRows K L T z := by
  have hKne : K≠[] := by
    intro hn
    have hLn : L=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hLword
    rcases hRows with h3|h7
    · have hbad : (10:Nat)=8 := by
        simpa only [hLn,paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.cons_append,List.headD_cons,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) h3.2.2
      exact (by decide : (10:Nat)≠8) hbad
    · have hbad : (10:Nat)=8 := by
        simpa only [hLn,paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.cons_append,List.headD_cons,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) h7.2.2
      exact (by decide : (10:Nat)≠8) hbad
  obtain ⟨k,C,hKshape⟩ : ∃ k C, K=k::C := by
    cases K with
    | nil => exact False.elim (hKne rfl)
    | cons k C => exact ⟨k,C,rfl⟩
  have hk : k≤18 := hK k (by rw [hKshape]; exact List.mem_cons_self)
  have hC : bounded C := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem k hx
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let a := k%10+(k+q)%10
  let N := aligned C (k/10) 1
  have hLshape : L=a::N := by
    simpa only [hKshape,aligned_cons,Nat.add_zero,a,N,q] using hLword
  have ha : a≤18 := hL a (by rw [hLshape]; exact List.mem_cons_self)
  have hN : bounded N := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem a hx
  let d := exitCarry N.reverse 0
  have hd : d≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  rcases hRows with h3|h7
  · have hquot : (k+q)/10=0 := by
      simpa only [hKshape,List.reverse_cons,exit_append,exitCarry,q] using h3.2.1
    have hcells : (a%10+(6+(a+d)/10))::
        paddedScan N (a/10) 0 ((a+d)%10) 2=10::(T++[4]) := by
      have hh := h3.2.2.symm
      rw [hLshape,padded_scan_cons] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,d,
        List.cons_append] using hh
    have hhead : a%10+(6+(a+d)/10)=10 := (List.cons.inj hcells).1
    have hcut : paddedScan N (a/10) 0 ((a+d)%10) 2=T++[4] :=
      (List.cons.inj hcells).2
    rcases fifth_ten_cell_zero a d ha hd hhead with ha4|ha13
    · have hn : a≠9 := by rw [ha4]; decide
      have hsource := nonnine_cell_unique k 2 0 q 0 hk (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha4) hn
      have hNword : N=aligned C 0 1 := by simp only [N,hsource.1,Nat.reduceDiv]
      have hmod : (4+d)%10=4+d := Nat.mod_eq_of_lt (by omega)
      have hTmap : T++[4]=paddedScan N 0 0 (4+d) 2 := by
        simpa only [ha4,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := aligned_terminal_four_nonempty C N T 0 0 (4+d)
        hNword (by change (4+d)+0=4+d; omega) hTmap
      exact ⟨hLword,Or.inl h3,k,C,N,hKshape,hC,hN,hCne,
        Or.inl ⟨h3.1,hsource.1,hsource.2,hNword,
          by simpa only [ha4] using hLshape,hTmap⟩⟩
    · have hn : a≠9 := by rw [ha13]; decide
      have hsource := nonnine_cell_unique k 6 0 q 1 hk (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha13) hn
      have hNword : N=aligned C 0 1 := by simp only [N,hsource.1,Nat.reduceDiv]
      have hmod : (13+d)%10=3+d := by omega
      have hTmap : T++[4]=paddedScan N 1 0 (3+d) 2 := by
        simpa only [ha13,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := aligned_terminal_four_nonempty C N T 0 1 (3+d)
        hNword (by change (3+d)+1=4+d; omega) hTmap
      exact ⟨hLword,Or.inl h3,k,C,N,hKshape,hC,hN,hCne,
        Or.inr (Or.inl ⟨h3.1,hsource.1,hsource.2,hNword,
          by simpa only [ha13] using hLshape,hTmap⟩)⟩
  · have hquot : (k+q)/10=1 := by
      simpa only [hKshape,List.reverse_cons,exit_append,exitCarry,q] using h7.2.1
    have hcells : ((a+1)%10+(5+(a+d)/10))::
        paddedScan N ((a+1)/10) 0 ((a+d)%10) 2=10::(T++[4]) := by
      have hh := h7.2.2.symm
      rw [hLshape,padded_scan_cons] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,d,List.cons_append] using hh
    have hhead : (a+1)%10+(5+(a+d)/10)=10 := (List.cons.inj hcells).1
    have hcut : paddedScan N ((a+1)/10) 0 ((a+d)%10) 2=T++[4] :=
      (List.cons.inj hcells).2
    rcases fifth_ten_cell_one a d ha hd hhead with ha4|ha13
    · have hn : a≠9 := by rw [ha4]; decide
      have hsource := nonnine_cell_unique k 12 0 q 0 hk (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha4) hn
      have hNword : N=aligned C 1 1 := by simp only [N,hsource.1,Nat.reduceDiv]
      have hmod : (4+d)%10=4+d := Nat.mod_eq_of_lt (by omega)
      have hTmap : T++[4]=paddedScan N 0 0 (4+d) 2 := by
        simpa only [ha4,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := aligned_terminal_four_nonempty C N T 1 0 (4+d)
        hNword (by change (4+d)+0=4+d; omega) hTmap
      exact ⟨hLword,Or.inr h7,k,C,N,hKshape,hC,hN,hCne,
        Or.inr (Or.inr (Or.inl ⟨h7.1,hsource.1,hsource.2,hNword,
          by simpa only [ha4] using hLshape,hTmap⟩))⟩
    · have hn : a≠9 := by rw [ha13]; decide
      have hsource := nonnine_cell_unique k 16 0 q 1 hk (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha13) hn
      have hNword : N=aligned C 1 1 := by simp only [N,hsource.1,Nat.reduceDiv]
      have hmod : (13+d)%10=3+d := by omega
      have hTmap : T++[4]=paddedScan N 1 0 (3+d) 2 := by
        simpa only [ha13,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := aligned_terminal_four_nonempty C N T 1 1 (3+d)
        hNword (by change (3+d)+1=4+d; omega) hTmap
      exact ⟨hLword,Or.inr h7,k,C,N,hKshape,hC,hN,hCne,
        Or.inr (Or.inr (Or.inr ⟨h7.1,hsource.1,hsource.2,hNword,
          by simpa only [ha13] using hLshape,hTmap⟩))⟩

#print axioms fifth_ten_cell_zero
#print axioms fifth_ten_cell_one
#print axioms aligned_terminal_four_nonempty
#print axioms phase24_three_seven_ten_sources
end PhaseTwentyFourThreeSevenTenSources
end UniformCapLeftTailDynamics
