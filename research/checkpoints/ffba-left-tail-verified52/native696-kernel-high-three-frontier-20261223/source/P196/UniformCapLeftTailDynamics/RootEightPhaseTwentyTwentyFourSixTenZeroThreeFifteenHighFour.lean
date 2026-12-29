import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeFifteenLowFour

/-! The SAME late suffix bound removes the head18 outcome of the high4
residual. The complete terminal4 map and the remaining source ports stay.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowFour
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeFifteenHighFour

theorem reverse_zero_aligned_reverse_zero_head_bound
    (G P : List Nat) (hG : bounded G)
    (hGr : exitCarry G.reverse 1=0) (hPword : P=aligned G 0 1)
    (hPr : exitCarry P.reverse 0=0) : G.headD 0≤4 := by
  cases G with
  | nil => exact Nat.zero_le 4
  | cons g E =>
    let q := exitCarry E.reverse 1
    have hsource : (g+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hGr
    have hgm : g%10=g := Nat.mod_eq_of_lt (by omega)
    have hgqm : (g+q)%10=g+q := Nat.mod_eq_of_lt (by omega)
    let I := aligned E (g/10) 1
    have hPshape : P=(g+(g+q))::I := by
      simpa only [aligned_cons,Nat.add_zero,q,I,hgm,hgqm] using hPword
    have himage : (g+(g+q)+exitCarry I.reverse 0)/10=0 := by
      simpa only [hPshape,List.reverse_cons,exit_append,exitCarry] using hPr
    change g≤4
    omega

theorem high_four_late_suffix_sources
    (R J G P W : List Nat)
    (hR : bounded R) (hJ : bounded J) (hG : bounded G)
    (hRne : R≠[]) (hRr : exitCarry R.reverse 1=0)
    (hRf : exitCarry R 1=1) (hState : Terminal16State R 1)
    (hJword : J=aligned R 1 1) (hJr : exitCarry J.reverse 1=1)
    (hGr : exitCarry G.reverse 1=0) (hPword : P=aligned G 0 1)
    (hPr : exitCarry P.reverse 0=0)
    (hFour : 4::G=paddedScan J 0 1 0 4)
    (hWmap : W++[4]=paddedScan P 1 0 9 2)
    (hWne : W≠[]) (hWhi : W.headD 0≤15) :
    ∃ S T N K H I W1,
      bounded S ∧ bounded T ∧ bounded N ∧ bounded K ∧ bounded H ∧
      R=6::S ∧ exitCarry S.reverse 1=1 ∧ exitCarry S 0=1 ∧
      Terminal16State S 5 ∧ J=14::N ∧ N=aligned S 0 1 ∧
      exitCarry N.reverse 1=0 ∧ N=9::K ∧ exitCarry K.reverse 1=0 ∧
      G=4::H ∧ H=paddedScan K 1 1 9 4 ∧ exitCarry H.reverse 1=1 ∧
      H.headD 0≤14 ∧ I=aligned H 0 1 ∧ exitCarry I.reverse 0=0 ∧
      P=9::I ∧ W=9::W1 ∧ W1++[4]=paddedScan I 1 0 9 2 ∧
      exitCarry T.reverse 1=1 ∧
      ((S=9::T ∧ exitCarry T 0=1 ∧ Terminal16State T 4 ∧ K=aligned T 0 1) ∨
       (S=14::T ∧ exitCarry T 1=1 ∧ Terminal16State T 9 ∧ K=aligned T 1 1)) := by
  obtain ⟨b,S,a,N,q,hRshape,hb,hS,hqword,hq,haWord,hJshape,ha,hN,hNword⟩ :=
    aligned_first_cell R J 1 hR hJ hJword hRne
  let r := exitCarry N.reverse 1
  have hr : r≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hquotJ : (a+r)/10=1 := by
    simpa only [hJshape,List.reverse_cons,exit_append,exitCarry,r] using hJr
  have hcell : a%10=4 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hFour
    rw [hJshape,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero] using hh.symm
  have ha14 : a=14 := by omega
  have hquotR : (b+q)/10=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hRr
  have hsource := nonnine_cell_unique b 6 1 q 1 hb (by decide) (by decide) hq
    (by decide)
    (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquotR)
    (by simpa only [Nat.reduceAdd,Nat.reduceMod] using haWord.symm.trans ha14)
    (by rw [←haWord,ha14]; decide)
  have hR6 : R=6::S := by simpa only [hsource.1] using hRshape
  have hSr : exitCarry S.reverse 1=1 := hqword.symm.trans hsource.2
  have hSf : exitCarry S 0=1 := by
    simpa only [hR6,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
  have hStateS : Terminal16State S 5 := by
    simpa only [Nat.reduceSub] using
      (terminal16_normal_step S 1 6 (by simpa only [hR6] using hState)
        (by decide) (by decide))
  have hJ14 : J=14::N := by simpa only [ha14] using hJshape
  have hNword' : N=aligned S 0 1 := by
    simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hNword
  have hmod14 : (14+r)%10=4+r := by omega
  have hGmap : G=paddedScan N 1 1 (4+r) 4 := by
    have he := hFour
    rw [hJ14,padded_scan_cons] at he
    simpa only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,List.cons.injEq,
      true_and,hmod14,r] using he
  have hGhi := reverse_zero_aligned_reverse_zero_head_bound G P hG hGr hPword hPr
  have hGlo : 4+r≤G.headD 0 := by
    simpa only [←hGmap] using (scan4_head_bounds N 1 1 (4+r) (by decide)).1
  have hr0 : r=0 := by omega
  have hG4 : G.headD 0=4 := by omega
  have hNr : exitCarry N.reverse 1=0 := hr0
  obtain ⟨n,K,hNshape⟩ : ∃ n K, N=n::K := by
    cases N with
    | nil =>
      have hbad : (1 : Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hNr
      omega
    | cons n K => exact ⟨n,K,rfl⟩
  have hn : n≤18 := hN n (by rw [hNshape]; exact List.mem_cons_self)
  have hK : bounded K := fun x hx => hN x (by rw [hNshape]; exact List.mem_cons_of_mem n hx)
  let k := exitCarry K.reverse 1
  have hk : k≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hnq : (n+k)/10=0 := by
    simpa only [hNshape,List.reverse_cons,exit_append,exitCarry,k] using hNr
  have hnhead : (n+1)%10+4=4 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hGmap
    rw [hNshape,padded_scan_cons] at hh
    simpa only [List.headD_cons,hr0,Nat.add_zero,hG4] using hh.symm
  have hn9 : n=9 := by omega
  have hk0 : k=0 := by omega
  have hKr : exitCarry K.reverse 1=0 := hk0
  have hN9 : N=9::K := by simpa only [hn9] using hNshape
  let H := paddedScan K 1 1 9 4
  have hGword : G=4::H := by
    simpa only [hN9,padded_scan_cons,hr0,hKr,H,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hGmap
  have hH : bounded H := fun x hx => hG x (by rw [hGword]; exact List.mem_cons_of_mem 4 hx)
  let e := exitCarry H.reverse 1
  have he : e≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  let I := aligned H 0 1
  have hm4 : (4+e)%10=4+e := Nat.mod_eq_of_lt (by omega)
  have ha4 : 4+(4+e)=8+e := by omega
  have hPshape : P=(8+e)::I := by
    simpa only [hGword,aligned_cons,e,I,Nat.add_zero,
      Nat.reduceMod,Nat.reduceDiv,hm4,ha4] using hPword
  obtain ⟨w,W1,hWshape⟩ : ∃ w W1, W=w::W1 := by
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w W1 => exact ⟨w,W1,rfl⟩
  have hw15 : w≤15 := by simpa only [hWshape,List.headD_cons] using hWhi
  have hhead : w=(8+e+1)%10+9 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hWmap
    rw [hPshape,padded_scan_cons] at hh
    simpa only [hWshape,List.cons_append,List.headD_cons] using hh
  have he1 : e=1 := by
    by_cases he0 : e=0
    · have hw18 : w=18 := by
        simpa only [he0,Nat.reduceAdd,Nat.reduceMod] using hhead
      omega
    · omega
  have hHr : exitCarry H.reverse 1=1 := he1
  have hP9 : P=9::I := by simpa only [he1,Nat.reduceAdd] using hPshape
  have hIrq : (9+exitCarry I.reverse 0)/10=0 := by
    simpa only [hP9,List.reverse_cons,exit_append,exitCarry] using hPr
  have hIr : exitCarry I.reverse 0=0 := by omega
  have hw9 : w=9 := by simpa only [he1,Nat.reduceAdd,Nat.reduceMod] using hhead
  have hW9 : W=9::W1 := by simpa only [hw9] using hWshape
  have hWtail : W1++[4]=paddedScan I 1 0 9 2 := by
    have hh := congrArg (fun A : List Nat => A.tail) hWmap
    rw [hP9,padded_scan_cons] at hh
    simpa only [hW9,List.cons_append,List.tail_cons,hIr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hHhi : H.headD 0≤14 :=
    reverse_one_aligned_reverse_zero_head_bound H I hH hHr rfl hIr
  have hSne : S≠[] := by
    intro hn
    have hbad : (0 : Nat)=1 := by
      simpa only [hn,exitCarry] using hSf
    omega
  obtain ⟨s,T,hSshape⟩ : ∃ s T, S=s::T := by
    cases S with
    | nil => exact False.elim (hSne rfl)
    | cons s T => exact ⟨s,T,rfl⟩
  have hs : s≤18 := hS s (by rw [hSshape]; exact List.mem_cons_self)
  have hT : bounded T := fun x hx => hS x (by rw [hSshape]; exact List.mem_cons_of_mem s hx)
  let v := exitCarry T.reverse 1
  have hv : v≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hSq : (s+v)/10=1 := by
    simpa only [hSshape,List.reverse_cons,exit_append,exitCarry,v] using hSr
  have hNcells : (s%10+(s+v)%10)::aligned T (s/10) 1=9::K := by
    simpa only [hSshape,aligned_cons,Nat.add_zero,v] using hNword'.symm.trans hN9
  have hNine : s%10+(s+v)%10=9 := (List.cons.inj hNcells).1
  have hKword : K=aligned T (s/10) 1 := (List.cons.inj hNcells).2.symm
  have hNeutral := (neutral_cell s 0 v hs (by decide) hv).mp
    (by simpa only [Nat.add_zero] using hNine)
  rw [hSq] at hNeutral
  have hsRows : s=9 ∨ s=14 := by
    rcases hNeutral with hHold|hMove
    · exact Or.inl hHold.1
    · exact Or.inr hMove.1
  have hv1 : v=1 := by
    rcases hsRows with hs9|hs14
    · omega
    · rw [hs14] at hNine
      have hm : (14+v)%10=4+v := by omega
      simp only [Nat.reduceMod,hm] at hNine
      omega
  have hTr : exitCarry T.reverse 1=1 := hv1
  refine ⟨S,T,N,K,H,I,W1,hS,hT,hN,hK,hH,hR6,hSr,hSf,hStateS,
    hJ14,hNword',hNr,hN9,hKr,hGword,rfl,hHr,hHhi,rfl,hIr,hP9,hW9,hWtail,hTr,?_⟩
  rcases hsRows with hs9|hs14
  · have hS9 : S=9::T := by simpa only [hs9] using hSshape
    have hTf : exitCarry T 0=1 := by
      simpa only [hS9,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
    have hStateT : Terminal16State T 4 := by
      simpa only [Nat.reduceSub] using
        (terminal16_normal_step T 5 9 (by simpa only [hS9] using hStateS)
          (by decide) (by decide))
    exact Or.inl ⟨hS9,hTf,hStateT,
      by simpa only [hs9,Nat.reduceDiv] using hKword⟩
  · have hS14 : S=14::T := by simpa only [hs14] using hSshape
    have hTf : exitCarry T 1=1 := by
      simpa only [hS14,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
    have hStateT : Terminal16State T 9 := by
      simpa only [Nat.reduceSub] using
        (terminal16_normal_step T 5 14 (by simpa only [hS14] using hStateS)
          (by decide) (by decide))
    exact Or.inr ⟨hS14,hTf,hStateT,
      by simpa only [hs14,Nat.reduceDiv] using hKword⟩

#print axioms reverse_zero_aligned_reverse_zero_head_bound
#print axioms high_four_late_suffix_sources
end PhaseTwentyTwentyFourSixTenZeroThreeFifteenHighFour
end UniformCapLeftTailDynamics
