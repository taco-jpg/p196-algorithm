import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenLateHeadSources

/-! In the SAME source15 / image11 row, the actual late reverse port
removes the reflected-one source13 alternative. The remaining source17
alternative is the established terminal16 excess contradiction.
All original maps and exact following words are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoSeventeenEighteenFifteenThirteenSources

private theorem fifteen_following_scalar
    (e q n k o v j d g z : Nat)
    (he : e≤17) (hq : q≤1) (hn : n≤1) (hk : k≤1) (ho : o≤1) (hv : v≤1)
    (hSource : (e+q)/10=1)
    (hJ : j=(e+1)%10+(e+q)%10)
    (hD : d=(j+1)%10+1+(j+n)/10)
    (hDr : (d+k)/10=1)
    (hG : g=d%10+(d+k)%10)
    (hZ : z=g%10+4+(g+o)/10)
    (hZr : (z+v)/10=1) :
    (e=13 ∧ q=0 ∧ d=9 ∧ k=1 ∧ j=7 ∧ g=9) ∨
    (e=17 ∧ q=1 ∧ d=9 ∧ k=1 ∧ j=16 ∧ g=9) := by
  have helo : 9≤e := by omega
  by_cases he9 : e=9
  · have hq1 : q=1 := by omega
    have hj0 : j=0 := by
      simpa only [he9,hq1,Nat.reduceAdd,Nat.reduceMod] using hJ
    have hqn : n/10=0 := Nat.div_eq_of_lt (by omega)
    have hd2 : d=2 := by
      simpa only [hj0,Nat.zero_add,hqn,Nat.reduceAdd,Nat.reduceMod] using hD
    omega
  · have he10 : 10≤e := by omega
    have hm1 : (e+1)%10=e-9 := by omega
    have hm2 : (e+q)%10=e+q-10 := by omega
    have hLinear : j+19=2*e+q := by
      rw [hm1,hm2] at hJ
      omega
    have hjlo : 1≤j := by omega
    have hjhi : j≤16 := by omega
    by_cases hj8 : j≤8
    · have hqn : (j+n)/10=0 := Nat.div_eq_of_lt (by omega)
      have hmod : (j+1)%10=j+1 := Nat.mod_eq_of_lt (by omega)
      have hd : d=j+2 := by rw [hqn,hmod] at hD; omega
      have hCases : j=7 ∨ j=8 := by omega
      rcases hCases with hj7|hj8
      · have he13 : e=13 := by omega
        have hq0 : q=0 := by omega
        have hd9 : d=9 := by omega
        have hk1 : k=1 := by omega
        have hg9 : g=9 := by
          simpa only [hd9,hk1,Nat.reduceAdd,Nat.reduceMod] using hG
        exact Or.inl ⟨he13,hq0,hd9,hk1,hj7,hg9⟩
      · have hd10 : d=10 := by omega
        have hmod : (10+k)%10=k := by omega
        have hgk : g=k := by
          simpa only [hd10,Nat.reduceMod,hmod,Nat.zero_add] using hG
        have hqg : (g+o)/10=0 := Nat.div_eq_of_lt (by omega)
        have hgm : g%10=g := Nat.mod_eq_of_lt (by omega)
        have hz : z=k+4 := by rw [hqg,hgm] at hZ; omega
        omega
    · by_cases hj9 : j=9
      · have hqn : (9+n)/10=n := by omega
        have hd : d=1+n := by
          simpa only [hj9,hqn,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hD
        omega
      · have hj10 : 10≤j := by omega
        have hqn : (j+n)/10=1 := by omega
        have hmod : (j+1)%10=j-9 := by omega
        have hd : d=j-7 := by rw [hqn,hmod] at hD; omega
        have hj16 : j=16 := by omega
        have he17 : e=17 := by omega
        have hq1 : q=1 := by omega
        have hd9 : d=9 := by omega
        have hk1 : k=1 := by omega
        have hg9 : g=9 := by
          simpa only [hd9,hk1,Nat.reduceAdd,Nat.reduceMod] using hG
        exact Or.inr ⟨he17,hq1,hd9,hk1,hj16,hg9⟩

theorem phase20_phase22_phase24_fifteen_following_thirteen_sources
    (E J D G Z : List Nat)
    (hE : bounded E) (hJ : bounded J) (hD : bounded D)
    (hG : bounded G) (hZ : bounded Z)
    (hEr : exitCarry E.reverse 1=1) (hState : Terminal16State E 7)
    (hJword : J=aligned E 1 1)
    (hDmap : D=paddedScan J 1 1 ((11+exitCarry J.reverse 1)%10) 4)
    (hDr : exitCarry D.reverse 1=1)
    (hGword : G=aligned D 0 1)
    (hZmap : Z++[4]=paddedScan G 0 0 ((4+exitCarry G.reverse 0)%10) 2)
    (hZr : exitCarry Z.reverse 0=1) :
    exitCarry E.reverse 1=1 ∧ Terminal16State E 7 ∧
    J=aligned E 1 1 ∧
    D=paddedScan J 1 1 ((11+exitCarry J.reverse 1)%10) 4 ∧
    exitCarry D.reverse 1=1 ∧ G=aligned D 0 1 ∧
    Z++[4]=paddedScan G 0 0 ((4+exitCarry G.reverse 0)%10) 2 ∧
    exitCarry Z.reverse 0=1 ∧
    ∃ C N K O V, bounded C ∧ bounded N ∧ bounded K ∧ bounded O ∧ bounded V ∧
      E=13::C ∧ exitCarry C.reverse 1=0 ∧ Terminal16State C 6 ∧
      J=7::N ∧ N=aligned C 1 1 ∧ D=9::K ∧ exitCarry K.reverse 1=1 ∧
      K=paddedScan N 0 1 (7+exitCarry N.reverse 1) 4 ∧
      G=9::O ∧ O=aligned K 0 1 ∧
      Z=(13+exitCarry O.reverse 0)::V ∧
      V++[4]=paddedScan O 0 0 ((9+exitCarry O.reverse 0)%10) 2 := by
  refine ⟨hEr,hState,hJword,hDmap,hDr,hGword,hZmap,hZr,?_⟩
  have hJrBound : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hGrBound : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hDpad : (11+exitCarry J.reverse 1)%10=1+exitCarry J.reverse 1 := by omega
  have hZpad : (4+exitCarry G.reverse 0)%10=4+exitCarry G.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hDnorm : D=paddedScan J 1 1 (1+exitCarry J.reverse 1) 4 := by
    simpa only [hDpad] using hDmap
  have hZnorm : Z++[4]=paddedScan G 0 0 (4+exitCarry G.reverse 0) 2 := by
    simpa only [hZpad] using hZmap
  cases E with
  | nil =>
    have hJnil : J=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hJword
    have hD7 : D=[7] := by
      simpa only [hJnil,paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hDnorm
    have hbad : (0:Nat)=1 := by
      simpa only [hD7,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hDr
    exact False.elim ((by decide : (0:Nat)≠1) hbad)
  | cons e C =>
    have hC : bounded C := fun x hx => hE x (List.mem_cons_of_mem e hx)
    let q := exitCarry C.reverse 1
    have hq : q≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hSource : (e+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hEr
    have hBounds := terminal16_head_bounds (e::C) 7 hState
    have he : e≤17 := by
      simp only [List.cons_append,List.headD_cons] at hBounds
      omega
    let j := (e+1)%10+(e+q)%10
    let N := aligned C ((e+1)/10) 1
    have hJshape : J=j::N := by
      simpa only [aligned_cons,j,N,q] using hJword
    have hN : bounded N := by
      intro x hx
      apply hJ x
      rw [hJshape]
      exact List.mem_cons_of_mem j hx
    let n := exitCarry N.reverse 1
    have hn : n≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    let d := (j+1)%10+1+(j+n)/10
    let K := paddedScan N ((j+1)/10) 1 ((j+n)%10) 4
    have hDshape : D=d::K := by
      simpa only [hJshape,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,d,K,n,Nat.add_assoc] using hDnorm
    have hK : bounded K := by
      intro x hx
      apply hD x
      rw [hDshape]
      exact List.mem_cons_of_mem d hx
    let k := exitCarry K.reverse 1
    have hk : k≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hDquot : (d+k)/10=1 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,k] using hDr
    let g := d%10+(d+k)%10
    let O := aligned K (d/10) 1
    have hGshape : G=g::O := by
      simpa only [hDshape,aligned_cons,Nat.add_zero,g,k,O] using hGword
    have hO : bounded O := by
      intro x hx
      apply hG x
      rw [hGshape]
      exact List.mem_cons_of_mem g hx
    let o := exitCarry O.reverse 0
    have ho : o≤1 := exit_bound O.reverse 0 (by decide)
      (fun x hx => hO x (List.mem_reverse.mp hx))
    have hZcells : Z++[4]=(g%10+4+(g+o)/10)::
        paddedScan O (g/10) 0 ((g+o)%10) 2 := by
      simpa only [hGshape,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,Nat.add_zero,o,Nat.add_assoc] using hZnorm
    cases Z with
    | nil =>
      have hbad : (0:Nat)=1 := by
        simpa only [List.reverse_nil,exitCarry] using hZr
      exact False.elim ((by decide : (0:Nat)≠1) hbad)
    | cons z V =>
      have hV : bounded V := fun x hx => hZ x (List.mem_cons_of_mem z hx)
      let v := exitCarry V.reverse 0
      have hv : v≤1 := exit_bound V.reverse 0 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
      have hZquot : (z+v)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,v] using hZr
      have hParts : z=g%10+4+(g+o)/10 ∧
          V++[4]=paddedScan O (g/10) 0 ((g+o)%10) 2 :=
        List.cons.inj (by simpa only [List.cons_append] using hZcells)
      have hRows := fifteen_following_scalar e q n k o v j d g z he hq hn hk ho hv
        hSource rfl rfl hDquot rfl hParts.1 hZquot
      have hSelected : e=13 ∧ q=0 ∧ d=9 ∧ k=1 ∧ j=7 ∧ g=9 := by
        rcases hRows with h13|h17
        · exact h13
        · have hExcess : Terminal16State ((7+10)::C) 7 := by
            simpa only [h17.1,Nat.reduceAdd] using hState
          exact False.elim (terminal16_excess_reverse_impossible C 7 hExcess hC h17.2.1)
      obtain ⟨he13,hq0,hd9,hk1,hj7,hg9⟩ := hSelected
      have hCstate : Terminal16State C 6 := by
        have hs : Terminal16State (13::C) 7 := by simpa only [he13] using hState
        have hh := terminal16_normal_step C 7 13 hs (by decide) (by decide)
        simpa only [Nat.reduceSub] using hh
      have hNword : N=aligned C 1 1 := by
        simp only [N,he13,Nat.reduceAdd,Nat.reduceDiv]
      have hmod7 : (7+n)%10=7+n := Nat.mod_eq_of_lt (by omega)
      have hKcut : K=paddedScan N 0 1 (7+exitCarry N.reverse 1) 4 := by
        simp only [K,hj7,Nat.reduceAdd,Nat.reduceDiv,hmod7,n]
      have hOword : O=aligned K 0 1 := by
        simp only [O,hd9,Nat.reduceDiv]
      have hdiv9 : (9+o)/10=o := by omega
      have hz : z=13+exitCarry O.reverse 0 := by
        simpa only [hg9,Nat.reduceMod,Nat.reduceAdd,hdiv9,o] using hParts.1
      have hVcut : V++[4]=paddedScan O 0 0 ((9+exitCarry O.reverse 0)%10) 2 := by
        simpa only [hg9,Nat.reduceDiv,o] using hParts.2
      exact ⟨C,N,K,O,V,hC,hN,hK,hO,hV,by simpa only [he13],hq0,hCstate,
        by simpa only [hj7] using hJshape,hNword,
        by simpa only [hd9] using hDshape,hk1,hKcut,
        by simpa only [hg9] using hGshape,hOword,
        by simpa only [hz],hVcut⟩

#print axioms fifteen_following_scalar
#print axioms phase20_phase22_phase24_fifteen_following_thirteen_sources
end PhaseTwentyTwoSeventeenEighteenFifteenThirteenSources
end UniformCapLeftTailDynamics
