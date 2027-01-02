import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveSources

/-! Complete terminal10 and terminal4 pullbacks for the same phase33 head12
suffixes. No downstream outlet is assumed and no carry is freely selected. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTwelveSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveTerminalSources

abbrev KTerminalSources (K L : List Nat) : Prop :=
  (∃ A, bounded A ∧ K=A++[12] ∧ exitCarry A 1=0 ∧
    L=aligned A 1 1++[5]) ∨
  (∃ A, bounded A ∧ K=A++[16] ∧ exitCarry A 1=1 ∧
    L=aligned A 1 1++[14])

abbrev JTerminalSources (J G : List Nat) : Prop :=
  (∃ A, bounded A ∧ J=A++[10] ∧ exitCarry A 0=1 ∧
    G=aligned A 0 1++[2]) ∨
  (∃ A, bounded A ∧ J=A++[15] ∧ exitCarry A 0=0 ∧
    G=aligned A 0 1++[11])

/-- This is a genuine isolated phase36 boundary control, not a returning
trace: the preceding complete phase34 equation is not asserted. -/
theorem phase36_raw_boundary_control :
    bounded [15] ∧ bounded [4] ∧
    exitCarry [15] 0=1 ∧ exitCarry [15].reverse 1=1 ∧
    aligned (5::[15]) 0 1=[11,11] ∧
    phase36AfterFourteen (aligned (5::[15]) 0 1)=(7::[4])++[4] ∧
    exitCarry [4].reverse 0=0 := by
  have h15 : bounded [15] := by
    intro x hx
    have heq : x=15 := List.mem_singleton.mp hx
    subst x
    decide
  have h4 : bounded [4] := by
    intro x hx
    have heq : x=4 := List.mem_singleton.mp hx
    subst x
    decide
  exact ⟨h15,h4,rfl,rfl,rfl,rfl,rfl⟩

private theorem split_last (A : List Nat) (hne : A≠[]) :
    ∃ P a, A=P++[a] := by
  cases hr : A.reverse with
  | nil =>
    have hz := congrArg List.reverse hr
    have hA : A=[] := by simpa only [List.reverse_reverse,List.reverse_nil] using hz
    exact False.elim (hne hA)
  | cons a R =>
    have hz := congrArg List.reverse hr
    exact ⟨R.reverse,a,by simpa only [List.reverse_reverse,List.reverse_cons] using hz⟩

private theorem full_zip_last (A : List Nat) (a lo hi p q : Nat) :
    (List.zipWith (·+·) (digits (A++[a]) lo++[q])
      (p::(digits (A++[a]).reverse hi).reverse)).getLastD 0 =
      q+(a+hi)%10 := by
  let H := (digits A.reverse ((a+hi)/10)).reverse
  have hh : (digits (A++[a]).reverse hi).reverse =
      H++[(a+hi)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,H]
  rw [hh]
  have hlen : (digits (A++[a]) lo).length=(p::H).length := by
    simp [H,digits_length]
  change (List.zipWith (·+·) (digits (A++[a]) lo++[q])
    ((p::H)++[(a+hi)%10])).getLastD 0=q+(a+hi)%10
  rw [List.zipWith_append hlen]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.getLastD_concat]

private theorem phase34_last_cell (A E : List Nat) (a : Nat)
    (hmap : phase34AfterFive (A++[a])=E++[10]) :
    4+exitCarry (A++[a]) 0+(a+1)%10=10 := by
  have hh := congrArg (fun X : List Nat => X.getLastD 0) hmap
  simpa only [phase34AfterFive,full_zip_last,List.getLastD_concat] using hh

private theorem phase36_last_cell (A E : List Nat) (a : Nat)
    (hmap : phase36AfterFourteen (A++[a])=E++[4]) :
    2+exitCarry (A++[a]) 1+a%10=4 := by
  have hh := congrArg (fun X : List Nat => X.getLastD 0) hmap
  simpa only [phase36AfterFourteen,full_zip_last,Nat.add_zero,
    List.getLastD_concat] using hh

private theorem aligned_last (A : List Nat) (a l : Nat) :
    aligned (A++[a]) l 1 =
      aligned A l ((a+1)/10)++[(a+exitCarry A l)%10+(a+1)%10] := by
  rw [aligned_append]
  rfl

private theorem terminal10_scalar (a q : Nat) (ha : a≤18) (hq : q≤1)
    (ht : 4+(a+q)/10+(a+1)%10=10) : a=5 ∨ a=14 := by
  by_cases hlo : a<9
  · have hd : (a+q)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at ht
    exact Or.inl (by omega)
  · by_cases h9 : a=9
    · have hb : (a+q)/10≤1 := by omega
      rw [h9] at ht
      simp only [Nat.reduceAdd,Nat.reduceMod] at ht
      omega
    · have hi : 10≤a := by omega
      have hd : (a+q)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      rw [hd,hm] at ht
      exact Or.inr (by omega)

private theorem terminal4_scalar (a q : Nat) (ha : a≤18) (hq : q≤1)
    (ht : 2+(a+q)/10+a%10=4) : a=2 ∨ a=11 := by
  by_cases hlo : a<10
  · have hm : a%10=a := Nat.mod_eq_of_lt hlo
    rw [hm] at ht
    have hsmall : a≤2 := by omega
    have hd : (a+q)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at ht
    exact Or.inl (by omega)
  · have hi : 10≤a := by omega
    have hd : (a+q)/10=1 := by omega
    have hm : a%10=a-10 := by omega
    rw [hd,hm] at ht
    exact Or.inr (by omega)

private theorem aligned_terminal_linear (a p : Nat) (ha : a≤18)
    (hp : p≤1) (hout : (a+p)/10=1) :
    (a=9 ∧ p=1 ∧ (a+p)%10+(a+1)%10=0) ∨
    (10≤a ∧ (a+p)%10+(a+1)%10=2*a+p-19) := by
  have h9 : 9≤a := by omega
  by_cases heq : a=9
  · have hp1 : p=1 := by omega
    refine Or.inl ⟨heq,hp1,?_⟩
    simp only [heq,hp1,Nat.reduceAdd,Nat.reduceMod]
  · have hi : 10≤a := by omega
    have hm0 : (a+p)%10=a+p-10 := by omega
    have hm1 : (a+1)%10=a-9 := by omega
    refine Or.inr ⟨hi,?_⟩
    rw [hm0,hm1]
    omega

/-- The literal terminal10 fixes the final coefficient of the same K,
together with the actual carry immediately before it and the complete L. -/
theorem phase34_terminal_sources (K L E : List Nat) (u : Nat)
    (hK : bounded K) (hKne : K≠[]) (hLword : L=aligned K 1 1)
    (hKf : exitCarry K 1=1) (hR : bounded (u::L))
    (hmap : phase34AfterFive (u::L)=E++[10]) :
    KTerminalSources K L := by
  obtain ⟨A,a,hKa⟩ := split_last K hKne
  have hA : bounded A := by
    intro x hx
    apply hK x
    rw [hKa]
    exact List.mem_append.mpr (Or.inl hx)
  have ha : a≤18 := by
    apply hK a
    rw [hKa]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let p := exitCarry A 1
  have hp : p≤1 := exit_bound A 1 (by decide) hA
  have hport : (a+p)/10=1 := by
    rw [hKa,exit_append] at hKf
    simpa only [exitCarry,p] using hKf
  let m := (a+p)%10+(a+1)%10
  let P := u::aligned A 1 ((a+1)/10)
  have hL : L=aligned A 1 ((a+1)/10)++[m] := by
    rw [hLword,hKa,aligned_last]
  have hRword : u::L=P++[m] := by
    rw [hL]
    rfl
  have hP : bounded P := by
    intro x hx
    apply hR x
    rw [hRword]
    exact List.mem_append.mpr (Or.inl hx)
  have hm : m≤18 := by
    apply hR m
    rw [hRword]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  have ht := exit_bound P 0 (by decide) hP
  have hcut : phase34AfterFive (P++[m])=E++[10] := by
    simpa only [hRword] using hmap
  have hlast := phase34_last_cell P E m hcut
  have hscalar : 4+(m+exitCarry P 0)/10+(m+1)%10=10 := by
    simpa only [exit_append,exitCarry] using hlast
  have hms := terminal10_scalar m (exitCarry P 0) hm ht hscalar
  have hlin := aligned_terminal_linear a p ha hp hport
  have hsource : (a=12 ∧ p=0) ∨ (a=16 ∧ p=1) := by
    change m=5 ∨ m=14 at hms
    rcases hlin with ⟨ha9,hp1,hm0⟩ | ⟨ha10,hmline⟩
    · change m=0 at hm0
      omega
    · change m=2*a+p-19 at hmline
      rcases hms with hm5 | hm14
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
  rcases hsource with ⟨ha12,hp0⟩ | ⟨ha16,hp1⟩
  · refine Or.inl ⟨A,hA,?_,hp0,?_⟩
    · simpa only [ha12] using hKa
    · simpa only [m,ha12,hp0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hL
  · refine Or.inr ⟨A,hA,?_,hp1,?_⟩
    · simpa only [ha16] using hKa
    · simpa only [m,ha16,hp1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hL

/-- The literal terminal4 uses the actual low inlet1 on the whole aligned
word. Its last cell restricts J without assuming a reverse carry on aligned J. -/
theorem phase36_terminal_sources (J V : List Nat) (s : Nat)
    (hJ : bounded J) (hJne : J≠[]) (hs : s=5 ∨ s=6)
    (hJf : exitCarry J 0=1) (hM : bounded (aligned (s::J) 0 1))
    (hmap : phase36AfterFourteen (aligned (s::J) 0 1)=V++[4]) :
    JTerminalSources J (aligned J 0 1) := by
  obtain ⟨A,a,hJa⟩ := split_last J hJne
  have hA : bounded A := by
    intro x hx
    apply hJ x
    rw [hJa]
    exact List.mem_append.mpr (Or.inl hx)
  have ha : a≤18 := by
    apply hJ a
    rw [hJa]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let p := exitCarry A 0
  have hp : p≤1 := exit_bound A 0 (by decide) hA
  have hport : (a+p)/10=1 := by
    rw [hJa,exit_append] at hJf
    simpa only [exitCarry,p] using hJf
  have hsdiv : s/10=0 := Nat.div_eq_of_lt (by rcases hs with h5 | h6 <;> omega)
  have hprefixcarry : exitCarry (s::A) 0=p := by
    simp only [exitCarry,Nat.add_zero,hsdiv,p]
  let m := (a+p)%10+(a+1)%10
  let P := aligned (s::A) 0 ((a+1)/10)
  have hsourceword : s::J=(s::A)++[a] := by rw [hJa]; rfl
  have hMword : aligned (s::J) 0 1=P++[m] := by
    rw [hsourceword,aligned_last,hprefixcarry]
  have hP : bounded P := by
    intro x hx
    apply hM x
    rw [hMword]
    exact List.mem_append.mpr (Or.inl hx)
  have hm : m≤18 := by
    apply hM m
    rw [hMword]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  have ht := exit_bound P 1 (by decide) hP
  have hcut : phase36AfterFourteen (P++[m])=V++[4] := by
    simpa only [hMword] using hmap
  have hlast := phase36_last_cell P V m hcut
  have hscalar : 2+(m+exitCarry P 1)/10+m%10=4 := by
    simpa only [exit_append,exitCarry] using hlast
  have hms := terminal4_scalar m (exitCarry P 1) hm ht hscalar
  have hlin := aligned_terminal_linear a p ha hp hport
  have hsource : (a=10 ∧ p=1) ∨ (a=15 ∧ p=0) := by
    change m=2 ∨ m=11 at hms
    rcases hlin with ⟨ha9,hp1,hm0⟩ | ⟨ha10,hmline⟩
    · change m=0 at hm0
      omega
    · change m=2*a+p-19 at hmline
      rcases hms with hm2 | hm11
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
  have hG : aligned J 0 1=aligned A 0 ((a+1)/10)++[m] := by
    rw [hJa,aligned_last]
  rcases hsource with ⟨ha10,hp1⟩ | ⟨ha15,hp0⟩
  · refine Or.inl ⟨A,hA,?_,hp1,?_⟩
    · simpa only [ha10] using hJa
    · simpa only [m,ha10,hp1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hG
  · refine Or.inr ⟨A,hA,?_,hp0,?_⟩
    · simpa only [ha15] using hJa
    · simpa only [m,ha15,hp0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hG

private theorem terminal_sources_min_length
    (K L J G : List Nat) (b c u s q : Nat)
    (hK : KTerminalSources K L) (hJ : JTerminalSources J G)
    (hrows : SourceRows b c u s q)
    (hmap : phase34AfterFive (u::L)=(s::J)++[10]) :
    2≤K.length := by
  have hJlast : J.getLastD 0=10 ∨ J.getLastD 0=15 := by
    rcases hJ with ⟨A,_,hword,_,_⟩ | ⟨A,_,hword,_,_⟩
    · exact Or.inl (by rw [hword,List.getLastD_concat])
    · exact Or.inr (by rw [hword,List.getLastD_concat])
  rcases hK with ⟨A,hA,hword,hcarry,hL⟩ | ⟨A,hA,hword,hcarry,hL⟩
  · have hAne : A≠[] := by
      intro hz
      have hbad : (1:Nat)=0 := by simpa only [hz,exitCarry] using hcarry
      omega
    have hlen : 1≤A.length := by
      have hpos := List.length_pos_iff.mpr hAne
      omega
    rw [hword,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  · by_cases hnil : A=[]
    · have hLsingle : L=[14] := by
        simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,
          List.zipWith_nil_left,List.nil_append] using hL
      rw [hLsingle] at hmap
      have hmiddle : J=[5] ∨ J=[6] := by
        rcases hrows with ⟨_,_,hu,hs,_⟩ | ⟨_,_,hu,hs,_⟩ | ⟨_,_,hu,hs,_⟩
        · have hg : phase34AfterFive (0::[14])=[5,5]++[10] := rfl
          rw [hu,hs] at hmap
          have hh := List.append_cancel_right (hg.symm.trans hmap)
          have ht := congrArg List.tail hh
          exact Or.inl (by simpa only [List.tail_cons] using ht.symm)
        · have hg : phase34AfterFive (1::[14])=[6,6]++[10] := rfl
          rw [hu,hs] at hmap
          have hh := List.append_cancel_right (hg.symm.trans hmap)
          have ht := congrArg List.tail hh
          exact Or.inr (by simpa only [List.tail_cons] using ht.symm)
        · have hg : phase34AfterFive (10::[14])=[6,6]++[10] := rfl
          rw [hu,hs] at hmap
          have hh := List.append_cancel_right (hg.symm.trans hmap)
          have ht := congrArg List.tail hh
          exact Or.inr (by simpa only [List.tail_cons] using ht.symm)
      rcases hmiddle with h5 | h6
      · rw [h5] at hJlast
        change (5:Nat)=10 ∨ 5=15 at hJlast
        omega
      · rw [h6] at hJlast
        change (6:Nat)=10 ∨ 6=15 at hJlast
        omega
    · have hlen : 1≤A.length := by
        have hpos := List.length_pos_iff.mpr hnil
        omega
      rw [hword,List.length_append]
      simp only [List.length_cons,List.length_nil]
      omega

abbrev TwelveTerminalSources (T D E U Z : List Nat) : Prop :=
  ∃ b K u L s J V,
    T=b::K ∧ bounded K ∧ K≠[] ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned K ((b+1)/10) 1 ∧
    bounded L ∧ D=5::u::L ∧ E=7::s::J ∧ bounded J ∧ J≠[] ∧
    SourceRows b (exitCarry K.reverse 1) u s (exitCarry (u::L).reverse 1) ∧
    exitCarry K 1=1 ∧ exitCarry J 0=1 ∧
    U=14::(2*s+exitCarry J.reverse 1)::
      N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    Z=8::V ∧ bounded V ∧ V≠[] ∧ V.tail≠[] ∧
    V.headD 0=2*s+exitCarry J.reverse 1-4 ∧
    6≤V.headD 0 ∧ V.headD 0≤9 ∧ exitCarry V.reverse 0=0 ∧
    (V.headD 0=9 → exitCarry V.tail.reverse 0=0) ∧
    phase34AfterFive (u::L)=(s::J)++[10] ∧
    phase36AfterFourteen
      (N152CarrySeparation.NeutralRunInverse.aligned (s::J) 0 1)=V++[4] ∧
    J.length=K.length ∧ V.tail.length=J.length ∧
    KTerminalSources K L ∧ JTerminalSources J (aligned J 0 1) ∧
    2≤K.length ∧ 2≤J.length

private theorem terminal_source_extension
    (T D E U Z : List Nat) (hD : bounded D) (hU : bounded U)
    (hsrc : TwelveSuffixSources T D E U Z) :
    TwelveTerminalSources T D E U Z := by
  obtain ⟨b,K,u,L,s,J,V,hTword,hK,hKne,hLword,hL,hDword,hEword,
    hJ,hJne,hrows,hKf,hJf,hUword,hZword,hV,hVne,hVtailne,hVhead,
    hVlo,hVhi,hVr,h9,hmap34,hmap36,hJK,hVJ⟩ := hsrc
  have hs56 : s=5 ∨ s=6 := by
    rcases hrows with ⟨_,_,_,hs,_⟩ | ⟨_,_,_,hs,_⟩ | ⟨_,_,_,hs,_⟩
    · exact Or.inl hs
    · exact Or.inr hs
    · exact Or.inr hs
  have hbdiv : (b+1)/10=1 := by
    rcases hrows with ⟨hb,_,_,_,_⟩ | ⟨hb,_,_,_,_⟩ | ⟨hb,_,_,_,_⟩
    · simp only [hb,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [hb,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [hb,Nat.reduceAdd,Nat.reduceDiv]
  have hL11 : L=aligned K 1 1 := by simpa only [hbdiv] using hLword
  have hR : bounded (u::L) := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem 5 hx
  have he : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hs10 : s<10 := by rcases hs56 with h5 | h6 <;> omega
  have hsdiv : s/10=0 := Nat.div_eq_of_lt hs10
  have hsmod : s%10=s := Nat.mod_eq_of_lt hs10
  have hsemod : (s+exitCarry J.reverse 1)%10=s+exitCarry J.reverse 1 :=
    Nat.mod_eq_of_lt (by rcases hs56 with h5 | h6 <;> omega)
  have hsum : s+(s+exitCarry J.reverse 1)=2*s+exitCarry J.reverse 1 := by omega
  have hMword : aligned (s::J) 0 1=
      (2*s+exitCarry J.reverse 1)::aligned J 0 1 := by
    simp only [aligned_cons,Nat.add_zero,hsmod,hsemod,hsdiv,hsum]
  have hUtop : U=14::aligned (s::J) 0 1 :=
    hUword.trans (congrArg (List.cons 14) hMword.symm)
  have hM : bounded (aligned (s::J) 0 1) := by
    intro x hx
    apply hU x
    rw [hUtop]
    exact List.mem_cons_of_mem 14 hx
  have hKt := phase34_terminal_sources K L (s::J) u hK hKne hL11 hKf hR hmap34
  have hJt := phase36_terminal_sources J V s hJ hJne hs56 hJf hM hmap36
  have hKlen := terminal_sources_min_length K L J (aligned J 0 1) b
    (exitCarry K.reverse 1) u s (exitCarry (u::L).reverse 1) hKt hJt hrows hmap34
  have hJlen : 2≤J.length := by omega
  exact ⟨b,K,u,L,s,J,V,hTword,hK,hKne,hLword,hL,hDword,hEword,
    hJ,hJne,hrows,hKf,hJf,hUword,hZword,hV,hVne,hVtailne,hVhead,
    hVlo,hVhi,hVr,h9,hmap34,hmap36,hJK,hVJ,hKt,hJt,hKlen,hJlen⟩

abbrev Phase33TwelveTerminalTrace (Q : Nat → List Nat) : Prop :=
  ∃ T, Q 33=12::T ∧ bounded T ∧ exitCarry T.reverse 1=1 ∧
    exitCarry T 1=1 ∧ TwelveTerminalSources T (Q 34) (Q 35) (Q 36) (Q 37)

/-- The entire accepted phase31--38 trace and phase33 source conclusion
remain present. Both new terminal pullbacks use the very same K/L and J. -/
theorem returning_phase33_twelve_terminal_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h12 : (Q 33).headD 0=12) :
    PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelveSourceTrace Q ∧
    Phase33TwelveTerminalTrace Q := by
  have hkeep := returning_phase33_twelve_sources Q h h12
  have htrace := hkeep.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h34,_,_,_,_,_,h36,_,_,_,_,_,_,_⟩ := htrace
  have hsource := hkeep.2
  obtain ⟨T,hQ33,hT,hTr,hTf,hsrc⟩ := hsource
  exact ⟨hkeep.1,hkeep.2,T,hQ33,hT,hTr,hTf,
    terminal_source_extension T (Q 34) (Q 35) (Q 36) (Q 37) h34 h36 hsrc⟩

#print axioms phase36_raw_boundary_control
#print axioms phase34_terminal_sources
#print axioms phase36_terminal_sources
#print axioms returning_phase33_twelve_terminal_sources
end PhaseThirtyThreeTwelveTerminalSources
end UniformCapLeftTailDynamics
