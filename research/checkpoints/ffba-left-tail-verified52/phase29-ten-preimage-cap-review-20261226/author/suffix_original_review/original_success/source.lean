import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenCarryRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineTenInterior

/-! Retain the actual phase31 tail after the same phase29 head and second
cell. Its reverse carry is the one used by the accepted phase33 state. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyEightPrefix PhaseTwentySevenNineNineSecond
open PhaseTwentyThreeSeventeenLate PhaseTwentyThreeSeventeenCarryRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyThreeSeventeenSuffix

def phase30AfterSecond (M : List Nat) (s : Nat) : List Nat :=
  List.zipWith (·+·) (digits M 1++[2+exitCarry M 1])
    (((s+exitCarry M.reverse 0)%10)::(digits M.reverse 0).reverse)

def phase30AfterThird (L : List Nat) (m : Nat) : List Nat :=
  List.zipWith (·+·) (digits L ((m+1)/10)++[2+exitCarry L ((m+1)/10)])
    (((m+exitCarry L.reverse 0)%10)::(digits L.reverse 0).reverse)

abbrev TwoHeadSourceRows (b e m n r : Nat) : Prop :=
  (b=3 ∧ e=1 ∧ m=7 ∧ n=9 ∧ r=1) ∨
  (b=4 ∧ e=0 ∧ m=8 ∧ n=10) ∨
  (b=8 ∧ e=0 ∧ m=16 ∧ n=9 ∧ r=1) ∨
  (b=8 ∧ e=1 ∧ m=17 ∧ n=10) ∨
  (b=9 ∧ e=0 ∧ m=18 ∧ n=11)

private theorem two_head_source_scalar
    (b e m d n r : Nat)
    (he : e≤1) (hbe : b+e<10) (hm : m=2*b+e) (hm18 : m≤18)
    (hd : d≤1) (hr : r≤1)
    (hn : n=(m+1)%10+1+(m+d)/10) (hout : (n+r)/10=1) :
    TwoHeadSourceRows b e m n r ∧
      (m+1)/10=(m+d)/10 := by
  have hn9 : 9≤n := by omega
  have hms : m=7 ∨ m=8 ∨ m=16 ∨ m=17 ∨ m=18 := by
    by_cases hsmall : m≤8
    · have hmod : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
      have hdiv : (m+d)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hmod,hdiv] at hn
      omega
    · by_cases hnine : m=9
      · have hdiv : (m+d)/10=0 ∨ (m+d)/10=1 := by omega
        have hmod : (m+1)%10=0 := by simp only [hnine,Nat.reduceAdd,Nat.reduceMod]
        rw [hmod] at hn
        rcases hdiv with h0|h1 <;> omega
      · have hlarge : 10≤m := by omega
        have hmod : (m+1)%10=m-9 := by omega
        have hdiv : (m+d)/10=1 := by omega
        rw [hmod,hdiv] at hn
        omega
  rcases hms with hm7|hm8|hm16|hm17|hm18'
  · have hdiv : (m+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hn' : n=9 := by
      rw [hdiv,hm7] at hn
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hn
    have hb : b=3 := by omega
    have he1 : e=1 := by omega
    have hr1 : r=1 := by omega
    refine ⟨Or.inl ⟨hb,he1,hm7,hn',hr1⟩,?_⟩
    rw [hdiv,hm7]
  · have hdiv : (m+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hn' : n=10 := by
      rw [hdiv,hm8] at hn
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hn
    have hb : b=4 := by omega
    have he0 : e=0 := by omega
    refine ⟨Or.inr (Or.inl ⟨hb,he0,hm8,hn'⟩),?_⟩
    rw [hdiv,hm8]
  · have hdiv : (m+d)/10=1 := by omega
    have hn' : n=9 := by
      rw [hdiv,hm16] at hn
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hn
    have hb : b=8 := by omega
    have he0 : e=0 := by omega
    have hr1 : r=1 := by omega
    refine ⟨Or.inr (Or.inr (Or.inl ⟨hb,he0,hm16,hn',hr1⟩)),?_⟩
    rw [hdiv,hm16]
  · have hdiv : (m+d)/10=1 := by omega
    have hn' : n=10 := by
      rw [hdiv,hm17] at hn
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hn
    have hb : b=8 := by omega
    have he1 : e=1 := by omega
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨hb,he1,hm17,hn'⟩))),?_⟩
    rw [hdiv,hm17]
  · have hdiv : (m+d)/10=1 := by omega
    have hn' : n=11 := by
      rw [hdiv,hm18'] at hn
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hn
    have hb : b=9 := by omega
    have he0 : e=0 := by omega
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hb,he0,hm18',hn'⟩))),?_⟩
    rw [hdiv,hm18']

abbrev TwoHeadSuffix (V M N : List Nat) : Prop :=
  ∃ (b m n : Nat) (Y L S : List Nat),
    V=b::Y ∧ M=m::L ∧ N=n::S ∧
    bounded Y ∧ bounded L ∧ bounded S ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1 ∧
    S=phase30AfterThird L m ∧
    TwoHeadSourceRows b (exitCarry Y.reverse 1) m n (exitCarry S.reverse 0) ∧
    (m+1)/10=(m+exitCarry L.reverse 0)/10

/-- The output carry is the reverse carry of the entire retained N.
The five alternatives keep the actual suffix carries and both full words. -/
theorem phase30_two_head_source_suffix
    (V M N : List Nat)
    (hV : bounded V) (hM : bounded M) (hN : bounded N)
    (hrV : exitCarry V.reverse 1=0)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned V 0 1)
    (hNword : N=phase30AfterSecond M 11)
    (hrN : exitCarry N.reverse 0=1) :
    TwoHeadSuffix V M N ∧
      (V.headD 0=3 ∨ V.headD 0=4 ∨ V.headD 0=8 ∨ V.headD 0=9) := by
  cases V with
  | nil =>
    change (1:Nat)=0 at hrV
    omega
  | cons b Y =>
    have hY : bounded Y := by
      intro x hx
      exact hV x (List.mem_cons_of_mem b hx)
    let e := exitCarry Y.reverse 1
    have he : e≤1 := exit_bound Y.reverse 1 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hzero : (b+e)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,e] using hrV
    have hbe : b+e<10 := by omega
    have hb : b<10 := by omega
    have hbm : b%10=b := Nat.mod_eq_of_lt hb
    have hbd : b/10=0 := Nat.div_eq_of_lt hb
    have hbem : (b+e)%10=b+e := Nat.mod_eq_of_lt hbe
    let m := 2*b+e
    let L := N152CarrySeparation.NeutralRunInverse.aligned Y 0 1
    have hMform : M=m::L := by
      have hadd : b+(b+e)=2*b+e := by omega
      rw [hMword,aligned_cons]
      simp only [e,hbm,hbd,hbem,hadd,m,L,Nat.add_zero]
    have hm18 : m≤18 := by
      apply hM m
      rw [hMform]
      exact List.mem_cons_self
    have hL : bounded L := by
      intro x hx
      apply hM x
      rw [hMform]
      exact List.mem_cons_of_mem m hx
    let d := exitCarry L.reverse 0
    have hd : d≤1 := exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hMq : exitCarry (m::L).reverse 0=(m+d)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,d]
    have hq : (m+d)/10≤1 := by omega
    have hpad : (11+(m+d)/10)%10=1+(m+d)/10 := by omega
    let n := (m+1)%10+1+(m+d)/10
    let S := phase30AfterThird L m
    have hNform : N=n::S := by
      have hhi := ffba_twelve_nine_nine_reverse_digits_cons m L 0
      rw [hNword,hMform]
      unfold phase30AfterSecond
      rw [hMq,hpad,hhi]
      simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
        Nat.add_zero,Nat.add_assoc,n,S,phase30AfterThird,d]
    have hS : bounded S := by
      intro x hx
      apply hN x
      rw [hNform]
      exact List.mem_cons_of_mem n hx
    let r := exitCarry S.reverse 0
    have hr : r≤1 := exit_bound S.reverse 0 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    have hout : (n+r)/10=1 := by
      rw [hNform] at hrN
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hrN
    have hs := two_head_source_scalar b e m d n r
      he hbe rfl hm18 hd hr rfl hout
    have hhead : b=3 ∨ b=4 ∨ b=8 ∨ b=9 := by
      rcases hs.1 with ⟨hb,_,_,_,_⟩|⟨hb,_,_,_⟩|⟨hb,_,_,_,_⟩|
        ⟨hb,_,_,_⟩|⟨hb,_,_,_⟩
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr hb))
    refine ⟨⟨b,m,n,Y,L,S,rfl,hMform,hNform,hY,hL,hS,rfl,rfl,?_,?_⟩,?_⟩
    · exact hs.1
    · exact hs.2
    · simpa only [List.headD_cons] using hhead

/-- Peel the first two actual source cells. The trailing coefficient
2+exitCarry M 1 and the entire reverse digit word remain in N. -/
theorem phase30_ten_second_tail_factor
    (V D Z : List Nat) (v : Nat)
    (hV : bounded V) (hD : bounded D) (hZ : bounded Z)
    (hv5 : 5≤v) (hv8 : v≤8)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned (10::v::V) 0 1)
    (hmap : phase30Prefix D=6::Z) :
    let c := exitCarry V.reverse 1
    let s := 2*v+1+c
    let M := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
    let N := phase30AfterSecond M s
    D=0::s::M ∧ Z=(s-9)::N ∧ bounded M ∧ bounded N ∧
      N.length=V.length+1 ∧ N≠[] := by
  let c := exitCarry V.reverse 1
  let s := 2*v+1+c
  let M := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
  let N := phase30AfterSecond M s
  have hc : c≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hvc : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hwhole : exitCarry (v::V).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hvc
  have hvlm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
  have hvrm : (v+c)%10=v+c := Nat.mod_eq_of_lt (by omega)
  have hvq : (v+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hDform : D=0::s::M := by
    have hadd : (v+1)+(v+c)=2*v+1+c := by omega
    rw [hDword,aligned_cons,aligned_cons]
    simp only [hwhole,c,hvlm,hvrm,hvq,hadd,s,M,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hs11 : 11≤s := by dsimp only [s]; omega
  have hs18 : s≤18 := by dsimp only [s]; omega
  have hM : bounded M := by
    intro x hx
    apply hD x
    rw [hDform]
    exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem s hx)
  let q := exitCarry M.reverse 0
  have hq : q≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hsr : exitCarry (s::M).reverse 0=(s+q)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,q]
  have hsdiv : (s+q)/10=1 := by omega
  have hslowdiv : s/10=1 := by omega
  have hsmod : s%10=s-10 := by omega
  have hstep : s-10+1=s-9 := by omega
  have hDr : exitCarry (0::s::M).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (s::M).reverse 0)/10=0
    rw [hsr,hsdiv]
  have hlo : digits (0::s::M) 1=1::(s-10)::digits M 1 := by
    change 1::(s%10)::digits M (s/10)=1::(s-10)::digits M 1
    rw [hsmod,hslowdiv]
  have helo : exitCarry (0::s::M) 1=exitCarry M 1 := by
    change exitCarry M (s/10)=exitCarry M 1
    rw [hslowdiv]
  have hhi : (digits (0::s::M).reverse 0).reverse=
      1::((s+q)%10)::(digits M.reverse 0).reverse := by
    have h0 := ffba_twelve_nine_nine_reverse_digits_cons 0 (s::M) 0
    have hs := ffba_twelve_nine_nine_reverse_digits_cons s M 0
    rw [hs,hsr,hsdiv] at h0
    simpa only [Nat.zero_add,Nat.reduceMod,q] using h0
  have hf : phase30Prefix (0::s::M)=6::((s-9)::N) := by
    simp only [phase30Prefix,hlo,helo,hhi,hDr,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,hstep,
      N,phase30AfterSecond,q]
  have hcut : 6::((s-9)::N)=6::Z := by
    rw [hDform] at hmap
    exact hf.symm.trans hmap
  have hZform : Z=(s-9)::N := (congrArg (fun L : List Nat => L.tail) hcut).symm
  have hN : bounded N := by
    intro x hx
    apply hZ x
    rw [hZform]
    exact List.mem_cons_of_mem (s-9) hx
  have hlen : N.length=V.length+1 := by
    simp [N,phase30AfterSecond,M,N152CarrySeparation.NeutralRunInverse.aligned,
      digits_length]
  have hne : N≠[] := by
    intro hz
    rw [hz] at hlen
    simp only [List.length_nil] at hlen
    omega
  exact ⟨hDform,hZform,hM,hN,hlen,hne⟩

abbrev Phase31SecondTailTrace (Q : Nat → List Nat) : Prop :=
  ∃ (v : Nat) (V M N : List Nat),
    Q 29=10::v::V ∧ bounded V ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned V 0 1 ∧ bounded M ∧
    Q 30=0::(2*v+1+exitCarry V.reverse 1)::M ∧
    N=phase30AfterSecond M (2*v+1+exitCarry V.reverse 1) ∧ bounded N ∧
    Q 31=(2*v+1+exitCarry V.reverse 1-9)::N ∧
    (Q 31).tail=N ∧ N.length=V.length+1 ∧ N≠[] ∧
    PhaseThirtyOneHeadState ((Q 31).headD 0) (exitCarry N.reverse 0)
      ((Q 33).headD 0) ∧
    ((exitCarry (Q 23).tail.tail.reverse 1=1 ∧ exitCarry V.reverse 1=0) →
      v=5 ∧ (Q 31).headD 0=2 ∧ (Q 33).headD 0=9 ∧
      exitCarry N.reverse 0=1 ∧ TwoHeadSuffix V M N ∧
      (V.headD 0=3 ∨ V.headD 0=4 ∨ V.headD 0=8 ∨ V.headD 0=9))

private theorem same_trace_suffix
    (Q : Nat → List Nat)
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (hZ : bounded (Q 31))
    (hstates : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0))
    (hcells : SeventeenLateCells Q)
    (hcor : CorrelatedLateCells Q) :
    Phase31SecondTailTrace Q := by
  obtain ⟨_,_,h29head,_,_,_,h29set,_,_⟩ := hcells
  obtain ⟨_,_,_,_,_,_,_,hA,hDform,_,_,hD,hmap,_,_⟩ := h27
  cases hQ29 : Q 29 with
  | nil =>
    have hh : (0:Nat)=10 := by simpa only [hQ29,List.headD_nil] using h29head
    omega
  | cons a T =>
    have ha : a=10 := by simpa only [hQ29,List.headD_cons] using h29head
    subst a
    cases T with
    | nil =>
      have hh : (0:Nat)=5 ∨ (0:Nat)=7 ∨ (0:Nat)=8 := by
        simpa only [hQ29,List.tail_cons,List.headD_nil] using h29set
      rcases hh with hh|hh|hh <;> omega
    | cons v V =>
      have hv : v=5 ∨ v=7 ∨ v=8 := by
        simpa only [hQ29,List.tail_cons,List.headD_cons] using h29set
      have hv5 : 5≤v := by rcases hv with hv|hv|hv <;> omega
      have hv8 : v≤8 := by rcases hv with hv|hv|hv <;> omega
      have hV : bounded V := by
        intro x hx
        apply hA x
        rw [hQ29]
        exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem v hx)
      let c := exitCarry V.reverse 1
      let s := 2*v+1+c
      let M := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
      let N := phase30AfterSecond M s
      have hDactual : Q 30=N152CarrySeparation.NeutralRunInverse.aligned
          (10::v::V) 0 1 := by
        simpa only [hQ29] using hDform
      obtain ⟨hDword,hZword,hM,hN,hlen,hne⟩ :=
        phase30_ten_second_tail_factor V (Q 30) (Q 31) v
          hV hD hZ hv5 hv8 hDactual hmap
      have htail : (Q 31).tail=N := congrArg (fun L : List Nat => L.tail) hZword
      have hstateN : PhaseThirtyOneHeadState ((Q 31).headD 0)
          (exitCarry N.reverse 0) ((Q 33).headD 0) := by
        simpa only [htail] using hstates
      have hbranch :
          (exitCarry (Q 23).tail.tail.reverse 1=1 ∧ c=0) →
          v=5 ∧ (Q 31).headD 0=2 ∧ (Q 33).headD 0=9 ∧
          exitCarry N.reverse 0=1 ∧ TwoHeadSuffix V M N ∧
          (V.headD 0=3 ∨ V.headD 0=4 ∨ V.headD 0=8 ∨ V.headD 0=9) := by
        intro hguards
        have hrow : SeventeenCarryRows (exitCarry (Q 23).tail.tail.reverse 1)
            (exitCarry (Q 27).tail.tail.reverse 1) v c ((Q 31).headD 0) := by
          simpa only [hQ29,List.tail_cons,List.headD_cons,c] using hcor.1
        have hvhead : v=5 ∧ (Q 31).headD 0=2 := by
          rcases hrow with ⟨hk0,_,_,_,_⟩|⟨hk0,_,_,_,_⟩|
            ⟨_,_,hv,_,hhead⟩|⟨_,_,_,hc1,_⟩
          · omega
          · omega
          · exact ⟨hv,hhead⟩
          · omega
        have hpair : exitCarry N.reverse 0=1 ∧ (Q 33).headD 0=9 := by
          have hstateTwo := hstateN
          rw [hvhead.2] at hstateTwo
          simpa [PhaseThirtyOneHeadState] using hstateTwo
        have hs11 : s=11 := by
          dsimp only [s]
          rw [hvhead.1,hguards.2]
        have hN11 : N=phase30AfterSecond M 11 := by
          change phase30AfterSecond M s=phase30AfterSecond M 11
          rw [hs11]
        have hsuf := phase30_two_head_source_suffix V M N
          hV hM hN hguards.2 rfl hN11 hpair.1
        exact ⟨hvhead.1,hvhead.2,hpair.2,hpair.1,hsuf.1,hsuf.2⟩
      exact ⟨v,V,M,N,hQ29,hV,rfl,hM,hDword,rfl,hN,hZword,
        htail,hlen,hne,hstateN,hbranch⟩

/-- Retain every same-B field from the verified four-row theorem.
The terminal/interior trace and the new front residual concern that same Q. -/
theorem returning_nine_nine_seventeen_suffix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (V B J : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hBword : B=12::9::9::17::J) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      B=12::9::9::17::J ∧ (Q 23).tail.headD 0=3 ∧
      ∃ s R, Q 21=7::14::15::s::R ∧ bounded R ∧ 9≤s ∧
        exitCarry (s::R).reverse 1=1 ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        ((Q 29).tail.headD 0≠4 ∧ (Q 29).tail.headD 0≠9 ∧
          MiddleSupport ((Q 27).tail.headD 0)
            (exitCarry (Q 27).tail.tail.reverse 1) ∧
          LatePorts ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
            ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1)) ∧
        SeventeenLateCells Q ∧
        CorrelatedLateCells Q ∧
        PhaseThirtyOneThirtyEightTrace Q ∧
        PhaseTwentyNineTenInteriorTrace Q ∧
        Phase31SecondTailTrace Q := by
  obtain ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,
      h27,hports,hcells,hcor⟩ :=
    PhaseTwentyThreeSeventeenCarryRows.returning_nine_nine_seventeen_carry_rows
      Q h P hrow12 V B J htrace hlater hBword
  have h29head : (Q 29).headD 0=10 := hcells.2.2.1
  obtain ⟨_,h31,hstates,hinterior⟩ :=
    returning_phase29_ten_head_terminal_interior Q h h29head
  have hsuffix := same_trace_suffix Q h27 h31.1 hstates hcells hcor
  exact ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,
    h27,hports,hcells,hcor,h31,hinterior,hsuffix⟩

#print axioms phase30_two_head_source_suffix
#print axioms phase30_ten_second_tail_factor
#print axioms returning_nine_nine_seventeen_suffix
end PhaseTwentyThreeSeventeenSuffix
end UniformCapLeftTailDynamics
