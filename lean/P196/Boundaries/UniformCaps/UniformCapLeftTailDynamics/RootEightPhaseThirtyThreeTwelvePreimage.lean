import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveSources

/-! Pull the three actual head12 source rows through the complete phase32
word. Both quotient inlets and the same terminal16 suffix are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyTwoPrefix
open PhaseThirtyThreeTwelveSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelvePreimage

def phase32AfterSecond (L : List Nat) (u l : Nat) : List Nat :=
  List.zipWith (·+·) (digits L l++[8+exitCarry L l])
    (((u+exitCarry L.reverse 0)%10)::(digits L.reverse 0).reverse)

abbrev PreimageRows (c x d u q b : Nat) : Prop :=
  (x=10*c ∧ d=1 ∧ u=1 ∧ q=0 ∧ b=9) ∨
  (x=1+10*c ∧ d=0 ∧ u=2 ∧ q=0 ∧ b=10) ∨
  (x=3+10*c ∧ d=0 ∧ u=6 ∧ q=0 ∧ b=14) ∨
  (x=5+10*c ∧ d=0 ∧ u=10 ∧ q=1 ∧ b=9) ∨
  (x=5+10*c ∧ d=1 ∧ u=11 ∧ q=1 ∧ b=10) ∨
  (x=7+10*c ∧ d=1 ∧ u=15 ∧ q=1 ∧ b=14)

private theorem twelve_preimage_scalar
    (c x d u r q b : Nat) (hc : c≤1) (hx : x≤18)
    (hd : d≤1) (hu18 : u≤18) (hr : r≤1)
    (hxc : (x+d)/10=c)
    (hu : u=x%10+(x+d)%10)
    (hq : q=(u+r)/10)
    (hb : b=9 ∨ b=10 ∨ b=14)
    (hsecond : b=(u+c)%10+(8+9*c+q)%10) :
    x/10=c ∧ (u+c)/10=q ∧ PreimageRows c x d u q b := by
  have hq1 : q≤1 := by omega
  have hc01 : c=0 ∨ c=1 := by omega
  have hnotneutral : ¬(x=9 ∧ d=1) := by
    rintro ⟨hx9,hd1⟩
    have hc1 : c=1 := by
      simpa only [hx9,hd1,Nat.reduceAdd,Nat.reduceDiv] using hxc.symm
    have hu9 : u=9 := by
      simpa only [hx9,hd1,Nat.reduceAdd,Nat.reduceMod] using hu
    have htop : (17+q)%10=7+q := by omega
    rw [hc1,hu9] at hsecond
    simp only [Nat.mul_zero,Nat.mul_one,Nat.reduceAdd,Nat.reduceMod,
      Nat.zero_add,htop] at hsecond
    rcases hb with hb9|hb10|hb14 <;> omega
  have hxdiv : x/10=c := by omega
  have hmx : x%10+10*c=x := by omega
  have hmxd : (x+d)%10+10*c=x+d := by omega
  have hlin : u+20*c=2*x+d := by omega
  have htop : (8+9*c+q)%10=8+q-c := by
    rcases hc01 with hc0|hc1 <;> omega
  have hune9 : u≠9 := by
    intro hu9
    rcases hc01 with hc0|hc1
    · rw [hu9,hc0] at hsecond
      simp only [Nat.mul_zero,Nat.mul_one,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at hsecond
      have htop0 : (8+q)%10=8+q := by omega
      rw [htop0] at hsecond
      rcases hb with hb9|hb10|hb14 <;> omega
    · rw [hu9,hc1] at hsecond
      simp only [Nat.mul_zero,Nat.mul_one,Nat.reduceAdd,Nat.reduceMod,
        Nat.zero_add] at hsecond
      have htop1 : (17+q)%10=7+q := by omega
      rw [htop1] at hsecond
      rcases hb with hb9|hb10|hb14 <;> omega
  have hulow : (u+c)/10=q := by omega
  refine ⟨hxdiv,hulow,?_⟩
  rw [htop] at hsecond
  by_cases hsmall : u<10
  · have hu8 : u≤8 := by omega
    have hq0 : q=0 := by omega
    have hm : (u+c)%10=u+c := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hsecond
    have hbu : b=u+8 := by omega
    rcases hb with hb9|hb10|hb14
    · have hx0 : x=10*c := by omega
      have hd1 : d=1 := by omega
      have hu1 : u=1 := by omega
      exact Or.inl ⟨hx0,hd1,hu1,hq0,hb9⟩
    · have hx1 : x=1+10*c := by omega
      have hd0 : d=0 := by omega
      have hu2 : u=2 := by omega
      exact Or.inr (Or.inl ⟨hx1,hd0,hu2,hq0,hb10⟩)
    · have hx3 : x=3+10*c := by omega
      have hd0 : d=0 := by omega
      have hu6 : u=6 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hx3,hd0,hu6,hq0,hb14⟩))
  · have hqEq : q=1 := by omega
    have hm : (u+c)%10=u+c-10 := by omega
    rw [hm] at hsecond
    have hbu : b=u-1 := by omega
    rcases hb with hb9|hb10|hb14
    · have hx5 : x=5+10*c := by omega
      have hd0 : d=0 := by omega
      have hu10 : u=10 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx5,hd0,hu10,hqEq,hb9⟩)))
    · have hx5 : x=5+10*c := by omega
      have hd1 : d=1 := by omega
      have hu11 : u=11 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hx5,hd1,hu11,hqEq,hb10⟩))))
    · have hx7 : x=7+10*c := by omega
      have hd1 : d=1 := by omega
      have hu15 : u=15 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hx7,hd1,hu15,hqEq,hb14⟩))))

private theorem phase32_twelve_two_cell_factor
    (c u : Nat) (L : List Nat) (hc : c≤1) (hR : bounded (u::L)) :
    phase32Prefix ((8+9*c)::u::L)=
      12::((u+c)%10+(8+9*c+exitCarry (u::L).reverse 0)%10)::
        phase32AfterSecond L u ((u+c)/10) := by
  have hq : exitCarry (u::L).reverse 0≤1 :=
    exit_bound (u::L).reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hlo : (8+9*c+1)/10=c := by omega
  have hrd : (8+9*c+exitCarry (u::L).reverse 0)/10=c := by omega
  have hreverse : exitCarry ((8+9*c)::u::L).reverse 0=c := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hrd
  have hfirst : (8+9*c+1)%10+(3+c)=12 := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with rfl|rfl <;> decide
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons (8+9*c) (u::L) 0
  have hhiu := ffba_twelve_nine_nine_reverse_digits_cons u L 0
  rw [hhiu] at hhi
  unfold phase32Prefix
  rw [hreverse,hhi]
  simp only [digits,exitCarry,hlo,hfirst,phase32AfterSecond,
    List.cons_append,List.zipWith_cons_cons]

abbrev TwelvePreimageTail
    (a c : Nat) (T U : List Nat) (b : Nat) (K : List Nat) : Prop :=
  let _ := a;
  ∃ x S u L,
    T=x::S ∧ bounded S ∧ S≠[] ∧
    x/10=c ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned S c 0 ∧
    bounded L ∧ L≠[] ∧ U=(8+9*c)::u::L ∧
    exitCarry S c=0 ∧
    PreimageRows c x (exitCarry S.reverse 0) u
      (exitCarry (u::L).reverse 0) b ∧
    (u+c)/10=exitCarry (u::L).reverse 0 ∧
    phase32AfterSecond L u (exitCarry (u::L).reverse 0)=K++[16] ∧
    S.length=K.length ∧ L.length=K.length

/-- The complete terminal16 map retains the same output suffix K.
No empty source tail is discarded before the length equation is used. -/
theorem phase32_twelve_second_sources
    (a c b : Nat) (T U K : List Nat)
    (hac : (a=4 ∧ c=0) ∨ (a=8 ∧ c=1))
    (hT : bounded T) (hU : bounded U)
    (hTf : exitCarry T 0=0) (hTr : exitCarry T.reverse 0=c)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned (a::T) 0 0)
    (hmap : phase32Prefix U=(12::b::K)++[16])
    (hb : b=9 ∨ b=10 ∨ b=14) (hKne : K≠[]) :
    TwelvePreimageTail a c T U b K := by
  have hc : c≤1 := by rcases hac with ⟨_,hc0⟩|⟨_,hc1⟩ <;> omega
  have hmaplen : (phase32Prefix U).length=U.length+1 := by
    simp [phase32Prefix,digits_length]
  cases T with
  | nil =>
    have hUlen : U.length=1 := by
      have hh := congrArg List.length hUword
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using hh
    have hh := congrArg List.length hmap
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  | cons x S =>
    have hx : x≤18 := hT x List.mem_cons_self
    have hS : bounded S := by
      intro y hy
      exact hT y (List.mem_cons_of_mem x hy)
    let d := exitCarry S.reverse 0
    have hd : d≤1 := exit_bound S.reverse 0 (by decide)
      (fun y hy => hS y (List.mem_reverse.mp hy))
    have hxc : (x+d)/10=c := by
      simpa only [List.reverse_cons,exit_append,exitCarry,d] using hTr
    let u := x%10+(x+d)%10
    let L := N152CarrySeparation.NeutralRunInverse.aligned S (x/10) 0
    have hadiv : a/10=0 := by
      rcases hac with ⟨ha,_⟩|⟨ha,_⟩ <;> omega
    have hatop : a%10+(a+c)%10=8+9*c := by
      rcases hac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have hUform : U=(8+9*c)::u::L := by
      simpa only [aligned_cons,Nat.add_zero,hTr,hadiv,hatop,u,d,L] using hUword
    have hR : bounded (u::L) := by
      intro y hy
      apply hU y
      rw [hUform]
      exact List.mem_cons_of_mem (8+9*c) hy
    have hL : bounded L := by
      intro y hy
      exact hR y (List.mem_cons_of_mem u hy)
    have hu18 : u≤18 := hR u List.mem_cons_self
    let r := exitCarry L.reverse 0
    have hr : r≤1 := exit_bound L.reverse 0 (by decide)
      (fun y hy => hL y (List.mem_reverse.mp hy))
    let q := exitCarry (u::L).reverse 0
    have hq : q=(u+r)/10 := by
      simp only [q,r,List.reverse_cons,exit_append,exitCarry]
    have hcut :
        12::((u+c)%10+(8+9*c+q)%10)::
          phase32AfterSecond L u ((u+c)/10)=(12::b::K)++[16] := by
      have hh := hmap
      rw [hUform] at hh
      exact (phase32_twelve_two_cell_factor c u L hc hR).symm.trans hh
    have htailcut :
        ((u+c)%10+(8+9*c+q)%10)::phase32AfterSecond L u ((u+c)/10)=
          (b::K)++[16] := by
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hcut
    have heq : (u+c)%10+(8+9*c+q)%10=b ∧
        phase32AfterSecond L u ((u+c)/10)=K++[16] := by
      simpa only [List.cons_append,List.cons.injEq] using htailcut
    obtain ⟨hxdiv,hulow,hrows⟩ :=
      twelve_preimage_scalar c x d u r q b hc hx hd hu18 hr
        hxc rfl hq hb heq.1.symm
    have hLword : L=N152CarrySeparation.NeutralRunInverse.aligned S c 0 := by
      dsimp only [L]
      rw [hxdiv]
    have hSf : exitCarry S c=0 := by
      simpa only [exitCarry,Nat.add_zero,hxdiv] using hTf
    have hfull : phase32AfterSecond L u q=K++[16] := by
      simpa only [hulow] using heq.2
    have hreslen : (phase32AfterSecond L u q).length=L.length+1 := by
      simp [phase32AfterSecond,digits_length]
    have hLlen : L.length=S.length := by
      simp [L,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    have hSK : S.length=K.length := by
      have hh := congrArg List.length hfull
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    have hLK : L.length=K.length := by omega
    have hSne : S≠[] := by
      intro hnil
      have hz : K.length=0 := by simpa only [hnil,List.length_nil] using hSK.symm
      exact hKne (List.length_eq_zero_iff.mp hz)
    have hLne : L≠[] := by
      intro hnil
      have hz : K.length=0 := by simpa only [hnil,List.length_nil] using hLK.symm
      exact hKne (List.length_eq_zero_iff.mp hz)
    exact ⟨x,S,u,L,rfl,hS,hSne,hxdiv,hLword,hL,hLne,hUform,hSf,
      hrows,hulow,hfull,hSK,hLK⟩

/-- The old head12 witness is retained verbatim before the new preimage
witness. Its b and K are taken from that very same T, not selected again. -/
abbrev Phase33TwelvePreimageTrace (Q : Nat → List Nat) : Prop :=
  ∃ T, Q 33=12::T ∧ bounded T ∧ exitCarry T.reverse 1=1 ∧
    exitCarry T 1=1 ∧ TwelveSuffixSources T (Q 34) (Q 35) (Q 36) (Q 37) ∧
    ∃ b K, T=b::K ∧ bounded K ∧ K≠[] ∧
      ∃ a c R, Q 31=a::R ∧ c=exitCarry R.reverse 0 ∧
        ((a=4 ∧ c=0) ∨ (a=8 ∧ c=1)) ∧
        TwelvePreimageTail a c R (Q 32) b K

theorem phase31_trace_phase33_twelve_preimage
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q)
    (h12 : (Q 33).headD 0=12) : Phase33TwelvePreimageTrace Q := by
  obtain ⟨T,hQ33,hT,hTr,hTf,hfull⟩ :=
    phase31_trace_phase33_twelve_sources Q htrace h12
  have hprior := hfull
  obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,_,_,_,_,_,_,hrows,_⟩ := hfull
  have hb : b=9 ∨ b=10 ∨ b=14 := by
    rcases hrows with ⟨hb,_,_,_,_⟩|⟨hb,_,_,_,_⟩|⟨hb,_,_,_,_⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)
  have hheads := (phase31_thirty_eight_head_states Q htrace).1
  have hfirst := phase31_thirty_eight_first_head_states Q htrace hheads
  have haState :
      ((Q 31).headD 0=4 ∧ exitCarry (Q 31).tail.reverse 0=0) ∨
      ((Q 31).headD 0=8 ∧ exitCarry (Q 31).tail.reverse 0=1) := by
    have hh := hfirst.2
    rw [h12] at hh
    simpa [PhaseThirtyOneHeadState] using hh
  obtain ⟨h31,hf31,_,hrow32,h32,hm32,_⟩ := htrace
  cases hQ31 : Q 31 with
  | nil => exact False.elim (hfirst.1 hQ31)
  | cons a R =>
    have hR : bounded R := by
      intro x hx
      apply h31 x
      rw [hQ31]
      exact List.mem_cons_of_mem a hx
    let c := exitCarry R.reverse 0
    have hac : (a=4 ∧ c=0) ∨ (a=8 ∧ c=1) := by
      simpa only [hQ31,List.headD_cons,List.tail_cons,c] using haState
    have hadiv : a/10=0 := by
      rcases hac with ⟨ha,_⟩|⟨ha,_⟩ <;> omega
    have hRf : exitCarry R 0=0 := by
      simpa only [hQ31,exitCarry,Nat.add_zero,hadiv] using hf31
    have hUword :
        Q 32=N152CarrySeparation.NeutralRunInverse.aligned (a::R) 0 0 := by
      simpa only [hQ31] using hrow32
    have hmap : phase32Prefix (Q 32)=(12::b::K)++[16] := by
      simpa only [hQ33,hTb] using hm32
    have hp := phase32_twelve_second_sources a c b R (Q 32) K
      hac hR h32 hRf rfl hUword hmap hb hKne
    exact ⟨T,hQ33,hT,hTr,hTf,hprior,b,K,hTb,hK,hKne,
      a,c,R,hQ31,rfl,hac,hp⟩

theorem returning_phase33_twelve_preimage
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h12 : (Q 33).headD 0=12) :
    PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelvePreimageTrace Q := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  exact ⟨htrace,phase31_trace_phase33_twelve_preimage Q htrace h12⟩

#print axioms phase32_twelve_second_sources
#print axioms phase31_trace_phase33_twelve_preimage
#print axioms returning_phase33_twelve_preimage
end PhaseThirtyThreeTwelvePreimage
end UniformCapLeftTailDynamics
