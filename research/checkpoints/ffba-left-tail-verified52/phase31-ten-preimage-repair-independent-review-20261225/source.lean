import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenFollowing

/-! Pull the retained phase33 head10 suffix through the SAME full phase32
map. All source words, actual carry scans and terminal16 remain explicit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyTwoPrefix
open PhaseThirtyThreeTenFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyOneTenPreimage

def phase32AfterSecond (K : List Nat) (u s : Nat) : List Nat :=
  List.zipWith (·+·) (digits K ((u+s)/10)++[8+exitCarry K ((u+s)/10)])
    (((u+exitCarry K.reverse 0)%10)::(digits K.reverse 0).reverse)

abbrev TenPreimageRows (s n c u q : Nat) : Prop :=
  (n=1+10*s ∧ c=1 ∧ u=3 ∧ q=0) ∨
    (n=6+10*s ∧ c=0 ∧ u=12 ∧ q=1)

private theorem scalar_ten_preimage
    (s n c u r q b : Nat)
    (hs : s≤1) (hn : n≤18) (hc : c≤1) (hu18 : u≤18) (hr : r≤1) (hq1 : q≤1)
    (hport : (n+c)/10=s)
    (hu : u=n%10+(n+c)%10)
    (hq : q=(u+r)/10)
    (hbform : b=(u+s)%10+(6-s+q))
    (hb : b=4 ∨ b=9) :
    b=9 ∧ TenPreimageRows s n c u q := by
  have hb9 : b=9 := by
    rcases hb with h4|h9
    · omega
    · exact h9
  have hus : (u=3 ∧ q=0) ∨ (u=12 ∧ q=1) := by
    by_cases hsmall : u<9
    · have hq0 : q=0 := by
        rw [hq]
        exact Nat.div_eq_of_lt (by omega)
      have hm : (u+s)%10=u+s := Nat.mod_eq_of_lt (by omega)
      rw [hm,hq0] at hbform
      exact Or.inl ⟨by omega,hq0⟩
    · by_cases h9 : u=9
      · rcases (show s=0 ∨ s=1 by omega) with hs0|hs1
        · simp only [h9,hs0,Nat.add_zero,Nat.reduceMod,Nat.sub_zero] at hbform
          omega
        · simp only [h9,hs1,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hbform
          omega
      · have hu10 : 10≤u := by omega
        have hqeq : q=1 := by omega
        have hm : (u+s)%10=u+s-10 := by omega
        rw [hm,hqeq] at hbform
        exact Or.inr ⟨by omega,hqeq⟩
  have hlinear : (s=0 ∧ u=2*n+c) ∨
      (s=1 ∧ 10≤n ∧ u=2*n+c-20) := by
    rcases (show s=0 ∨ s=1 by omega) with hs0|hs1
    · have hnc : n+c<10 := by omega
      have hm0 : n%10=n := Nat.mod_eq_of_lt (by omega)
      have hm1 : (n+c)%10=n+c := Nat.mod_eq_of_lt hnc
      rw [hm0,hm1] at hu
      exact Or.inl ⟨hs0,by omega⟩
    · have hnc : 10≤n+c := by omega
      by_cases hn9 : n=9
      · have hc1 : c=1 := by omega
        have hu9 : u=9 := by
          simpa only [hn9,hc1,Nat.reduceAdd,Nat.reduceMod] using hu
        rcases hus with ⟨h3,_⟩|⟨h12,_⟩ <;> omega
      · have hn10 : 10≤n := by omega
        have hm0 : n%10=n-10 := by omega
        have hm1 : (n+c)%10=n+c-10 := by omega
        rw [hm0,hm1] at hu
        exact Or.inr ⟨hs1,hn10,by omega⟩
  refine ⟨hb9,?_⟩
  rcases hus with ⟨hu3,hq0⟩|⟨hu12,hqeq⟩
  · have hp : n=1+10*s ∧ c=1 := by
      rcases hlinear with ⟨hs0,he⟩|⟨hs1,hn10,he⟩ <;> omega
    exact Or.inl ⟨hp.1,hp.2,hu3,hq0⟩
  · have hp : n=6+10*s ∧ c=0 := by
      rcases hlinear with ⟨hs0,he⟩|⟨hs1,hn10,he⟩ <;> omega
    exact Or.inr ⟨hp.1,hp.2,hu12,hqeq⟩

abbrev TenPreimageWords (A U S : List Nat) (s b : Nat) : Prop :=
  b=9 ∧ ∃ n T u K,
    A=(3+4*s)::n::T ∧ bounded T ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned T (n/10) 0 ∧
    bounded K ∧ U=(6+9*s)::u::K ∧
    exitCarry (n::T).reverse 0=s ∧
    phase32AfterSecond K u s=S++[16] ∧ S.length=T.length ∧
    TenPreimageRows s n (exitCarry T.reverse 0) u (exitCarry (u::K).reverse 0)

/-- The two first input coefficients and every suffix are selected from
the same full input word. The terminal16 equation excludes short inputs. -/
theorem phase32_ten_four_nine_pullback
    (A U S : List Nat) (s b : Nat)
    (hA : bounded A) (hU : bounded U) (hs : s≤1)
    (hhead : A.headD 0=3+4*s)
    (hAr : exitCarry A.tail.reverse 0=s)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned A 0 0)
    (hmap : phase32Prefix U=(10::b::S)++[16])
    (hb : b=4 ∨ b=9) : TenPreimageWords A U S s b := by
  have hUlen : U.length=A.length := by
    rw [hUword]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hplen : (phase32Prefix U).length=U.length+1 := by
    simp [phase32Prefix,digits_length]
  have hAlen : A.length=S.length+2 := by
    have he := congrArg List.length hmap
    rw [hplen,hUlen] at he
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  cases A with
  | nil =>
    simp only [List.length_nil] at hAlen
    omega
  | cons a V =>
    have ha : a=3+4*s := by simpa only [List.headD_cons] using hhead
    subst a
    cases V with
    | nil =>
      simp only [List.length_cons,List.length_nil] at hAlen
      omega
    | cons n T =>
      have hn : n≤18 := hA n (List.mem_cons_of_mem (3+4*s) List.mem_cons_self)
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem (3+4*s) (List.mem_cons_of_mem n hx))
      let c := exitCarry T.reverse 0
      have hc : c≤1 := exit_bound T.reverse 0 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
      have hTr : exitCarry (n::T).reverse 0=s := by
        simpa only [List.tail_cons] using hAr
      have hport : (n+c)/10=s := by
        simpa only [List.reverse_cons,exit_append,exitCarry,c] using hTr
      let u := n%10+(n+c)%10
      let K := N152CarrySeparation.NeutralRunInverse.aligned T (n/10) 0
      have had : (3+4*s)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm0 : (3+4*s)%10=3+4*s := Nat.mod_eq_of_lt (by omega)
      have hm1 : (3+4*s+s)%10=3+4*s+s := Nat.mod_eq_of_lt (by omega)
      have hfront : (3+4*s)%10+(3+4*s+s)%10=6+9*s := by
        rw [hm0,hm1]
        omega
      have hUf : U=(6+9*s)::u::K := by
        rw [hUword,aligned_cons,aligned_cons]
        simp only [Nat.add_zero,hTr,hfront,had,u,c,K]
      have hu18 : u≤18 := by
        apply hU u
        rw [hUf]
        exact List.mem_cons_of_mem (6+9*s) List.mem_cons_self
      have hK : bounded K := by
        intro x hx
        apply hU x
        rw [hUf]
        exact List.mem_cons_of_mem (6+9*s) (List.mem_cons_of_mem u hx)
      let r := exitCarry K.reverse 0
      have hr : r≤1 := exit_bound K.reverse 0 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
      let q := exitCarry (u::K).reverse 0
      have hq1 : q≤1 := exit_bound (u::K).reverse 0 (by decide) (by
        intro x hx
        apply hU x
        rw [hUf]
        exact List.mem_cons_of_mem (6+9*s) (List.mem_reverse.mp hx))
      have hqeq : q=(u+r)/10 := by
        simp only [q,List.reverse_cons,exit_append,exitCarry,r]
      have hwdiv : (6+9*s+1)/10=s := by
        rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> decide
      have hwmod : (6+9*s+1)%10=7-s := by
        rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> decide
      have hwrev : (6+9*s+q)/10=s := by
        rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> omega
      have hwmodrev : (6+9*s+q)%10=6-s+q := by
        rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> omega
      have hfirst : (7-s)+(3+s)=10 := by omega
      have hlo : digits ((6+9*s)::u::K) 1=
          (7-s)::((u+s)%10)::digits K ((u+s)/10) := by
        simp only [digits,hwdiv,hwmod]
      have helo : exitCarry ((6+9*s)::u::K) 1=exitCarry K ((u+s)/10) := by
        simp only [exitCarry,hwdiv]
      have hwhole : exitCarry ((6+9*s)::u::K).reverse 0=s := by
        rw [List.reverse_cons,exit_append]
        change (6+9*s+q)/10=s
        exact hwrev
      have hhi : (digits ((6+9*s)::u::K).reverse 0).reverse=
          (6-s+q)::((u+r)%10)::(digits K.reverse 0).reverse := by
        have hw := ffba_twelve_nine_nine_reverse_digits_cons (6+9*s) (u::K) 0
        have hu' := ffba_twelve_nine_nine_reverse_digits_cons u K 0
        rw [hu'] at hw
        change (digits ((6+9*s)::u::K).reverse 0).reverse=
          (6+9*s+q)%10::((u+r)%10)::(digits K.reverse 0).reverse at hw
        rw [hwmodrev] at hw
        exact hw
      let v := (u+s)%10+(6-s+q)
      let R := phase32AfterSecond K u s
      have hf : phase32Prefix ((6+9*s)::u::K)=10::v::R := by
        simp only [phase32Prefix,hlo,helo,hhi,hwhole,hfirst,
          List.cons_append,List.zipWith_cons_cons,R,phase32AfterSecond,r,v]
      have hcut : 10::v::R=10::b::(S++[16]) := by
        rw [hUf] at hmap
        simpa only [List.cons_append] using hf.symm.trans hmap
      have heq : v=b ∧ R=S++[16] := List.cons.inj (List.cons.inj hcut).2
      have hsc := scalar_ten_preimage s n c u r q b hs hn hc hu18 hr hq1
        hport rfl hqeq (by exact heq.1.symm) hb
      have hlen : S.length=T.length := by
        simp only [List.length_cons] at hAlen
        omega
      exact ⟨hsc.1,n,T,u,K,rfl,hT,rfl,hK,hUf,hTr,heq.2,hlen,hsc.2⟩

abbrev TenTracePreimage (Q : Nat → List Nat) : Prop :=
  ∃ s n T u K S,
    s=exitCarry (Q 31).tail.reverse 0 ∧ s≤1 ∧
    Q 31=(3+4*s)::n::T ∧ bounded T ∧ T≠[] ∧
    K=N152CarrySeparation.NeutralRunInverse.aligned T (n/10) 0 ∧
    bounded K ∧ Q 32=(6+9*s)::u::K ∧
    exitCarry (n::T).reverse 0=s ∧
    Q 33=10::9::S ∧ bounded S ∧ S≠[] ∧ exitCarry S.reverse 1=0 ∧
    phase32AfterSecond K u s=S++[16] ∧ S.length=T.length ∧
    TenPreimageRows s n (exitCarry T.reverse 0) u (exitCarry (u::K).reverse 0)

/-- Preserve the complete downstream following trace while pulling its
actual phase33 word through phase32. The witnesses are the same words. -/
theorem phase31_trace_phase33_ten_preimage
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q)
    (h10 : (Q 33).headD 0=10) :
    TenFollowingTrace Q ∧ (Q 33).tail.headD 0=9 ∧ TenTracePreimage Q := by
  have hfollow := phase31_trace_phase33_ten_following Q htrace h10
  have hfollowSaved := hfollow
  obtain ⟨b,S,L,W,hQ33,hS,hSne,hb,hSr,_⟩ := hfollow
  have hheads := (phase31_thirty_eight_head_states Q htrace).1
  have hfirst := phase31_thirty_eight_first_head_states Q htrace hheads
  let s := exitCarry (Q 31).tail.reverse 0
  have hstate : ((Q 31).headD 0=3 ∧ s=0) ∨
      ((Q 31).headD 0=7 ∧ s=1) := by
    have hs := hfirst.2
    rw [h10] at hs
    simpa [PhaseThirtyOneHeadState,s] using hs
  have hs : s≤1 := by
    rcases hstate with ⟨_,h0⟩|⟨_,h1⟩ <;> omega
  have hhead : (Q 31).headD 0=3+4*s := by
    rcases hstate with ⟨ha,h0⟩|⟨ha,h1⟩ <;> omega
  obtain ⟨h31,_,_,hrow32,h32,hm32,_⟩ := htrace
  have hmap : phase32Prefix (Q 32)=(10::b::S)++[16] := by
    simpa only [hQ33] using hm32
  obtain ⟨hb9,n,T,u,K,hAword,hT,hKdef,hK,hUword,hc31,hcut,hlen,hrows⟩ :=
    phase32_ten_four_nine_pullback (Q 31) (Q 32) S s b h31 h32 hs hhead
      rfl hrow32 hmap hb
  have hQ33' : Q 33=10::9::S := by simpa only [hb9] using hQ33
  have hTne : T≠[] := by
    intro hnil
    have hz : S.length=0 := by simpa only [hnil,List.length_nil] using hlen
    exact hSne (List.length_eq_zero_iff.mp hz)
  refine ⟨hfollowSaved,?_,s,n,T,u,K,S,rfl,hs,hAword,hT,hTne,hKdef,hK,
    hUword,hc31,hQ33',hS,hSne,hSr,hcut,hlen,hrows⟩
  simpa only [hQ33',List.tail_cons,List.headD_cons]

/-- The original returning trace is unchanged. The new second-cell
identity and upstream actual-carry rows are appended to its full suffix. -/
theorem returning_phase33_ten_preimage
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h10 : (Q 33).headD 0=10) :
    PhaseThirtyOneThirtyEightTrace Q ∧ TenFollowingTrace Q ∧
      (Q 33).tail.headD 0=9 ∧ TenTracePreimage Q := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  exact ⟨htrace,phase31_trace_phase33_ten_preimage Q htrace h10⟩

#print axioms phase32_ten_four_nine_pullback
#print axioms phase31_trace_phase33_ten_preimage
#print axioms returning_phase33_ten_preimage
end PhaseThirtyOneTenPreimage
end UniformCapLeftTailDynamics
