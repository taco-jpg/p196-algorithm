import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixReverseZero
import Lean.PrivateName

/-! The actual second6/reverse0 branch has a correlated leading chain.
All phase44/46/48/50/52 words and their original terminal coefficients
remain attached to the same physical Q. This source is uncompiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_six_zero_leading_phase52_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeFiveFollowing.phase52_nine_zero_factor))

namespace PhaseFortyThreeSevenSixZeroLeading

def SixZeroLeadingRows (k c d r t x v j z : Nat) : Prop :=
  (k=10 ∧ c=1 ∧ d=2 ∧ r=3 ∧ t=0 ∧ x=6 ∧ v=0 ∧ j=9 ∧ z=1) ∨
  (k=10 ∧ c=1 ∧ d=2 ∧ r=3 ∧ t=1 ∧ x=7 ∧ v=0 ∧ j=10) ∨
  (k=11 ∧ c=0 ∧ d=3 ∧ r=4 ∧ t=0 ∧ x=8 ∧ v=0 ∧ j=11) ∨
  (k=12 ∧ c=1 ∧ d=6 ∧ r=7 ∧ t=1 ∧ x=15 ∧ v=1 ∧ j=9 ∧ z=1) ∨
  (k=13 ∧ c=0 ∧ d=7 ∧ r=8 ∧ t=0 ∧ x=16 ∧ v=1 ∧ j=10) ∨
  (k=13 ∧ c=0 ∧ d=7 ∧ r=8 ∧ t=1 ∧ x=17 ∧ v=1 ∧ j=11) ∨
  (k=13 ∧ c=1 ∧ d=8 ∧ r=9 ∧ t=0 ∧ x=18 ∧ v=1 ∧ j=12)

def SixZeroPhase46Rows (p q a k : Nat) : Prop :=
  (p=2 ∧ q=1 ∧ a=5 ∧ k=10) ∨
  (p=3 ∧ q=0 ∧ a=6 ∧ k=11) ∨
  (p=3 ∧ q=1 ∧ a=7 ∧ k=12) ∨
  (p=4 ∧ q=0 ∧ a=8 ∧ k=13) ∨
  (p=7 ∧ q=0 ∧ a=14 ∧ k=10) ∨
  (p=7 ∧ q=1 ∧ a=15 ∧ k=11) ∨
  (p=8 ∧ q=0 ∧ a=16 ∧ k=12) ∨
  (p=8 ∧ q=1 ∧ a=17 ∧ k=13)

def sixZeroPhase46Inner (A : List Nat) : List Nat :=
  List.zipWith (·+·) (digits A 1++[4+exitCarry A 1])
    ((4+exitCarry A.reverse 1)::(digits A.reverse 1).reverse)

def sixZeroPhase48Inner (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    ((exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def sixZeroPhase50Inner (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E 1++[8+exitCarry E 1])
    ((2+exitCarry E.reverse 0)::(digits E.reverse 0).reverse)

private theorem leading_zero_scalar
    (k c d u e r t x f v j z : Nat)
    (hk : k≤14) (hc : c≤1) (hu : u≤1) (ht : t≤1)
    (hf : f≤1) (hz : z≤1)
    (hK : (k+c)/10=1)
    (hd : d=(k+1)%10+(k+c)%10)
    (he : e=(d+u)/10)
    (hr : r=(d+1)%10+e)
    (hR : (r+t)/10=0)
    (hx : x=r%10+(r+t)%10)
    (hv : v=(x+f)/10)
    (hj : j=(x+1)%10+2+v)
    (hJ : (j+z)/10=1) :
    e=0 ∧ SixZeroLeadingRows k c d r t x v j z := by
  have hkset : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by
    clear hd he hr hR hx hv hj hJ hu ht hf hz
    omega
  have hbits : (c=0 ∨ c=1) ∧ (u=0 ∨ u=1) ∧
      (t=0 ∨ t=1) ∧ (f=0 ∨ f=1) ∧ (z=0 ∨ z=1) := by
    clear hk hK hd he hr hR hx hv hj hJ hkset
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨hcset,huset,htset,hfset,hzset⟩ := hbits
  rcases hkset with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hcset with rfl | rfl
  all_goals cases hK
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hd
  all_goals subst d
  all_goals rcases huset with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv] at he
  all_goals subst e
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hr
  all_goals subst r
  all_goals rcases htset with rfl | rfl
  all_goals cases hR
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hx
  all_goals subst x
  all_goals rcases hfset with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv] at hv
  all_goals subst v
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hj
  all_goals subst j
  all_goals rcases hzset with rfl | rfl
  all_goals cases hJ
  all_goals unfold SixZeroLeadingRows
  all_goals decide

private theorem leading_row_bounds (k c d r t x v j z : Nat)
    (h : SixZeroLeadingRows k c d r t x v j z) :
    (k=10 ∨ k=11 ∨ k=12 ∨ k=13) ∧
      (j=9 ∨ j=10 ∨ j=11 ∨ j=12) := by
  rcases h with h | h | h | h | h | h | h
  all_goals constructor <;> omega

private theorem phase46_zero_scalar (p q a v e k : Nat)
    (hq : q≤1) (hv : v≤1)
    (hP : (p+q)/10=0)
    (ha : a=p%10+(p+q)%10)
    (he : e=(a+v)/10)
    (hk : k=(a+1)%10+4+e)
    (hset : k=10 ∨ k=11 ∨ k=12 ∨ k=13) :
    SixZeroPhase46Rows p q a k := by
  have hpset : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨
      p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by
    clear hq hv ha he hk hset
    omega
  have hbits : (q=0 ∨ q=1) ∧ (v=0 ∨ v=1) := by
    clear hP ha he hk hset hpset
    exact ⟨by omega,by omega⟩
  obtain ⟨hqset,hvset⟩ := hbits
  rcases hpset with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hqset with rfl | rfl
  all_goals cases hP
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at ha
  all_goals subst a
  all_goals rcases hvset with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv] at he
  all_goals subst e
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hk
  all_goals subst k
  all_goals rcases hset with hs | hs | hs | hs
  all_goals cases hs
  all_goals unfold SixZeroPhase46Rows
  all_goals decide

private theorem phase52_following_bounds (j z y s : Nat)
    (hj : j=9 ∨ j=10 ∨ j=11 ∨ j=12) (hz : z≤1)
    (hquot : (j+z)/10=1)
    (hy : y=j%10+(j+z)%10) (hs : s=(y+1)%10+9) :
    9≤s ∧ s≤15 := by
  have hzset : z=0 ∨ z=1 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  all_goals rcases hzset with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hy
  all_goals subst y
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hs
  all_goals constructor <;> omega

private theorem fixed_prefix_arithmetic (b e : Nat)
    (hb : b=10 ∨ b=12 ∨ b=14) (he : e≤1) :
    (b+e)/10=1 ∧ (b+e)%10=b-10+e := by
  rcases hb with rfl | rfl | rfl <;> constructor <;> omega

/-- The complete phase46 factor keeps its true low1/high1 inlets. -/
theorem phase46_fourteen_inner_factor
    (A : List Nat) (hA : bounded A) :
    sevenPhase46Residual (14::A) 1 0=14::sixZeroPhase46Inner A := by
  have he : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hbit := fixed_prefix_arithmetic 14 (exitCarry A.reverse 1)
    (Or.inr (Or.inr rfl)) he
  have hmod : (14+exitCarry A.reverse 1)%10=4+exitCarry A.reverse 1 := by
    simpa only [Nat.reduceSub] using hbit.2
  unfold sevenPhase46Residual sixZeroPhase46Inner
  rw [ffba_seven_six_zero_reverse_digits_cons 14 A 1]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hbit.1,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMul,
    Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- No outlet is chosen: the phase48 inner pad remains D.reverse0. -/
theorem phase48_ten_inner_factor
    (D : List Nat) (hD : bounded D) :
    sevenPhase48Residual (10::D) 14=6::sixZeroPhase48Inner D := by
  have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hbit := fixed_prefix_arithmetic 10 (exitCarry D.reverse 0)
    (Or.inl rfl) he
  have hmod : (10+exitCarry D.reverse 0)%10=exitCarry D.reverse 0 := by
    simpa only [Nat.reduceSub,Nat.zero_add] using hbit.2
  unfold sevenPhase48Residual sixZeroPhase48Inner
  rw [ffba_seven_six_zero_reverse_digits_cons 10 D 0]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hbit.1,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero]

/-- The phase50 terminal8+E.forward1 and reflected pad2+E.reverse0 stay. -/
theorem phase50_twelve_inner_factor
    (E : List Nat) (hE : bounded E) :
    phase50SevenResidual (12::E) 15=9::sixZeroPhase50Inner E := by
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hbit := fixed_prefix_arithmetic 12 (exitCarry E.reverse 0)
    (Or.inr (Or.inl rfl)) he
  have hmod : (12+exitCarry E.reverse 0)%10=2+exitCarry E.reverse 0 := by
    simpa only [Nat.reduceSub] using hbit.2
  unfold phase50SevenResidual sixZeroPhase50Inner
  rw [ffba_seven_six_zero_reverse_digits_cons 12 E 0]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hbit.1,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero]


/-- The seven rows use actual following outlets. The full phase50
terminal16 proves U nonempty; reverse-one outlet1 alone would not. -/
theorem six_zero_complete_leading
    (K D R X J : List Nat)
    (hK : bounded K) (hD : bounded D) (hR : bounded R)
    (hX : bounded X) (hJ : bounded J)
    (hKne : K≠[]) (hDne : D≠[]) (hRne : R≠[]) (hJne : J≠[])
    (hk14 : K.headD 0≤14) (hKr : exitCarry K.reverse 1=1)
    (hDdef : D=aligned K 1 1)
    (h48 : sevenPhase48Residual (10::D) 14=(6::R)++[4])
    (hRzero : exitCarry R.reverse 0=0)
    (hXdef : X=aligned (6::R) 0 0)
    (h50 : phase50SevenResidual X 15=J++[16])
    (hJhead : J.headD 0=9) (hJtail : exitCarry J.tail.reverse 1=1) :
    ∃ E U : List Nat,
      E=aligned R 0 0 ∧ X=12::E ∧ J=9::U ∧
      bounded E ∧ bounded U ∧ E≠[] ∧ U≠[] ∧ E.length=U.length ∧
      exitCarry U.reverse 1=1 ∧ exitCarry D.reverse 0=0 ∧
      sixZeroPhase48Inner D=R++[4] ∧
      sixZeroPhase50Inner E=U++[16] ∧
      SixZeroLeadingRows (K.headD 0) (exitCarry K.tail.reverse 1)
        (D.headD 0) (R.headD 0) (exitCarry R.tail.reverse 0)
        (E.headD 0) (exitCarry E.reverse 0)
        (U.headD 0) (exitCarry U.tail.reverse 1) := by
  let E := aligned R 0 0
  have hXword : X=12::E := by
    have hh := hXdef.trans (aligned_cons 6 R 0 0)
    simpa only [E,hRzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have hE : bounded E := by
    intro x hx
    apply hX x
    rw [hXword]
    exact List.mem_cons_of_mem 12 hx
  have hER : E.length=R.length := by
    simp only [E,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self]
  have hEne : E≠[] := by
    intro hn
    apply hRne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hER.symm
  obtain ⟨j,U,hJshape⟩ := List.exists_cons_of_ne_nil hJne
  have hj9 : j=9 := by simpa only [hJshape,List.headD_cons] using hJhead
  have hJword : J=9::U := by simpa only [hj9] using hJshape
  have hU : bounded U := by
    intro x hx
    apply hJ x
    rw [hJword]
    exact List.mem_cons_of_mem 9 hx
  have hUr : exitCarry U.reverse 1=1 := by
    simpa only [hJword,List.tail_cons] using hJtail
  have hcut48 : sixZeroPhase48Inner D=R++[4] := by
    have hh : 6::sixZeroPhase48Inner D=6::(R++[4]) := by
      simpa only [List.cons_append] using
        (phase48_ten_inner_factor D hD).symm.trans h48
    exact (List.cons.inj hh).2
  have hcut50 : sixZeroPhase50Inner E=U++[16] := by
    have hfull : phase50SevenResidual (12::E) 15=(9::U)++[16] := by
      simpa only [hXword,hJword] using h50
    have hh : 9::sixZeroPhase50Inner E=9::(U++[16]) := by
      simpa only [List.cons_append] using
        (phase50_twelve_inner_factor E hE).symm.trans hfull
    exact (List.cons.inj hh).2
  have hEU : E.length=U.length := by
    have hh : E.length+1=U.length+1 := by
      simpa only [sixZeroPhase50Inner,List.length_zipWith,List.length_append,
        List.length_cons,List.length_nil,digits_length,List.length_reverse,
        Nat.min_self,Nat.reduceAdd] using congrArg List.length hcut50
    exact Nat.add_right_cancel hh
  have hUne : U≠[] := by
    intro hn
    apply hEne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hEU
  have hc := ffba_seven_even_tail_bound K 1 hK (by decide)
  have hu := ffba_seven_even_tail_bound D 0 hD (by decide)
  have ht := ffba_seven_even_tail_bound R 0 hR (by decide)
  have hf := ffba_seven_even_tail_bound E 0 hE (by decide)
  have hz := ffba_seven_even_tail_bound U 1 hU (by decide)
  have hKquot : (K.headD 0+exitCarry K.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head K 1 hKne).symm.trans hKr
  have hDhead := ffba_seven_even_aligned_head K D 1 1 hKne hDdef
  have hDquot := ffba_seven_even_reverse_head D 0 hDne
  have hRhead : R.headD 0=(D.headD 0+1)%10+exitCarry D.reverse 0 := by
    have hh := ffba_seven_even_padded_head D R 1 0
      (exitCarry D.reverse 0) (2+exitCarry D 1) 4 hDne hRne hcut48
    exact hh.symm
  have hRquot : (R.headD 0+exitCarry R.tail.reverse 0)/10=0 :=
    (ffba_seven_even_reverse_head R 0 hRne).symm.trans hRzero
  have hEhead : E.headD 0=R.headD 0%10+
      (R.headD 0+exitCarry R.tail.reverse 0)%10 := by
    simpa only [Nat.add_zero] using
      (ffba_seven_even_aligned_head R E 0 0 hRne rfl)
  have hEquot := ffba_seven_even_reverse_head E 0 hEne
  have hUhead : U.headD 0=(E.headD 0+1)%10+2+exitCarry E.reverse 0 := by
    have hh := ffba_seven_even_padded_head E U 1 0
      (2+exitCarry E.reverse 0) (8+exitCarry E 1) 16 hEne hUne hcut50
    simpa only [Nat.add_assoc] using hh.symm
  have hUquot : (U.headD 0+exitCarry U.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head U 1 hUne).symm.trans hUr
  have hrows := leading_zero_scalar
    (K.headD 0) (exitCarry K.tail.reverse 1) (D.headD 0)
    (exitCarry D.tail.reverse 0) (exitCarry D.reverse 0)
    (R.headD 0) (exitCarry R.tail.reverse 0) (E.headD 0)
    (exitCarry E.tail.reverse 0) (exitCarry E.reverse 0)
    (U.headD 0) (exitCarry U.tail.reverse 1)
    hk14 hc hu ht hf hz hKquot hDhead hDquot hRhead hRquot
    hEhead hEquot hUhead hUquot
  exact ⟨E,U,rfl,hXword,hJword,hE,hU,hEne,hUne,hEU,hUr,
    hrows.1,hcut48,hcut50,hrows.2⟩

/-- Reuse the original aligned phase45 suffix and retain the entire
phase46 inner equation. The source-head possibilities are correlated
with the already-derived actual K head. -/
theorem phase46_zero_predecessor_rows
    (P A K : List Nat) (hP : bounded P) (hA : bounded A)
    (hPne : P≠[]) (hAne : A≠[])
    (hPr : exitCarry P.reverse 1=0) (hAdef : A=aligned P 0 1)
    (h46 : 14::K=sevenPhase46Residual (14::A) 1 0)
    (hKset : K.headD 0=10 ∨ K.headD 0=11 ∨
      K.headD 0=12 ∨ K.headD 0=13) :
    sixZeroPhase46Inner A=K ∧
      SixZeroPhase46Rows (P.headD 0) (exitCarry P.tail.reverse 1)
        (A.headD 0) (K.headD 0) := by
  have hcut : sixZeroPhase46Inner A=K := by
    have hh := h46.trans (phase46_fourteen_inner_factor A hA)
    exact (List.cons.inj hh).2.symm
  have hq := ffba_seven_even_tail_bound P 1 hP (by decide)
  have hv := ffba_seven_even_tail_bound A 1 hA (by decide)
  have hPquot : (P.headD 0+exitCarry P.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head P 1 hPne).symm.trans hPr
  have hAhead : A.headD 0=P.headD 0%10+
      (P.headD 0+exitCarry P.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using
      (ffba_seven_even_aligned_head P A 0 1 hPne hAdef)
  have hAquot := ffba_seven_even_reverse_head A 1 hAne
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have hKhead : K.headD 0=(A.headD 0+1)%10+4+exitCarry A.reverse 1 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simpa only [sixZeroPhase46Inner,hAshape,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh.symm
  exact ⟨hcut,phase46_zero_scalar (P.headD 0) (exitCarry P.tail.reverse 1)
    (A.headD 0) (exitCarry A.tail.reverse 1) (exitCarry A.reverse 1)
    (K.headD 0) hq hv hPquot hAhead hAquot hKhead hKset⟩

/-- The already-accepted phase52 factor and following-port theorem are
reused. The actual following target is nonempty by the complete map,
and its head is in9..15 on this correlated source chain. -/
theorem phase52_zero_following_head
    (U F T : List Nat) (hU : bounded U) (hF : bounded F) (hT : bounded T)
    (hUne : U≠[]) (hUr : exitCarry U.reverse 1=1)
    (hFdef : F=aligned U 0 1)
    (h52 : phase52FifteenResidual (9::F)=(5::T)++[10])
    (hUset : U.headD 0=9 ∨ U.headD 0=10 ∨
      U.headD 0=11 ∨ U.headD 0=12) :
    F≠[] ∧ T≠[] ∧ exitCarry F.reverse 1=0 ∧
      exitCarry T.reverse 1=1 ∧
      (List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
        (9::(digits F.reverse 1).reverse)=T++[10]) ∧
      F.headD 0=U.headD 0%10+(U.headD 0+exitCarry U.tail.reverse 1)%10 ∧
      T.headD 0=(F.headD 0+1)%10+9 ∧
      9≤T.headD 0 ∧ T.headD 0≤15 := by
  have hFU : F.length=U.length := by
    simp only [hFdef,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self]
  have hFne : F≠[] := by
    intro hn
    apply hUne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hFU.symm
  have hraw := phase52_nine_five_following F T hF hT h52
  have hcut : List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=T++[10] := by
    have hh := (ffba_six_zero_leading_phase52_factor F hraw.2.1).symm.trans h52
    exact (List.cons.inj hh).2
  have hFT : F.length=T.length := by
    have hh : F.length+1=T.length+1 := by
      simpa only [List.length_zipWith,List.length_append,List.length_cons,
        List.length_nil,digits_length,List.length_reverse,Nat.min_self,
        Nat.reduceAdd] using congrArg List.length hcut
    exact Nat.add_right_cancel hh
  have hTne : T≠[] := by
    intro hn
    apply hFne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hFT
  have hFhead : F.headD 0=U.headD 0%10+
      (U.headD 0+exitCarry U.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using
      (ffba_seven_even_aligned_head U F 0 1 hUne hFdef)
  have hThead : T.headD 0=(F.headD 0+1)%10+9 :=
    (ffba_seven_even_padded_head F T 1 1 9
      (4+exitCarry F 1) 10 hFne hTne hcut).symm
  have hz := ffba_seven_even_tail_bound U 1 hU (by decide)
  have hquot : (U.headD 0+exitCarry U.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head U 1 hUne).symm.trans hUr
  have hb := phase52_following_bounds (U.headD 0) (exitCarry U.tail.reverse 1)
    (F.headD 0) (T.headD 0) hUset hz hquot hFhead hThead
  exact ⟨hFne,hTne,hraw.2.1,hraw.2.2,hcut,hFhead,hThead,hb⟩


private theorem sixty_zero_selected (x j c y s e : Nat)
    (h50 : ThreeSixtyPhase50Rows 6 0 x j c)
    (h52 : ThreeSixtyPhase52Rows j c y s e) :
    j=9 ∧ c=1 ∧ y=9 ∧ s=5 ∧ e=0 := by
  rcases h50 with h | h | h | h | h
  all_goals rcases h52 with h52 | h52 | h52 | h52
  all_goals exact ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- All witnesses are fixed by displayed physical words. The four new
inner equations retain their actual inlets and complete final pads.
Every original bound and producer is preserved by the parent result. -/
abbrev SevenSixZeroLeadingTrace (Q : Nat → List Nat) : Prop :=
  ∃ L M P A K D R E U F T : List Nat,
    Q 43=6::7::L ∧ Q 44=12::15::M ∧ Q 45=8::9::7::P ∧
    Q 46=(18::14::A)++[14] ∧ Q 47=16::14::K ∧ Q 48=14::10::D ∧
    Q 49=7::6::R ∧ Q 50=15::12::E ∧ Q 51=7::9::U ∧
    Q 52=15::9::F ∧ Q 53=9::5::T ∧
    M=aligned L 0 0 ∧ A=aligned P 0 1 ∧ D=aligned K 1 1 ∧
    E=aligned R 0 0 ∧ F=aligned U 0 1 ∧
    bounded E ∧ bounded U ∧ bounded F ∧ bounded T ∧
    E≠[] ∧ U≠[] ∧ F≠[] ∧ T≠[] ∧
    exitCarry D.reverse 0=0 ∧ exitCarry U.reverse 1=1 ∧
    exitCarry F.reverse 1=0 ∧ exitCarry T.reverse 1=1 ∧
    sevenFollowingResidual M 1=(7::P)++[16] ∧
    14::K=sevenPhase46Residual (14::A) 1 0 ∧
    sevenPhase48Residual (10::D) 14=(6::R)++[4] ∧
    phase50SevenResidual (12::E) 15=(9::U)++[16] ∧
    phase52FifteenResidual (9::F)=(5::T)++[10] ∧
    sixZeroPhase46Inner A=K ∧
    (List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
      (0::(digits D.reverse 0).reverse)=R++[4]) ∧
    sixZeroPhase50Inner E=U++[16] ∧
    (List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=T++[10]) ∧
    SixZeroLeadingRows (K.headD 0) (exitCarry K.tail.reverse 1)
      (D.headD 0) (R.headD 0) (exitCarry R.tail.reverse 0)
      (E.headD 0) (exitCarry E.reverse 0)
      (U.headD 0) (exitCarry U.tail.reverse 1) ∧
    SixZeroPhase46Rows (P.headD 0) (exitCarry P.tail.reverse 1)
      (A.headD 0) (K.headD 0) ∧
    (L.headD 0=10 ∨ L.headD 0=15) ∧
    F.headD 0=U.headD 0%10+(U.headD 0+exitCarry U.tail.reverse 1)%10 ∧
    T.headD 0=(F.headD 0+1)%10+9 ∧ 9≤T.headD 0 ∧ T.headD 0≤15

/-- Join the complete actual records without changing their witnesses.
The phase44 and phase46 words remain even though the new restriction
uses their existing actual opening consequences. -/
theorem seven_six_zero_leading_sources
    (Q : Nat → List Nat) (hZero : SevenSixZeroFollowingTrace Q)
    (hSame : SevenSevenSameJTrace Q) (hSixty : ThreeSixtySourceTrace Q)
    (h6 : (Q 49).tail.headD 0=6) :
    SevenSixZeroFollowingTrace Q ∧ SevenSevenSameJTrace Q ∧
      ThreeSixtySourceTrace Q ∧ SevenSixZeroLeadingTrace Q := by
  have hZeroKeep := hZero
  have hSameKeep := hSame
  have hSixtyKeep := hSixty
  have hEarlier := hZero.1.1.1
  have hEven := hZero.1.1.2.2
  obtain ⟨hw7,hLset,hPzero,hQ4714,hKrActual,hQ4810,hYrActual⟩ := hZero.1.2
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,hQ45,hQ46,hQ47,hQ48,hQ49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,hqdef,hrdef,hedef,
    hqb,hrb,heb,hPf,hKf,hRf,hAdef,hDdef,hMap46,hMap48,
    hAP,hKP,hDK,hRK,hEvenRows⟩ := hEven
  have hw : w=7 := by
    simpa only [hQ45,List.tail_cons,List.headD_cons] using hw7
  have hn : n=14 := by
    simpa only [hQ47,List.tail_cons,List.headD_cons] using hQ4714
  have hy : y=10 := by
    simpa only [hQ48,List.tail_cons,List.headD_cons] using hQ4810
  have hh : h=6 := by
    simpa only [hQ49,List.tail_cons,List.headD_cons] using h6
  have hPr : exitCarry P.reverse 1=0 := by
    simpa only [hQ45,List.tail_cons] using hPzero
  have hKr : exitCarry K.reverse 1=1 := by
    simpa only [hQ47,List.tail_cons] using hKrActual
  have hRzero : exitCarry R.reverse 0=0 := by
    simpa only [hQ49,List.tail_cons] using hZero.2
  have h46 : 14::K=sevenPhase46Residual (14::A) 1 0 := by
    simpa only [hn] using hMap46
  have h48 : sevenPhase48Residual (10::D) 14=(6::R)++[4] := by
    simpa only [hy,hh] using hMap48
  have hk14 := phase46_fourteen_next_head_bound A K hA hAne h46
  obtain ⟨z,R0,X,J,Y,S,h49s,h50s,h51s,h52s,h53s,
    hR0b,hR0ne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXdef,hYdef,hfull50,hfull52,hmap50,hmap52,hrows52,hrows50,hS9⟩ := hSame
  have hz : z=6 := by
    simpa only [h49s,List.tail_cons,List.headD_cons] using h6
  have hR0 : R0=R :=
    (List.cons.inj (List.cons.inj (h49s.symm.trans hQ49)).2).2
  have hXword : X=aligned (6::R) 0 0 := by
    simpa only [hz,hR0] using hXdef
  obtain ⟨z60,s60,t60,q60,a60,d60,R60,X60,J60,Y60,S60,T60,V60,B60,
    h49c,h50c,h51c,h52c,h53c,hSTc,h54c,h55c,h56c,
    hRc,hXc,hJc,hYc,hSc,hTc,hTnec,hVc,hBc,hBnec,
    htc,hqc,hSrc,hTfc,hBfc,hVdefc,hac,hdc,h54mapc,hBlenc,
    h50mapc,h52mapc,hrow60,hrow52,hrow50⟩ := hSixty
  have hz60 : z60=6 := by
    simpa only [h49c,List.tail_cons,List.headD_cons] using h6
  have hR60 : R60=R :=
    (List.cons.inj (List.cons.inj (h49c.symm.trans hQ49)).2).2
  have hJ60 : J60=J := (List.cons.inj (h51c.symm.trans h51s)).2
  have hY60 : Y60=Y := (List.cons.inj (h52c.symm.trans h52s)).2
  have hS60 : S60=S := (List.cons.inj (h53c.symm.trans h53s)).2
  have h50rows : ThreeSixtyPhase50Rows 6 0
      (X60.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1) := by
    simpa only [hz60,hR60,hJ60,hRzero] using hrow50
  have h52rows : ThreeSixtyPhase52Rows (J.headD 0)
      (exitCarry J.tail.reverse 1) (Y.headD 0) s60
      (exitCarry Y.tail.reverse 1) := by
    simpa only [hJ60,hY60] using hrow52
  have hselected := sixty_zero_selected (X60.headD 0) (J.headD 0)
    (exitCarry J.tail.reverse 1) (Y.headD 0) s60
    (exitCarry Y.tail.reverse 1) h50rows h52rows
  have hS5 : S.headD 0=5 := by
    have hhead : S.headD 0=s60 := by
      simpa only [hS60,List.headD_cons] using congrArg
        (fun Z : List Nat => Z.headD 0) hSTc
    exact hhead.trans hselected.2.2.2.1
  obtain ⟨E,U,hEdef,hX12,hJ9,hE,hU,hEne,hUne,hEU,hUr,hDr,
    hcut48,hcut50,hLeading⟩ := six_zero_complete_leading K D R X J
      hK hD hR hX hJ hKne hDne hRne hJne hk14 hKr hDdef
      h48 hRzero hXword hmap50 hselected.1 hselected.2.1
  have hBounds := leading_row_bounds (K.headD 0) (exitCarry K.tail.reverse 1)
    (D.headD 0) (R.headD 0) (exitCarry R.tail.reverse 0)
    (E.headD 0) (exitCarry E.reverse 0)
    (U.headD 0) (exitCarry U.tail.reverse 1) hLeading
  have hPre := phase46_zero_predecessor_rows P A K hP hA hPne hAne
    hPr hAdef h46 hBounds.1
  obtain ⟨y0,F,hYshape⟩ := List.exists_cons_of_ne_nil hYne
  have hy9 : y0=9 := by
    simpa only [hYshape,List.headD_cons] using hselected.2.2.1
  have hY9 : Y=9::F := by simpa only [hy9] using hYshape
  obtain ⟨s0,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hs5 : s0=5 := by simpa only [hSshape,List.headD_cons] using hS5
  have hS5word : S=5::T := by simpa only [hs5] using hSshape
  have hF : bounded F := by
    intro x hx
    apply hY x
    rw [hY9]
    exact List.mem_cons_of_mem 9 hx
  have hT : bounded T := by
    intro x hx
    apply hS x
    rw [hS5word]
    exact List.mem_cons_of_mem 5 hx
  have hFdef : F=aligned U 0 1 := by
    have heq : 9::F=9::aligned U 0 1 := by
      simpa only [hY9,hJ9,aligned_cons,hUr,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hYdef
    exact (List.cons.inj heq).2
  have h52 : phase52FifteenResidual (9::F)=(5::T)++[10] := by
    simpa only [hY9,hS5word] using hmap52
  have hPost := phase52_zero_following_head U F T hU hF hT hUne hUr hFdef
    h52 hBounds.2
  obtain ⟨L,M,W,N,Z,Y0,H,h43,h44word,h45old,h46old,h47old,h48old,h49old,
    hL,hM,hW,hN,hZ,hY0,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hY0def,
    h44,h46oldMap,h48oldMap,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hWsame : W=7::P := by
    have heq := (List.cons.inj (List.cons.inj (h45old.symm.trans hQ45)).2).2
    simpa only [hw] using heq
  have h44actual : sevenFollowingResidual M 1=(7::P)++[16] := by
    simpa only [hWsame] using h44
  have hLsetActual : L.headD 0=10 ∨ L.headD 0=15 := by
    simpa only [h43,List.tail_cons] using hLset
  have h50actual : phase50SevenResidual (12::E) 15=(9::U)++[16] := by
    simpa only [hX12,hJ9] using hmap50
  have hzeroCut : List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
      (0::(digits D.reverse 0).reverse)=R++[4] := by
    simpa only [sixZeroPhase48Inner,hDr] using hcut48
  have hnew : SevenSixZeroLeadingTrace Q := by
    refine ⟨L,M,P,A,K,D,R,E,U,F,T,h43,h44word,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,hMdef,hAdef,hDdef,hEdef,hFdef,hE,hU,hF,hT,
      hEne,hUne,hPost.1,hPost.2.1,hDr,hUr,hPost.2.2.1,hPost.2.2.2.1,
      h44actual,h46,h48,h50actual,h52,hPre.1,hzeroCut,hcut50,
      hPost.2.2.2.2.1,hLeading,hPre.2,hLsetActual,
      hPost.2.2.2.2.2.1,hPost.2.2.2.2.2.2.1,
      hPost.2.2.2.2.2.2.2⟩
    · simpa only [hw] using hQ45
    · simpa only [hn] using hQ46
    · simpa only [hn] using hQ47
    · simpa only [hy] using hQ48
    · simpa only [hh] using hQ49
    · simpa only [hX12] using h50s
    · simpa only [hJ9] using h51s
    · simpa only [hY9] using h52s
    · simpa only [hS5word] using h53s
  exact ⟨hZeroKeep,hSameKeep,hSixtyKeep,hnew⟩


theorem returning_phase43_seven_six_zero_leading
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q := by
  have hkeep := returning_phase43_seven_six_reverse_zero Q h hsix hp hk7 h6
  have hnew := seven_six_zero_leading_sources Q hkeep.2
    hkeep.1.1.1.2 hkeep.1.2.2.2 h6
  exact ⟨hkeep,hnew.2.2.2⟩

theorem returning_phase12_two_second9_seven_six_zero_leading
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_six_reverse_zero
    Q h P hrow12 h9 hk7 h6
  have hnew := seven_six_zero_leading_sources Q hkeep.2
    hkeep.1.1.1.2 hkeep.1.2.2.2 h6
  exact ⟨hkeep,hnew.2.2.2⟩

#print axioms phase46_fourteen_inner_factor
#print axioms phase48_ten_inner_factor
#print axioms phase50_twelve_inner_factor
#print axioms six_zero_complete_leading
#print axioms phase46_zero_predecessor_rows
#print axioms phase52_zero_following_head
#print axioms seven_six_zero_leading_sources
#print axioms returning_phase43_seven_six_zero_leading
#print axioms returning_phase12_two_second9_seven_six_zero_leading
end PhaseFortyThreeSevenSixZeroLeading
end UniformCapLeftTailDynamics
