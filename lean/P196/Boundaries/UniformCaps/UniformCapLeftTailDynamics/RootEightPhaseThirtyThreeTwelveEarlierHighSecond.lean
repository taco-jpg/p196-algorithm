import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveEarlierSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import Lean.PrivateName

/-! The actual phase31 head8/second10 row contradicts its complete
phase30 and phase32 words and the same phase33 second9 reverse port. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveEarlierSources PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThreeTwelveSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveEarlierHighSecond

macro "ffba_head8_phase30_digit_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

private theorem padded_tail_head_le_twelve
    (M : List Nat) (l p : Nat) (hl : l≤1) (hp : p≤3) :
    (List.zipWith (·+·) (digits M l++[2+exitCarry M l])
      (p::(digits M.reverse 0).reverse)).headD 0≤12 := by
  cases M with
  | nil =>
    change 2+l+p≤12
    omega
  | cons g N =>
    change (g+l)%10+p≤12
    have hm : (g+l)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- The complete second10 equation bounds the SAME remaining output S.
The raw empty L case gives S=[] and remains explicitly allowed. -/
theorem phase30_eight_seventeen_ten_tail_upper
    (L S : List Nat) (u : Nat) (hL : bounded L)
    (hu : u=8 ∨ u=17) (hmap : phase30AfterSecond L u=10::S) :
    S.headD 0≤12 := by
  cases L with
  | nil =>
    have hh := congrArg List.tail hmap
    rcases hu with rfl|rfl <;> change ([] : List Nat)=S at hh <;>
      subst S <;> decide
  | cons f M =>
    have hf : f≤18 := hL f List.mem_cons_self
    have hM : bounded M := by
      intro x hx
      exact hL x (List.mem_cons_of_mem f hx)
    let r := exitCarry M.reverse 0
    have hr : r≤1 := exit_bound M.reverse 0 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
    let q := (f+r)/10
    have hq1 : q≤1 := by dsimp [q]; omega
    have hq : exitCarry (f::M).reverse 0=q := by
      simp only [List.reverse_cons,exit_append,exitCarry,q,r]
    have hcell : (f+u/10)%10+(u+q)%10=10 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [phase30AfterSecond,hq,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using hh
    have hpre : f=2 ∨ f=11 := by
      apply ffba_head8_phase30_digit_preimage f r 2 hf hr (by decide)
      rcases hu with hu8|hu17
      · have hpad : (8+q)%10=8+q := Nat.mod_eq_of_lt (by omega)
        have hh := hcell
        rw [hu8] at hh
        simp only [Nat.reduceDiv,Nat.add_zero,hpad] at hh
        apply Or.inl
        change q+f%10=2
        omega
      · have hpad : (17+q)%10=7+q := by omega
        have hh := hcell
        rw [hu17] at hh
        simp only [Nat.reduceDiv,hpad] at hh
        apply Or.inr
        change q+(f+1)%10=2+1
        omega
    have hlow : (f+u/10)/10≤1 := by
      have huq : u/10≤1 := by rcases hu with rfl|rfl <;> decide
      omega
    have hhigh : (f+r)%10≤3 := by
      rcases hpre with hf2|hf11
      · rw [hf2]
        omega
      · rw [hf11]
        omega
    let V := List.zipWith (·+·)
      (digits M ((f+u/10)/10)++[2+exitCarry M ((f+u/10)/10)])
      (((f+r)%10)::(digits M.reverse 0).reverse)
    have hhi := ffba_twelve_nine_nine_reverse_digits_cons f M 0
    have hfactor : phase30AfterSecond (f::M) u=
        ((f+u/10)%10+(u+q)%10)::V := by
      simp only [phase30AfterSecond,hq,hhi,digits,exitCarry,V,r,
        List.cons_append,List.zipWith_cons_cons]
    have hV : V=S := by
      have hh := hfactor.symm.trans hmap
      rw [hcell] at hh
      exact (List.cons.inj hh).2
    rw [←hV]
    exact padded_tail_head_le_twelve M ((f+u/10)/10)
      ((f+r)%10) hlow hhigh

private theorem small_reverse_one_aligned_head
    (s d : Nat) (hs : s≤12) (hd : d≤1)
    (hcarry : (s+d)/10=1) :
    (s+1)%10+(s+d)%10≤6 := by
  have hs9 : 9≤s := by omega
  by_cases h9 : s=9
  · have hd1 : d=1 := by omega
    simpa only [h9,hd1,Nat.reduceAdd,Nat.reduceMod] using
      (show (0:Nat)≤6 by decide)
  · have hs10 : 10≤s := by omega
    have hm1 : (s+1)%10=s+1-10 := by omega
    have hm2 : (s+d)%10=s+d-10 := by omega
    rw [hm1,hm2]
    omega

/-- The residuals share S, M and K. The phase32 terminal16 is retained,
and K is the actual nonempty phase33 suffix with reverse inlet1 exit1. -/
theorem phase30_eight_seventeen_ten_phase32_impossible
    (L S M K : List Nat) (u : Nat)
    (hL : bounded L) (hS : bounded S) (hM : bounded M) (hK : bounded K)
    (hu : u=8 ∨ u=17)
    (hmap30 : phase30AfterSecond L u=10::S)
    (hSr : exitCarry S.reverse 0=1)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned S 1 0)
    (hmap32 : phase32AfterSecond M 1 0=K++[16])
    (hKne : K≠[]) (hKr : exitCarry K.reverse 1=1) : False := by
  have hupper := phase30_eight_seventeen_ten_tail_upper L S u hL hu hmap30
  cases S with
  | nil =>
    change (0:Nat)=1 at hSr
    omega
  | cons s N =>
    have hs12 : s≤12 := by simpa only [List.headD_cons] using hupper
    have hN : bounded N := by
      intro x hx
      exact hS x (List.mem_cons_of_mem s hx)
    let d := exitCarry N.reverse 0
    have hd : d≤1 := exit_bound N.reverse 0 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hcarry : (s+d)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,d] using hSr
    let m := (s+1)%10+(s+d)%10
    have hm6 : m≤6 := small_reverse_one_aligned_head s d hs12 hd hcarry
    let R := N152CarrySeparation.NeutralRunInverse.aligned N ((s+1)/10) 0
    have hMform : M=m::R := by
      simpa only [aligned_cons,m,d,R] using hMword
    have hR : bounded R := by
      intro x hx
      apply hM x
      rw [hMform]
      exact List.mem_cons_of_mem m hx
    have hRr : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hMr : exitCarry M.reverse 0=0 := by
      rw [hMform,List.reverse_cons,exit_append]
      change (m+exitCarry R.reverse 0)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hmod : m%10=m := Nat.mod_eq_of_lt (by omega)
    cases K with
    | nil => exact False.elim (hKne rfl)
    | cons k W =>
      have hW : bounded W := by
        intro x hx
        exact hK x (List.mem_cons_of_mem k hx)
      have hWr : exitCarry W.reverse 1≤1 :=
        exit_bound W.reverse 1 (by decide)
          (fun x hx => hW x (List.mem_reverse.mp hx))
      have hkr : (k+exitCarry W.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hKr
      have hk9 : 9≤k := by omega
      have hk : k=m+1 := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hmap32
        unfold phase32AfterSecond at hh
        rw [hMr,hMform] at hh
        simp only [digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,Nat.add_zero,Nat.reduceMod,hmod] at hh
        exact hh.symm
      omega

abbrev HeadEightRows (x d u q b : Nat) : Prop :=
  (x=11 ∧ d=0 ∧ u=2 ∧ q=0 ∧ b=10) ∨
  (x=13 ∧ d=0 ∧ u=6 ∧ q=0 ∧ b=14) ∨
  (x=15 ∧ d=0 ∧ u=10 ∧ q=1 ∧ b=9) ∨
  (x=15 ∧ d=1 ∧ u=11 ∧ q=1 ∧ b=10) ∨
  (x=17 ∧ d=1 ∧ u=15 ∧ q=1 ∧ b=14)

private theorem same_b9_reverse_port
    (T K D E U Z : List Nat) (b : Nat)
    (hT : T=b::K) (hfull : TwelveSuffixSources T D E U Z)
    (hb : b=9) : exitCarry K.reverse 1=1 := by
  obtain ⟨b0,K0,u,L,s,J,V,hT0,_,_,_,_,_,_,_,_,hrows,_⟩ := hfull
  have hh : b0::K0=b::K := hT0.symm.trans hT
  have hb0 : b0=b := (List.cons.inj hh).1
  have hK0 : K0=K := (List.cons.inj hh).2
  rw [hb0,hK0,hb] at hrows
  rcases hrows with ⟨_,hc,_,_,_⟩|⟨hb10,_,_,_,_⟩|⟨hb14,_,_,_,_⟩
  · exact hc
  · omega
  · omega

private theorem filter_high_rows
    (L S M K : List Nat) (u x w q b : Nat)
    (hL : bounded L) (hS : bounded S) (hM : bounded M) (hK : bounded K)
    (hKne : K≠[]) (hu : u=8 ∨ u=17)
    (hmap30 : phase30AfterSecond L u=x::S)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned S 1 0)
    (hmap32 : phase32AfterSecond M w q=K++[16])
    (hrows : PreimageRows 1 x (exitCarry S.reverse 0) w q b)
    (hK9 : b=9 → exitCarry K.reverse 1=1) :
    HeadEightRows x (exitCarry S.reverse 0) w q b := by
  simp only [PreimageRows,Nat.mul_one,Nat.reduceAdd] at hrows
  rcases hrows with
    ⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩|
    ⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩
  · exact False.elim (phase30_eight_seventeen_ten_phase32_impossible
      L S M K u hL hS hM hK hu
      (by simpa only [hx] using hmap30) hd hMword
      (by simpa only [hw,hq] using hmap32) hKne (hK9 hb))
  · exact Or.inl ⟨hx,hd,hw,hq,hb⟩
  · exact Or.inr (Or.inl ⟨hx,hd,hw,hq,hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx,hd,hw,hq,hb⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hd,hw,hq,hb⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hd,hw,hq,hb⟩)))

abbrev HeadEightJoinedWords (Q : Nat → List Nat) : Prop :=
  ∃ v Y u L b K x S w M,
    Q 29=10::v::Y ∧ bounded Y ∧
    Q 30=0::u::L ∧ bounded L ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1 ∧
    Q 31=8::x::S ∧ EarlierRows 1 v (exitCarry Y.reverse 1) u ∧
    L.length=Y.length ∧ phase30AfterSecond L u=x::S ∧
    Q 33=12::b::K ∧ bounded K ∧ K≠[] ∧
    bounded S ∧ S≠[] ∧ x/10=1 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned S 1 0 ∧
    bounded M ∧ M≠[] ∧ Q 32=17::w::M ∧ exitCarry S 1=0 ∧
    HeadEightRows x (exitCarry S.reverse 0) w
      (exitCarry (w::M).reverse 0) b ∧
    (w+1)/10=exitCarry (w::M).reverse 0 ∧
    phase32AfterSecond M w (exitCarry (w::M).reverse 0)=K++[16] ∧
    S.length=K.length ∧ M.length=K.length

private theorem same_word_high_join
    (Q : Nat → List Nat) (hpre : Phase33TwelvePreimageTrace Q)
    (hwords : EarlierWords (Q 29) (Q 30) (Q 31) 1) :
    HeadEightJoinedWords Q := by
  obtain ⟨v,Y,u,L,h29,hY,h30,hL,hLword,h31,hearlier,hlen⟩ := hwords
  have h31eight : Q 31=8::phase30AfterSecond L u := by
    simpa only [Nat.mul_one,Nat.reduceAdd] using h31
  obtain ⟨T,h33,hT,hTr,hTf,hfull,b,K,hTb,hK,hKne,
    a,c,R,hQ31,hc,hac,hTail⟩ := hpre
  have hK9 : b=9 → exitCarry K.reverse 1=1 :=
    same_b9_reverse_port T K (Q 34) (Q 35) (Q 36) (Q 37) b hTb hfull
  have ha : a=8 := by
    have hh := congrArg (fun X : List Nat => X.headD 0)
      (hQ31.symm.trans h31eight)
    simpa only [List.headD_cons] using hh
  have hc1 : c=1 := by
    rcases hac with ⟨ha4,_⟩|⟨_,hc1⟩
    · omega
    · exact hc1
  subst a
  clear hc
  subst c
  obtain ⟨x,S,w,M,hR,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hrows,hwdiv,hmap32,hlenS,hlenM⟩ := hTail
  have hRmap : R=phase30AfterSecond L u :=
    (List.cons.inj (hQ31.symm.trans h31eight)).2
  have hmap30 : phase30AfterSecond L u=x::S := hRmap.symm.trans hR
  have hu : u=8 ∨ u=17 := by
    rcases hearlier with ⟨_,_,hu8⟩|⟨_,_,hu17⟩
    · exact Or.inl (by simpa only [Nat.mul_one,Nat.reduceAdd] using hu8)
    · exact Or.inr (by simpa only [Nat.mul_one,Nat.reduceAdd] using hu17)
  have hnew := filter_high_rows L S M K u x w
    (exitCarry (w::M).reverse 0) b hL hS hM hK hKne hu hmap30
    hMword hmap32 hrows hK9
  have hQ31new : Q 31=8::x::S := by
    simpa only [hR] using hQ31
  have hQ33new : Q 33=12::b::K := by
    simpa only [hTb] using h33
  have hQ32new : Q 32=17::w::M := by
    simpa only [Nat.mul_one,Nat.reduceAdd] using h32
  exact ⟨v,Y,u,L,b,K,x,S,w,M,h29,hY,h30,hL,hLword,
    hQ31new,hearlier,hlen,hmap30,hQ33new,hK,hKne,hS,hSne,hxdiv,
    hMword,hM,hMne,hQ32new,hSf,hnew,hwdiv,hmap32,hlenS,hlenM⟩

/-- The full earlier producer and explicit phase12 terminal2 premise
remain. Its actual head8 branch has only the five surviving preimage rows,
on the same complete phase30 and phase32 words. -/
theorem returning_phase12_two_head12_earlier_high_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h12 : (Q 33).headD 0=12) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelvePreimageTrace Q ∧
      ∃ s, s≤1 ∧ (Q 31).headD 0=4+4*s ∧
        exitCarry (Q 31).tail.reverse 0=s ∧
        EarlierWords (Q 29) (Q 30) (Q 31) s ∧
        (s=1 → HeadEightJoinedWords Q) := by
  obtain ⟨h27,h31,hpre,s,hs,hhead,hr,hwords⟩ :=
    returning_phase12_two_head12_earlier_sources Q h P hrow12 h12
  refine ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,?_⟩
  intro hs1
  have hone : EarlierWords (Q 29) (Q 30) (Q 31) 1 := by
    simpa only [hs1] using hwords
  exact same_word_high_join Q hpre hone

#print axioms phase30_eight_seventeen_ten_tail_upper
#print axioms phase30_eight_seventeen_ten_phase32_impossible
#print axioms returning_phase12_two_head12_earlier_high_second
end PhaseThirtyThreeTwelveEarlierHighSecond
end UniformCapLeftTailDynamics
