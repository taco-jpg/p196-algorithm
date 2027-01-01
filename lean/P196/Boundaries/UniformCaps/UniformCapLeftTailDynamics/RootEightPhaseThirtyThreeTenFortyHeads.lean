import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenFollowing
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyHeadExclusion

/-! Correlated phase35--40 heads in the actual phase33 head10 branch.
The full phase36 terminal4 equation and all earlier traces are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEighteenPrefix PhaseEightSixteenPrefix
open PhaseThirtyThreeTenFollowing PhaseFortyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTenFortyHeads

def phase36AfterSecond (A : List Nat) (g : Nat) : List Nat :=
  List.zipWith (·+·) (digits A 0++[2+exitCarry A 0])
    ((g+exitCarry A.reverse 0)::(digits A.reverse 0).reverse)

/-- Both leading cells are split from the complete terminal4 map. -/
theorem phase36_five_small_factor (A V : List Nat) (g : Nat)
    (hA : bounded A) (hg : g≤1)
    (hmap : phase18Prefix (5::g::A)=V++[4]) :
    ∃ S, V=8::(5+g)::S ∧ phase36AfterSecond A g=S++[4] ∧
      S.length=A.length := by
  let q := exitCarry A.reverse 0
  have hq : q≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hgq : (g+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hgm : (g+q)%10=g+q := Nat.mod_eq_of_lt (by omega)
  have hgdiv : g/10=0 := Nat.div_eq_of_lt (by omega)
  have hgmod : g%10=g := Nat.mod_eq_of_lt (by omega)
  have ht : exitCarry (g::A).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using hgq
  have hu : exitCarry (5::g::A).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (5+exitCarry (g::A).reverse 0)/10=0
    rw [ht]
  have hlo : digits (5::g::A) 0=5::g::digits A 0 := by
    simp only [digits,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,hgdiv,hgmod]
  have helo : exitCarry (5::g::A) 0=exitCarry A 0 := by
    simp only [exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hgdiv]
  have hhi : (digits (5::g::A).reverse 0).reverse=
      5::(g+q)::(digits A.reverse 0).reverse := by
    have h5 := ffba_twelve_nine_nine_reverse_digits_cons 5 (g::A) 0
    have hg' := ffba_twelve_nine_nine_reverse_digits_cons g A 0
    rw [hg',ht] at h5
    simpa only [q,hgm,Nat.reduceAdd,Nat.reduceMod] using h5
  have hf : phase18Prefix (5::g::A)=8::(5+g)::phase36AfterSecond A g := by
    simp only [phase18Prefix,hlo,helo,hhi,hu,Nat.reduceAdd,
      List.cons_append,List.zipWith_cons_cons,phase36AfterSecond,q]
    congr 2
    omega
  have hcut : 8::(5+g)::phase36AfterSecond A g=V++[4] := hf.symm.trans hmap
  have hrlen : (phase36AfterSecond A g).length=A.length+1 := by
    simp [phase36AfterSecond,digits_length]
  have hlen := congrArg (fun X : List Nat => X.length) hcut
  cases V with
  | nil =>
    simp only [List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  | cons a V1 =>
    cases V1 with
    | nil =>
      simp only [List.length_cons,List.length_nil,List.length_append] at hlen
      omega
    | cons d S =>
      have he : 8=a ∧ 5+g=d ∧ phase36AfterSecond A g=S++[4] := by
        simpa only [List.cons_append,List.cons.injEq] using hcut
      refine ⟨S,?_,he.2.2,?_⟩
      · simp only [he.1,he.2.1]
      · simp only [List.length_cons,List.length_nil,List.length_append] at hlen
        omega

/-- The same actual suffix supplies the reverse carry in both head maps. -/
theorem phase38_head_from_small_second (S R L : List Nat) (g : Nat)
    (hg : g≤1) (hS : bounded S)
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned ((5+g)::S) 0 0)
    (hR : bounded R) (hLword : L=phase8Prefix R 8) :
    L.headD 0=9+2*g+exitCarry S.reverse 0 := by
  let c := exitCarry S.reverse 0
  let A := N152CarrySeparation.NeutralRunInverse.aligned S 0 0
  have hc : c≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hq : (5+g)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+g)%10=5+g := Nat.mod_eq_of_lt (by omega)
  have hm' : (5+g+c)%10=5+g+c := Nat.mod_eq_of_lt (by omega)
  have hRform : R=(10+2*g+c)::A := by
    rw [hRword,aligned_cons]
    simp only [Nat.add_zero,hq,hm,hm',c,A]
    congr 1
    omega
  have hA : bounded A := by
    intro x hx
    apply hR x
    rw [hRform]
    exact List.mem_cons_of_mem _ hx
  have hAr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hRr : exitCarry R.reverse 0=1 := by
    rw [hRform]
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hh : L.headD 0=(10+2*g+c+1)%10+8 := by
    rw [hLword]
    unfold phase8Prefix
    rw [hRr,hRform]
    simp only [digits,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      Nat.reduceAdd]
  dsimp only [c] at hh hc
  omega

def TenFortyRows (g c k a x : Nat) : Prop :=
  (g=0 ∧ c=1 ∧ k=1 ∧ a=10 ∧ x=1) ∨
  (g=1 ∧ c=0 ∧ k=0 ∧ a=11 ∧ x=2) ∨
  (g=1 ∧ c=0 ∧ k=1 ∧ a=11 ∧ x=3) ∨
  (g=1 ∧ c=1 ∧ k=0 ∧ a=12 ∧ x=4) ∨
  (g=1 ∧ c=1 ∧ k=1 ∧ a=12 ∧ x=5)

private theorem head_rows (g c k a x : Nat)
    (hg : g≤1) (hc : c≤1) (hk : k≤1)
    (ha : a=9+2*g+c) (hne : a≠9) (h10 : a=10 → k=1)
    (hx : x=a%10+(a+k)%10) : TenFortyRows g c k a x := by
  have hg01 : g=0 ∨ g=1 := by omega
  have hc01 : c=0 ∨ c=1 := by omega
  have hk01 : k=0 ∨ k=1 := by omega
  rcases hg01 with rfl|rfl <;>
    rcases hc01 with rfl|rfl <;>
    rcases hk01 with rfl|rfl <;>
    simp_all [TenFortyRows]

abbrev TenFortyTrace (Q : Nat → List Nat) : Prop :=
  ∃ W A S,
    Q 35=2::10::W ∧ bounded W ∧ W≠[] ∧
    A=N152CarrySeparation.NeutralRunInverse.aligned W 1 1 ∧ bounded A ∧
    Q 36=5::(exitCarry W.reverse 1)::A ∧
    Q 37=8::(5+exitCarry W.reverse 1)::S ∧ bounded S ∧ S≠[] ∧
    phase36AfterSecond A (exitCarry W.reverse 1)=S++[4] ∧
    S.length=A.length ∧ A.length=W.length ∧
    TenFortyRows (exitCarry W.reverse 1) (exitCarry S.reverse 0)
      (exitCarry (Q 39).tail.reverse 1) ((Q 39).headD 0) ((Q 40).headD 0)

/-- The head10 branch has five actual phase39/40 states, with no new premise. -/
theorem returning_phase33_ten_phase40_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h10 : (Q 33).headD 0=10) :
    PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q ∧
      FortyHeadTrace Q ∧ TenFollowingTrace Q ∧ TenFortyTrace Q := by
  have hprior := returning_phase40_head_exclusions Q h
  have hkeep := hprior
  have hfollow := phase31_trace_phase33_ten_following Q hprior.1 h10
  have hfollowKeep := hfollow
  obtain ⟨b,B,D,W,h33,hB,hBne,hb,hBr,hDdef,hD,h34,hDr,h35,
    hW,hWne,hcut34,hlenWB,h36,hg⟩ := hfollow
  have ht := hprior.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hQ36,hm36,hQ37,_⟩ := ht
  let g := exitCarry W.reverse 1
  let A := N152CarrySeparation.NeutralRunInverse.aligned W 1 1
  have h36' : Q 36=5::g::A := h36
  have hA : bounded A := by
    intro x hx
    apply hQ36 x
    rw [h36']
    exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem g hx)
  have hAlen : A.length=W.length := by
    simp [A,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  obtain ⟨S,h37form,hres,hlenSA⟩ := phase36_five_small_factor A (Q 37) g hA hg
    (by simpa only [h36'] using hm36)
  have hS : bounded S := by
    intro x hx
    apply hQ37 x
    rw [h37form]
    exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem (5+g) hx)
  have hSne : S≠[] := by
    intro hz
    have hwlen : W.length=0 := by simpa only [hz,List.length_nil,hAlen] using hlenSA.symm
    exact hWne (List.length_eq_zero_iff.mp hwlen)
  obtain ⟨T,R,L,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLword,hL,
    h39,hLf,hLr,h40,hQ40,hrest⟩ := hprior.2.1
  have hTword : T=(5+g)::S := (List.cons.inj (h37.symm.trans h37form)).2
  have haL := phase38_head_from_small_second S R L g hg hS
    (by simpa only [hTword] using hRword) hR hLword
  have ha : (Q 39).headD 0=9+2*g+exitCarry S.reverse 0 := by
    simpa only [h39] using haL
  have hc : exitCarry S.reverse 0≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hQ39 : bounded (Q 39) := by simpa only [h39] using hL
  have hTail : bounded (Q 39).tail := by
    intro x hx
    exact hQ39 x (List.mem_of_mem_tail hx)
  have hk : exitCarry (Q 39).tail.reverse 1≤1 :=
    exit_bound (Q 39).tail.reverse 1 (by decide)
      (fun x hx => hTail x (List.mem_reverse.mp hx))
  have hx : (Q 40).headD 0=(Q 39).headD 0%10+
      ((Q 39).headD 0+exitCarry (Q 39).tail.reverse 1)%10 := by
    rw [h40,h39]
    cases L with
    | nil => simp [exitCarry] at hLf
    | cons a S' =>
      simp only [aligned_cons,List.headD_cons,List.tail_cons,Nat.add_zero]
  obtain ⟨_,_,_,_,_,_,_,hne,hforce⟩ := hprior.2.2
  have hrows := head_rows g (exitCarry S.reverse 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 39).headD 0) ((Q 40).headD 0)
    hg hc hk ha hne hforce hx
  exact ⟨hkeep.1,hkeep.2.1,hkeep.2.2,hfollowKeep,W,A,S,h35,hW,hWne,
    rfl,hA,h36',h37form,hS,hSne,hres,hlenSA,hAlen,hrows⟩

#print axioms phase36_five_small_factor
#print axioms phase38_head_from_small_second
#print axioms returning_phase33_ten_phase40_heads
end PhaseThirtyThreeTenFortyHeads
end UniformCapLeftTailDynamics
