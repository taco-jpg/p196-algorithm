import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveEarlierSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ShiftedNinePrefix

/-! The same phase29--33 words restrict the low phase31 head4 branch.
The complete phase30 terminal contribution excludes its apparent second3
preimage by the accepted shifted-nine carry invariant. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveEarlierSources PhaseThirtyThreeTwelvePreimage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveEarlierLowSecond

private theorem shifted_nine_pad_succ_exit (P : List Nat) (p : Nat) :
    exitCarry (ShiftedNinePrefix.word P (p+1)) 0 =
      exitCarry (ShiftedNinePrefix.word P p) 1 := by
  cases P <;>
    simp only [ShiftedNinePrefix.word,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.cons_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.add_zero,Nat.add_assoc]

/-- Moving one unit from the first pad into the inlet changes no tail.
This reuses the accepted full-word invariant; there is no new induction. -/
private theorem shifted_nine_positive_pad_zero
    (P : List Nat) (p : Nat) (hP : bounded P)
    (hzero : exitCarry P 0=0)
    (hB : bounded (ShiftedNinePrefix.word P (p+1))) :
    exitCarry (ShiftedNinePrefix.word P (p+1)) 0=1 := by
  have hsmall : bounded (ShiftedNinePrefix.word P p) := by
    cases P with
    | nil =>
      have htop : 9+(p+1)≤18 := hB (9+(p+1)) (by
        change 9+(p+1)∈[9+(p+1)]
        exact List.mem_cons_self)
      intro x hx
      have hxv : x=9+p := by
        simpa only [ShiftedNinePrefix.word,digits,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.mem_cons,List.not_mem_nil,or_false] using hx
      omega
    | cons a R =>
      let T := List.zipWith (·+·) (digits R (a/10)++[9])
        (digits (a::R).reverse 1).reverse
      have hlo : ShiftedNinePrefix.word (a::R) p=(a%10+p)::T := by
        simp only [ShiftedNinePrefix.word,digits,T,Nat.add_zero,
          List.cons_append,List.zipWith_cons_cons]
      have hhi : ShiftedNinePrefix.word (a::R) (p+1)=
          (a%10+(p+1))::T := by
        simp only [ShiftedNinePrefix.word,digits,T,Nat.add_zero,
          List.cons_append,List.zipWith_cons_cons]
      intro x hx
      rw [hlo] at hx
      rcases List.mem_cons.mp hx with hx|hx
      · have htop : a%10+(p+1)≤18 := hB _ (by
          rw [hhi]
          exact List.mem_cons_self)
        omega
      · exact hB x (by
          rw [hhi]
          exact List.mem_cons_of_mem _ hx)
  rw [shifted_nine_pad_succ_exit]
  exact ShiftedNinePrefix.source_zero_target_one P p hP hzero hsmall

private theorem reverse_shifted_nine_tail (M : List Nat) (p : Nat) :
    (List.zipWith (·+·) (digits M 1++[p])
      (9::(digits M.reverse 0).reverse)).reverse =
      ShiftedNinePrefix.word M.reverse p := by
  have hlen : (digits M 1++[p]).length =
      (9::(digits M.reverse 0).reverse).length := by
    simp [digits_length]
  unfold ShiftedNinePrefix.word
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

private theorem phase30_four_thirteen_head_lower
    (L : List Nat) (u : Nat) (hL : bounded L)
    (hu : u=4 ∨ u=13) : 3≤(phase30AfterSecond L u).headD 0 := by
  cases L with
  | nil =>
    rcases hu with rfl|rfl <;> change (3:Nat)≤6 <;> decide
  | cons f M =>
    let q := exitCarry (f::M).reverse 0
    have hq : q≤1 := exit_bound (f::M).reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hhead : (phase30AfterSecond (f::M) u).headD 0 =
        (f+u/10)%10+(u+q)%10 := by
      simp only [phase30AfterSecond,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,q]
    rcases hu with hu4|hu13
    · have hpad : (4+q)%10=4+q := Nat.mod_eq_of_lt (by omega)
      rw [hhead,hu4,hpad]
      omega
    · have hpad : (13+q)%10=3+q := by omega
      rw [hhead,hu13,hpad]
      omega

/-- The second3 case forces the complete remaining image to be a
shifted-nine word with a positive pad. Its true inlet0 exit is therefore1,
contradicting the same tail's preimage port0. Empty M is included. -/
theorem phase30_four_thirteen_second_three_impossible
    (L S : List Nat) (u : Nat)
    (hL : bounded L) (hS : bounded S) (hu : u=4 ∨ u=13)
    (hmap : phase30AfterSecond L u=3::S)
    (hSr : exitCarry S.reverse 0=0) : False := by
  cases L with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    rcases hu with rfl|rfl <;> change (6:Nat)=3 at hh <;> omega
  | cons f M =>
    have hf : f≤18 := hL f List.mem_cons_self
    have hM : bounded M := by
      intro x hx
      exact hL x (List.mem_cons_of_mem f hx)
    let q := exitCarry (f::M).reverse 0
    have hq : q≤1 := exit_bound (f::M).reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hcell : (f+u/10)%10+(u+q)%10=3 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [phase30AfterSecond,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,q] using hh
    rcases hu with hu4|hu13
    · have hpad : (4+q)%10=4+q := Nat.mod_eq_of_lt (by omega)
      rw [hu4,hpad] at hcell
      omega
    · subst u
      have hpad : (13+q)%10=3+q := by omega
      simp only [Nat.reduceDiv,hpad] at hcell
      have hq0 : q=0 := by omega
      have hf9 : f=9 := by omega
      subst f
      have hMr : exitCarry M.reverse 0≤1 :=
        exit_bound M.reverse 0 (by decide)
          (fun x hx => hM x (List.mem_reverse.mp hx))
      have hqeq : q=(9+exitCarry M.reverse 0)/10 := by
        simp only [q,List.reverse_cons,exit_append,exitCarry]
      have hm0 : exitCarry M.reverse 0=0 := by omega
      have hwhole : exitCarry (9::M).reverse 0=0 := hq0
      have hhi : (digits (9::M).reverse 0).reverse =
          9::(digits M.reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_nil,List.nil_append,
          List.singleton_append,hm0,Nat.add_zero,Nat.reduceMod]
      let N := List.zipWith (·+·) (digits M 1++[2+exitCarry M 1])
        (9::(digits M.reverse 0).reverse)
      have hfactor : phase30AfterSecond (9::M) 13=3::N := by
        simp only [phase30AfterSecond,hwhole,hhi,digits,exitCarry,N,
          List.cons_append,List.zipWith_cons_cons,Nat.add_zero,
          Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      have hN : N=S := (List.cons.inj (hfactor.symm.trans hmap)).2
      have hNrev : N.reverse =
          ShiftedNinePrefix.word M.reverse (2+exitCarry M 1) :=
        reverse_shifted_nine_tail M (2+exitCarry M 1)
      have hpadEq : (1+exitCarry M 1)+1=2+exitCarry M 1 := by omega
      have hword : bounded
          (ShiftedNinePrefix.word M.reverse ((1+exitCarry M 1)+1)) := by
        intro x hx
        rw [hpadEq,←hNrev,hN] at hx
        exact hS x (List.mem_reverse.mp hx)
      have hout := shifted_nine_positive_pad_zero M.reverse
        (1+exitCarry M 1)
        (fun x hx => hM x (List.mem_reverse.mp hx)) hm0 hword
      rw [hpadEq,←hNrev,hN] at hout
      omega

abbrev HeadFourRows (x d u q b : Nat) : Prop :=
  (x=5 ∧ d=0 ∧ u=10 ∧ q=1 ∧ b=9) ∨
  (x=5 ∧ d=1 ∧ u=11 ∧ q=1 ∧ b=10) ∨
  (x=7 ∧ d=1 ∧ u=15 ∧ q=1 ∧ b=14)

/-- This filters the already accepted six preimage rows using the same
complete phase30 residual and the actual reverse port of S. -/
theorem phase30_four_thirteen_twelve_rows
    (L S : List Nat) (u x w q b : Nat)
    (hL : bounded L) (hS : bounded S) (hu : u=4 ∨ u=13)
    (hmap : phase30AfterSecond L u=x::S)
    (hrows : PreimageRows 0 x (exitCarry S.reverse 0) w q b) :
    HeadFourRows x (exitCarry S.reverse 0) w q b := by
  have hxlo : 3≤x := by
    have hh := phase30_four_thirteen_head_lower L u hL hu
    simpa only [hmap,List.headD_cons] using hh
  simp only [PreimageRows,Nat.mul_zero,Nat.add_zero] at hrows
  rcases hrows with
    ⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩|
    ⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩|⟨hx,hd,hw,hq,hb⟩
  · omega
  · omega
  · exact False.elim (phase30_four_thirteen_second_three_impossible
      L S u hL hS hu (by simpa only [hx] using hmap) hd)
  · exact Or.inl ⟨hx,hd,hw,hq,hb⟩
  · exact Or.inr (Or.inl ⟨hx,hd,hw,hq,hb⟩)
  · exact Or.inr (Or.inr ⟨hx,hd,hw,hq,hb⟩)

abbrev HeadFourJoinedWords (Q : Nat → List Nat) : Prop :=
  ∃ v Y u L b K x S w M,
    Q 29=10::v::Y ∧ bounded Y ∧
    Q 30=0::u::L ∧ bounded L ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1 ∧
    Q 31=4::x::S ∧ EarlierRows 0 v (exitCarry Y.reverse 1) u ∧
    L.length=Y.length ∧ phase30AfterSecond L u=x::S ∧
    Q 33=12::b::K ∧ bounded K ∧ K≠[] ∧
    bounded S ∧ S≠[] ∧ x/10=0 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned S 0 0 ∧
    bounded M ∧ M≠[] ∧ Q 32=8::w::M ∧ exitCarry S 0=0 ∧
    HeadFourRows x (exitCarry S.reverse 0) w
      (exitCarry (w::M).reverse 0) b ∧
    exitCarry (w::M).reverse 0=1 ∧ w/10=1 ∧
    phase32AfterSecond M w 1=K++[16] ∧
    S.length=K.length ∧ M.length=K.length

private theorem same_word_join
    (Q : Nat → List Nat) (hpre : Phase33TwelvePreimageTrace Q)
    (hwords : EarlierWords (Q 29) (Q 30) (Q 31) 0) :
    HeadFourJoinedWords Q := by
  obtain ⟨v,Y,u,L,h29,hY,h30,hL,hLword,h31,hearlier,hlen⟩ := hwords
  have h31four : Q 31=4::phase30AfterSecond L u := by
    simpa only [Nat.mul_zero,Nat.add_zero] using h31
  obtain ⟨T,h33,hT,hTr,hTf,hfull,b,K,hTb,hK,hKne,
    a,c,R,hQ31,hc,hac,hTail⟩ := hpre
  have ha : a=4 := by
    have hh := congrArg (fun X : List Nat => X.headD 0)
      (hQ31.symm.trans h31four)
    simpa only [List.headD_cons] using hh
  have hc0 : c=0 := by
    rcases hac with ⟨_,hc0⟩|⟨ha8,_⟩
    · exact hc0
    · omega
  subst a
  clear hc
  subst c
  obtain ⟨x,S,w,M,hR,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hrows,hwdiv,hmap32,hlenS,hlenM⟩ := hTail
  have hRmap : R=phase30AfterSecond L u :=
    (List.cons.inj (hQ31.symm.trans h31four)).2
  have hmap30 : phase30AfterSecond L u=x::S := hRmap.symm.trans hR
  have hu : u=4 ∨ u=13 := by
    rcases hearlier with ⟨_,_,hu4⟩|⟨_,_,hu13⟩
    · exact Or.inl (by simpa only [Nat.mul_zero,Nat.add_zero] using hu4)
    · exact Or.inr (by simpa only [Nat.mul_zero,Nat.add_zero] using hu13)
  have hnew := phase30_four_thirteen_twelve_rows
    L S u x w (exitCarry (w::M).reverse 0) b hL hS hu hmap30 hrows
  have hq1 : exitCarry (w::M).reverse 0=1 := by
    rcases hnew with ⟨_,_,_,hq,_⟩|⟨_,_,_,hq,_⟩|⟨_,_,_,hq,_⟩ <;>
      exact hq
  have hw1 : w/10=1 := by
    simpa only [Nat.add_zero,hq1] using hwdiv
  have hmap32one : phase32AfterSecond M w 1=K++[16] := by
    simpa only [hq1] using hmap32
  have hQ31new : Q 31=4::x::S := by
    simpa only [hR] using hQ31
  have hQ33new : Q 33=12::b::K := by
    simpa only [hTb] using h33
  have hQ32new : Q 32=8::w::M := by
    simpa only [Nat.mul_zero,Nat.add_zero] using h32
  exact ⟨v,Y,u,L,b,K,x,S,w,M,h29,hY,h30,hL,hLword,
    hQ31new,hearlier,hlen,hmap30,hQ33new,hK,hKne,hS,hSne,hxdiv,
    hMword,hM,hMne,hQ32new,hSf,hnew,hq1,hw1,hmap32one,hlenS,hlenM⟩

/-- The whole earlier producer is retained, with its original phase12
terminal2 premise. On its actual low head4 branch the joined witnesses
retain the complete phase30 residual and phase32 terminal16 equation. -/
theorem returning_phase12_two_head12_earlier_low_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h12 : (Q 33).headD 0=12) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelvePreimageTrace Q ∧
      ∃ s, s≤1 ∧ (Q 31).headD 0=4+4*s ∧
        exitCarry (Q 31).tail.reverse 0=s ∧
        EarlierWords (Q 29) (Q 30) (Q 31) s ∧
        (s=0 → HeadFourJoinedWords Q) := by
  obtain ⟨h27,h31,hpre,s,hs,hhead,hr,hwords⟩ :=
    returning_phase12_two_head12_earlier_sources Q h P hrow12 h12
  refine ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,?_⟩
  intro hs0
  have hzero : EarlierWords (Q 29) (Q 30) (Q 31) 0 := by
    simpa only [hs0] using hwords
  exact same_word_join Q hpre hzero

#print axioms phase30_four_thirteen_second_three_impossible
#print axioms phase30_four_thirteen_twelve_rows
#print axioms returning_phase12_two_head12_earlier_low_second
end PhaseThirtyThreeTwelveEarlierLowSecond
end UniformCapLeftTailDynamics
