import FullLowFlatDescent
namespace Fusion196.ExceptionalToLow
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Fusion196.UniformPortRectangleMinimal Fusion196.FullLowFlatDescent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-- Every genuine exceptional Bad word grows, and all the resulting
full reflected coefficients, including the true center, are at most four.
This follows directly from the original decimal digit computation:
all old raw columns are zero or eleven, so every computed digit is
at most two. -/
theorem exceptional_next_bound (q:Nat→Nat)(L:Nat)(hAd:Admissible L q)
    (hH:q 0=11)(hX:∀i,i<L→q i=0∨q i=11):
    nextWidth q L=L+1∧∀i,i<L+1→nextColumns q L i≤4:=by
  have hC:carry q L=1:=by
    have he:=(folded_carry_transition q L 0 hAd.1 hAd.2.2.2.1).2
    have hb:=carry_bounded q L hAd.2.2.1 (L-1) (by omega)
    simp only [Nat.sub_zero] at he
    rw [hH] at he
    omega
  have hE:∀i,i<L+1→extended q L i≤2:=by
    intro i hi
    by_cases h:i<L
    · rw [extended,if_pos h,output]
      have hb:=carry_bounded q L hAd.2.2.1 i (by omega)
      rcases hX i h with h0|h11
      · rw [h0];omega
      · rw [h11];omega
    · simp [extended,h,hC]
  refine ⟨by simp [nextWidth,hC],?_⟩
  intro i hi
  have he:=hE i hi
  have he':=hE (L+1-1-i) (by omega)
  simp only [nextColumns,hC,Nat.one_ne_zero,if_false,columnSum,reflected]
  omega

theorem badWord_low_generic (q:Nat→Nat)(L:Nat)(hAd:Admissible L q)
    (h:BadWord L q):
    (∀i,i<L→q i≤9)∨(∀i,i<nextWidth q L→nextColumns q L i≤9):=by
  rcases h with hL|⟨hH,hX⟩
  · exact Or.inl hL
  · obtain ⟨hW,hB⟩:=exceptional_next_bound q L hAd hH hX
    right
    intro i hi
    rw [hW] at hi
    exact Nat.le_trans (hB i hi) (by decide)

theorem exceptional_fullLow (t:Nat)
    (hH:R t 0=11)(hX:∀i,i<W t→R t i=0∨R t i=11):
    FullLow (t+1):=by
  have h:=exceptional_next_bound (R t) (W t) (literal_adm t) hH hX
  intro i hi
  change i<nextWidth (R t) (W t) at hi
  rw [h.1] at hi
  change nextColumns (R t) (W t) i≤9
  exact Nat.le_trans (h.2 i hi) (by decide)

theorem bad_low_now_or_next (t:Nat)(h:BadWord (W t) (R t)):
    FullLow t∨FullLow (t+1):=by
  rcases h with hL|⟨hH,hX⟩
  · exact Or.inl hL
  · exact Or.inr (exceptional_fullLow t hH hX)

/-- Thus eventual exclusion of FullLow alone excludes both original
BadWord alternatives at every sufficiently late literal age. -/
theorem eventual_low_exclusion (T:Nat)(h:∀t,T≤t→¬FullLow t):
    ∀t,T≤t→¬BadWord (W t) (R t):=by
  intro t ht hb
  rcases bad_low_now_or_next t hb with h0|h1
  · exact h t ht h0
  · exact h (t+1) (by omega) h1

/-- Excluding FullLow on the tail of ANY genuine finite admissible
orbit is enough for decimal Lychrel existence; the initial state
need not be nonpalindromic and no DFA is assumed. -/
theorem eventual_low_generic_existence (q:Nat→Nat)(L T:Nat)
    (hAd:Admissible L q)
    (h:∀t,T≤t→¬(∀i,i<(iterPairs q L t).1→(iterPairs q L t).2 i≤9)):
    Lychrel196.DecimalLychrelExistence:=by
  let A:=fun m (r:Nat→Nat)=>∃t,T≤t∧m=(iterPairs q L t).1∧r=(iterPairs q L t).2
  have hSafe:∀m r,A m r→¬BadWord m r:=by
    rintro m r ⟨t,ht,rfl,rfl⟩ hb
    have ha:=iterPairs_admissible q L t hAd
    rcases badWord_low_generic (iterPairs q L t).2 (iterPairs q L t).1 ha hb with h0|h1
    · exact h t ht h0
    · exact h (t+1) (by omega) h1
  have hClosed:∀m r,A m r→A (nextWidth r m) (nextColumns r m):=by
    rintro m r ⟨t,ht,rfl,rfl⟩
    exact ⟨t+1,by omega,rfl,rfl⟩
  have hAdm:∀m r,A m r→Admissible m r:=by
    rintro m r ⟨t,ht,rfl,rfl⟩
    exact iterPairs_admissible q L t hAd
  exact symbolic_language_implies_decimal_existence A hAdm
    ⟨(iterPairs q L T).1,(iterPairs q L T).2,T,by omega,rfl,rfl⟩ hClosed hSafe

/-- A natural-valued nonincreasing rank with strict descent on
FullLow suffices; it need not forbid the starting word from being Bad.
The least attained rank gives a genuine finite tail with no FullLow. -/
theorem generic_coBuchi_rank_existence (q:Nat→Nat)(L:Nat)
    (hAd:Admissible L q)(rank:Nat→Nat)
    (hm:∀t,rank (t+1)≤rank t)
    (hd:∀t,(∀i,i<(iterPairs q L t).1→(iterPairs q L t).2 i≤9)→rank (t+1)<rank t):
    Lychrel196.DecimalLychrelExistence:=by
  classical
  have hMinExists:∀n,(∃t:Nat,rank t≤n)→∃T:Nat,∀t:Nat,rank T≤rank t:=by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro hn
      obtain ⟨T,hT⟩:=hn
      by_cases h:∃t:Nat,rank t<rank T
      · obtain ⟨u,hu⟩:=h
        exact ih (rank u) (by omega) ⟨u,Nat.le_refl _⟩
      · refine ⟨T,?_⟩
        intro t
        by_cases hlt:rank t<rank T
        · exact False.elim (h ⟨t,hlt⟩)
        · omega
  obtain ⟨T,hMin⟩:=hMinExists (rank 0) ⟨0,Nat.le_refl _⟩
  have hTail:∀d,rank (T+d)≤rank T:=by
    intro d
    induction d with
    |zero=>simp
    |succ d ih=>exact Nat.le_trans (hm (T+d)) ih
  apply eventual_low_generic_existence q L T hAd
  intro t ht hLow
  have hR:rank t≤rank T:=by
    have hh:=hTail (t-T)
    simpa only [Nat.add_sub_of_le ht] using hh
  have hD:=hd t hLow
  have hM:=hMin (t+1)
  omega

#print axioms generic_coBuchi_rank_existence
#print axioms eventual_low_generic_existence
#print axioms exceptional_next_bound
#print axioms badWord_low_generic
#print axioms exceptional_fullLow
#print axioms bad_low_now_or_next
#print axioms eventual_low_exclusion
end Fusion196.ExceptionalToLow
