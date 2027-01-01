import P196.Foundations.LychrelDigitSums
namespace Fusion196.ResetRawHigh
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option maxHeartbeats 2500000

def RunAt (q:Nat→Nat) (a n x:Nat):Prop:=∀j,j<n→q (a+j)=x
def loDigit (q:Nat→Nat) (i:Nat):Nat:=(q i+carry q i)%10
def hiDigit (q:Nat→Nat) (L i:Nat):Nat:=(q i+carry q (L-1-i))%10

def BothNine (q:Nat→Nat) (L i:Nat):Prop:=loDigit q i=9∧hiDigit q L i=9

theorem both_nine_choice (q:Nat→Nat) (L i:Nat) (ha:Admissible L q) (hi:i<L)
    (h:BothNine q L i):
    (q i=8∧carry q i=1∧carry q (L-1-i)=1)∨
    (q i=9∧carry q i=0∧carry q (L-1-i)=0)∨
    (q i=18∧carry q i=1∧carry q (L-1-i)=1):=by
  have h0:=carry_bounded q L ha.2.2.1 i (by omega)
  have h1:=carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  have hb:=ha.2.2.1 i hi
  unfold BothNine loDigit hiDigit at h
  omega

/-- Adjacent source pairs with both normalized decimal digits9
cannot be q8 (isolated switching case), nor change between q9 and q18. -/
theorem adjacent_both_nine (q:Nat→Nat) (L i:Nat) (ha:Admissible L q)
    (hi:i+1<L) (h0:BothNine q L i) (h1:BothNine q L (i+1)):
    q i=q (i+1)∧(q i=9∨q i=18) := by
  have hA:=both_nine_choice q L i ha (by omega) h0
  have hB:=both_nine_choice q L (i+1) ha hi h1
  have hL:carry q (i+1)=(q i+carry q i)/10:=rfl
  have hH:carry q (L-1-i)=(q (i+1)+carry q (L-1-(i+1)))/10:=by
    have he:=(folded_carry_transition q L (i+1) hi ha.2.2.2.1).2
    rwa [show L-(i+1)=L-1-i by omega] at he
  omega

theorem pure_both_nine (q:Nat→Nat) (L a n:Nat) (ha:Admissible L q)
    (hFit:a+n≤L) (hn:2≤n) (h:∀j,j<n→BothNine q L (a+j)):
    (q a=9∨q a=18)∧RunAt q a n (q a) := by
  have h0:=adjacent_both_nine q L a ha (by omega)
    (by simpa using h 0 (by omega)) (h 1 (by omega))
  refine ⟨h0.2,?_⟩
  intro j
  induction j with
  | zero=>intro _;simp
  | succ j ih=>
    intro hj
    have hPrev:=ih (by omega)
    have hA:=adjacent_both_nine q L (a+j) ha (by omega) (h j (by omega))
      (by simpa only [Nat.add_assoc] using h (j+1) hj)
    rw [show a+(j+1)=a+j+1 by omega,←hA.1,hPrev]

theorem flat18_both_nine (q:Nat→Nat) (L i:Nat) (ha:Admissible L q)
    (hi:i<L) (hf:carry q L=0) (h:nextColumns q L i=18):
    BothNine q L i:=by
  have he:=folded_emission_no_overflow q L i hi ha.2.2.2.1 hf
  rw [h] at he
  unfold BothNine loDigit hiDigit
  omega

/-- Exact flat inverse: a genuine length≥2 eighteen stock is born
from matched00 nines, or inherited from matched11 eighteens. -/
theorem flat18_parent (q:Nat→Nat) (L a n:Nat) (ha:Admissible L q)
    (hFit:a+n≤L) (hn:2≤n) (hf:carry q L=0)
    (hRun:RunAt (nextColumns q L) a n 18):
    (RunAt q a n 9∧carry q a=0∧carry q (L-a)=0)∨
    (RunAt q a n 18∧carry q a=1∧carry q (L-a)=1) := by
  have hBoth(j:Nat)(hj:j<n):BothNine q L (a+j):=
    flat18_both_nine q L (a+j) ha (by omega) hf (hRun j hj)
  obtain ⟨hC,hR⟩:=pure_both_nine q L a n ha hFit hn hBoth
  have hA:BothNine q L a:=by simpa using hBoth 0 (by omega)
  have hChoice:=both_nine_choice q L a ha (by omega) hA
  have hH:carry q (L-a)=(q a+carry q (L-1-a))/10:=
    (folded_carry_transition q L a (by omega) ha.2.2.2.1).2
  rcases hC with h9|h18
  · left
    rw [h9] at hR
    exact ⟨hR,by omega,by omega⟩
  · right
    rw [h18] at hR
    exact ⟨hR,by omega,by omega⟩

theorem grow18_digits (q:Nat→Nat) (L i:Nat) (ha:Admissible L q)
    (hi:0<i) (hI:i<L) (hg:carry q L=1)
    (h:nextColumns q L i=18):
    loDigit q i=9∧hiDigit q L (i-1)=9 := by
  have hd:=folded_delay_update q L (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega] at hd
  have he:=folded_emission_overflow q L i hI hg
  rw [h,hd] at he
  unfold loDigit hiDigit
  omega

/-- Exact growth inverse of a length≥3 eighteen block: its source is
one cell longer, all9 or all18. In particular, a source nine cannot occur at the true odd source center. -/
theorem grow18_parent (q:Nat→Nat) (L a n:Nat) (ha:Admissible L q)
    (ha0:0<a) (hFit:a+n≤L) (hn:3≤n) (hg:carry q L=1)
    (hRun:RunAt (nextColumns q L) a n 18):
    ∃c,(c=9∨c=18)∧RunAt q (a-1) (n+1) c := by
  have hBoth(j:Nat)(hj:j<n-1):BothNine q L (a+j):=by
    have h0:=grow18_digits q L (a+j) ha (by omega) (by omega) hg (hRun j (by omega))
    have h1:=grow18_digits q L (a+(j+1)) ha (by omega) (by omega) hg (hRun (j+1) (by omega))
    rw [show a+(j+1)-1=a+j by omega] at h1
    exact ⟨h0.1,h1.2⟩
  obtain ⟨hC,hR⟩:=pure_both_nine q L a (n-1) ha (by omega) (by omega) hBoth
  let c:=q a
  have hFirst:BothNine q L a:=by simpa using hBoth 0 (by omega)
  have hChoice:=both_nine_choice q L a ha (by omega) hFirst
  have hH:carry q (L-a)=(q a+carry q (L-1-a))/10:=
    (folded_carry_transition q L a (by omega) ha.2.2.2.1).2
  have hL:carry q a=(q (a-1)+carry q (a-1))/10:=by
    rw [←show a-1+1=a by omega];rfl
  have hPrev:hiDigit q L (a-1)=9:=by
    have he:=grow18_digits q L a ha ha0 (by omega) hg (by simpa using hRun 0 (by omega))
    exact he.2
  unfold hiDigit at hPrev
  rw [show L-1-(a-1)=L-a by omega] at hPrev
  have hB0:=ha.2.2.1 (a-1) (by omega)
  have hB1:=carry_bounded q L ha.2.2.1 (a-1) (by omega)
  have hLeft:q (a-1)=c:=by dsimp [c];omega
  let b:=a+n-1
  have hLast:BothNine q L (b-1):=by
    have he:=hBoth (n-2) (by omega)
    rwa [show a+(n-2)=b-1 by dsimp [b];omega] at he
  have hLastQ:q (b-1)=c:=by
    have he:=hR (n-2) (by omega)
    rwa [show a+(n-2)=b-1 by dsimp [b];omega] at he
  have hLastChoice:=both_nine_choice q L (b-1) ha (by dsimp [b];omega) hLast
  have hL2:carry q b=(q (b-1)+carry q (b-1))/10:=by rw [←show b-1+1=b by dsimp [b];omega];rfl
  have hH2:carry q (L-1-(b-1))=(q b+carry q (L-1-b))/10:=by
    have he:=(folded_carry_transition q L b (by dsimp [b];omega) ha.2.2.2.1).2
    rwa [show L-b=L-1-(b-1) by dsimp [b];omega] at he
  have hNext:loDigit q b=9:=by
    have he:=grow18_digits q L b ha (by dsimp [b];omega) (by dsimp [b];omega) hg
      (by have he:=hRun (n-1) (by omega);simpa only [b,show a+(n-1)=a+n-1 by omega] using he)
    exact he.1
  unfold loDigit at hNext
  have hB2:=ha.2.2.1 b (by dsimp [b];omega)
  have hB3:=carry_bounded q L ha.2.2.1 (L-1-b) (by omega)
  have hRight:q b=c:=by dsimp [c] at *;omega
  refine ⟨c,hC,?_⟩
  intro j hj
  by_cases h0:j=0
  · subst j;simpa using hLeft
  · by_cases hN:j=n
    · subst j
      rwa [show a-1+n=b by dsimp [b];omega]
    · have he:=hR (j-1) (by omega)
      rwa [show a+(j-1)=a-1+j by omega] at he

#print axioms adjacent_both_nine
#print axioms flat18_parent
#print axioms grow18_parent
end Fusion196.ResetRawHigh

namespace Fusion196.ResetRawHigh
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option warningAsError true

def LeftRun (q:Nat→Nat) (L a n x:Nat):Prop :=
  a≤L/2 ∧ a+n≤L ∧ 3≤n ∧ RunAt q a n x

theorem outer_growth_small (q:Nat→Nat) (L:Nat) (ha:Admissible L q)
    (hG:carry q L=1):nextColumns q L 0≤10:=by
  have he:=folded_emission_overflow q L 0 ha.1 hG
  simp only [Nat.sub_zero] at he
  rw [he]
  simp [extended,hG]
  omega

theorem left_parent (q:Nat→Nat) (L a n:Nat) (ha:Admissible L q)
    (h:LeftRun (nextColumns q L) (nextWidth q L) a n 18):
    ∃b m,b+m=a+n ∧ n≤m ∧ (LeftRun q L b m 18 ∨ LeftRun q L b m 9):=by
  have hg:=carry_bounded q L ha.2.2.1 L (by omega)
  rcases (show carry q L=0∨carry q L=1 by omega) with hF|hG
  · have hW:nextWidth q L=L:=by simp [nextWidth,hF]
    rw [hW] at h
    obtain ⟨h9,_,_⟩ | ⟨h18,_,_⟩:=flat18_parent q L a n ha h.2.1 (by have:=h.2.2.1;omega) hF h.2.2.2
    · exact ⟨a,n,rfl,Nat.le_refl _,Or.inr ⟨h.1,h.2.1,h.2.2.1,h9⟩⟩
    · exact ⟨a,n,rfl,Nat.le_refl _,Or.inl ⟨h.1,h.2.1,h.2.2.1,h18⟩⟩
  · have hW:nextWidth q L=L+1:=by simp [nextWidth,hG]
    have hSmall:=outer_growth_small q L ha hG
    have hNext:=NormalizationBridge.admissible_next q L ha
    have ha0:0<a:=by
      by_cases e:a=0
      · subst a
        have he:=h.2.2.2 0 (by have:=h.2.2.1;omega)
        simp only [Nat.zero_add] at he
        omega
      · omega
    have hFit:a+n≤L:=by
      by_cases e:a+n=L+1
      · have he:=h.2.2.2 (n-1) (by have:=h.2.2.1;omega)
        rw [show a+(n-1)=L by have:=h.2.2.1;omega] at he
        have hs:=hNext.2.2.2.1 0 (by rw [hW];omega)
        rw [show nextWidth q L-1-0=L by rw [hW];omega,he] at hs
        omega
      · have hB:=h.2.1
        rw [hW] at hB
        omega
    obtain ⟨c,hC,hR⟩:=grow18_parent q L a n ha ha0 hFit h.2.2.1 hG h.2.2.2
    have hb:a-1≤L/2:=by
      have he:=h.1
      rw [hW] at he
      omega
    refine ⟨a-1,n+1,by omega,by omega,?_⟩
    rcases hC with rfl|rfl
    · right
      exact ⟨hb,by omega,by have:=h.2.2.1;omega,hR⟩
    · left
      exact ⟨hb,by omega,by have:=h.2.2.1;omega,hR⟩

def W (q:Nat→Nat) (L t:Nat):Nat:=(iterPairs q L t).1
def R (q:Nat→Nat) (L t:Nat):Nat→Nat:=(iterPairs q L t).2

theorem ancestry (q:Nat→Nat) (L T a n:Nat) (ha:Admissible L q)
    (h:LeftRun (R q L T) (W q L T) a n 18):
    (∃b m,LeftRun q L b m 18 ∧ b+m=a+n ∧ n≤m) ∨
    ∃s b m c k,s<T ∧ LeftRun (R q L s) (W q L s) b m 9 ∧
      LeftRun (R q L (s+1)) (W q L (s+1)) c k 18 ∧
      b+m=a+n ∧ n≤m:=by
  induction T generalizing a n with
  |zero=>exact Or.inl ⟨a,n,h,rfl,Nat.le_refl _⟩
  |succ T ih=>
    have hAd:Admissible (W q L T) (R q L T):=iterPairs_admissible q L T ha
    obtain ⟨b,m,hEnd,hLen,hP⟩:=left_parent (R q L T) (W q L T) a n hAd h
    rcases hP with h18|h9
    · rcases ih b m h18 with ⟨c,k,hC,hE,hK⟩|⟨s,c,k,d,l,hs,hC,hD,hE,hK⟩
      · exact Or.inl ⟨c,k,hC,hE.trans hEnd,by omega⟩
      · exact Or.inr ⟨s,c,k,d,l,by omega,hC,hD,hE.trans hEnd,by omega⟩
    · exact Or.inr ⟨T,b,m,a,n,by omega,h9,h,hEnd,hLen⟩

theorem distant_high_birth (q:Nat→Nat) (L T a n B:Nat) (ha:Admissible L q)
    (hBound:∀b m,LeftRun q L b m 18→b+m≤B)
    (hFar:B<a+n)
    (h:LeftRun (R q L T) (W q L T) a n 18):
    ∃s b m c k,s<T ∧ LeftRun (R q L s) (W q L s) b m 9 ∧
      LeftRun (R q L (s+1)) (W q L (s+1)) c k 18 ∧
      b+m=a+n ∧ n≤m:=by
  rcases ancestry q L T a n ha h with ⟨b,m,hP,hEnd,_⟩|hBirth
  · have :=hBound b m hP
    omega
  · exact hBirth

#print axioms left_parent
#print axioms ancestry
#print axioms distant_high_birth
end Fusion196.ResetRawHigh
