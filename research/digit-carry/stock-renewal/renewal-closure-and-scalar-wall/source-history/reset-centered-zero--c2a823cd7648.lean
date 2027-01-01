import P196.Foundations.LychrelDigitSums
namespace Fusion196.ResetCenteredZero
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option maxHeartbeats 2500000

def RunAt (q:Nat→Nat) (a n x:Nat):Prop:=∀j,j<n→q (a+j)=x
def loDigit (q:Nat→Nat) (i:Nat):Nat:=(q i+carry q i)%10
def hiDigit (q:Nat→Nat) (L i:Nat):Nat:=(q i+carry q (L-1-i))%10

def BothZero (q:Nat→Nat) (L i:Nat):Prop:=loDigit q i=0∧hiDigit q L i=0

theorem both_zero_choice (q:Nat→Nat) (L i:Nat) (ha:Admissible L q) (hi:i<L)
    (h:BothZero q L i):
    (q i=10∧carry q i=0∧carry q (L-1-i)=0)∨
    (q i=9∧carry q i=1∧carry q (L-1-i)=1)∨
    (q i=0∧carry q i=0∧carry q (L-1-i)=0):=by
  have h0:=carry_bounded q L ha.2.2.1 i (by omega)
  have h1:=carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  have hb:=ha.2.2.1 i hi
  unfold BothZero loDigit hiDigit at h
  omega

/-- Adjacent source pairs with both normalized decimal digits0
cannot be q10 (isolated switching case), nor change between q9 and q0. -/
theorem adjacent_both_zero (q:Nat→Nat) (L i:Nat) (ha:Admissible L q)
    (hi:i+1<L) (h0:BothZero q L i) (h1:BothZero q L (i+1)):
    q i=q (i+1)∧(q i=9∨q i=0) := by
  have hA:=both_zero_choice q L i ha (by omega) h0
  have hB:=both_zero_choice q L (i+1) ha hi h1
  have hL:carry q (i+1)=(q i+carry q i)/10:=rfl
  have hH:carry q (L-1-i)=(q (i+1)+carry q (L-1-(i+1)))/10:=by
    have he:=(folded_carry_transition q L (i+1) hi ha.2.2.2.1).2
    rwa [show L-(i+1)=L-1-i by omega] at he
  omega

theorem pure_both_zero (q:Nat→Nat) (L a n:Nat) (ha:Admissible L q)
    (hFit:a+n≤L) (hn:2≤n) (h:∀j,j<n→BothZero q L (a+j)):
    (q a=9∨q a=0)∧RunAt q a n (q a) := by
  have h0:=adjacent_both_zero q L a ha (by omega)
    (by simpa using h 0 (by omega)) (h 1 (by omega))
  refine ⟨h0.2,?_⟩
  intro j
  induction j with
  | zero=>intro _;simp
  | succ j ih=>
    intro hj
    have hPrev:=ih (by omega)
    have hA:=adjacent_both_zero q L (a+j) ha (by omega) (h j (by omega))
      (by simpa only [Nat.add_assoc] using h (j+1) hj)
    rw [show a+(j+1)=a+j+1 by omega,←hA.1,hPrev]

theorem flat0_both_zero (q:Nat→Nat) (L i:Nat) (ha:Admissible L q)
    (hi:i<L) (hf:carry q L=0) (h:nextColumns q L i=0):
    BothZero q L i:=by
  have he:=folded_emission_no_overflow q L i hi ha.2.2.2.1 hf
  rw [h] at he
  unfold BothZero loDigit hiDigit
  omega

/-- Exact flat inverse: a genuine length≥2 zero stock is born
from matched11 nines, or inherited from matched00 zeros. -/
theorem flat0_parent (q:Nat→Nat) (L a n:Nat) (ha:Admissible L q)
    (hFit:a+n≤L) (hn:2≤n) (hf:carry q L=0)
    (hRun:RunAt (nextColumns q L) a n 0):
    (RunAt q a n 9∧carry q a=1∧carry q (L-a)=1)∨
    (RunAt q a n 0∧carry q a=0∧carry q (L-a)=0) := by
  have hBoth(j:Nat)(hj:j<n):BothZero q L (a+j):=
    flat0_both_zero q L (a+j) ha (by omega) hf (hRun j hj)
  obtain ⟨hC,hR⟩:=pure_both_zero q L a n ha hFit hn hBoth
  have hA:BothZero q L a:=by simpa using hBoth 0 (by omega)
  have hChoice:=both_zero_choice q L a ha (by omega) hA
  have hH:carry q (L-a)=(q a+carry q (L-1-a))/10:=
    (folded_carry_transition q L a (by omega) ha.2.2.2.1).2
  rcases hC with h9|h18
  · left
    rw [h9] at hR
    exact ⟨hR,by omega,by omega⟩
  · right
    rw [h18] at hR
    exact ⟨hR,by omega,by omega⟩

theorem grow0_digits (q:Nat→Nat) (L i:Nat) (ha:Admissible L q)
    (hi:0<i) (hI:i<L) (hg:carry q L=1)
    (h:nextColumns q L i=0):
    loDigit q i=0∧hiDigit q L (i-1)=0 := by
  have hd:=folded_delay_update q L (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega] at hd
  have he:=folded_emission_overflow q L i hI hg
  rw [h,hd] at he
  unfold loDigit hiDigit
  omega

/-- Exact growth inverse of a length≥3 zero block: its source is
one cell longer, all9 or all0. In particular, a source nine cannot occur at the true odd source center. -/
theorem grow0_parent (q:Nat→Nat) (L a n:Nat) (ha:Admissible L q)
    (ha0:0<a) (hFit:a+n≤L) (hn:3≤n) (hg:carry q L=1)
    (hRun:RunAt (nextColumns q L) a n 0):
    ∃c,(c=9∨c=0)∧RunAt q (a-1) (n+1) c := by
  have hBoth(j:Nat)(hj:j<n-1):BothZero q L (a+j):=by
    have h0:=grow0_digits q L (a+j) ha (by omega) (by omega) hg (hRun j (by omega))
    have h1:=grow0_digits q L (a+(j+1)) ha (by omega) (by omega) hg (hRun (j+1) (by omega))
    rw [show a+(j+1)-1=a+j by omega] at h1
    exact ⟨h0.1,h1.2⟩
  obtain ⟨hC,hR⟩:=pure_both_zero q L a (n-1) ha (by omega) (by omega) hBoth
  let c:=q a
  have hFirst:BothZero q L a:=by simpa using hBoth 0 (by omega)
  have hChoice:=both_zero_choice q L a ha (by omega) hFirst
  have hH:carry q (L-a)=(q a+carry q (L-1-a))/10:=
    (folded_carry_transition q L a (by omega) ha.2.2.2.1).2
  have hL:carry q a=(q (a-1)+carry q (a-1))/10:=by
    rw [←show a-1+1=a by omega];rfl
  have hPrev:hiDigit q L (a-1)=0:=by
    have he:=grow0_digits q L a ha ha0 (by omega) hg (by simpa using hRun 0 (by omega))
    exact he.2
  unfold hiDigit at hPrev
  rw [show L-1-(a-1)=L-a by omega] at hPrev
  have hB0:=ha.2.2.1 (a-1) (by omega)
  have hB1:=carry_bounded q L ha.2.2.1 (a-1) (by omega)
  have hLeft:q (a-1)=c:=by dsimp [c];omega
  let b:=a+n-1
  have hLast:BothZero q L (b-1):=by
    have he:=hBoth (n-2) (by omega)
    rwa [show a+(n-2)=b-1 by dsimp [b];omega] at he
  have hLastQ:q (b-1)=c:=by
    have he:=hR (n-2) (by omega)
    rwa [show a+(n-2)=b-1 by dsimp [b];omega] at he
  have hLastChoice:=both_zero_choice q L (b-1) ha (by dsimp [b];omega) hLast
  have hL2:carry q b=(q (b-1)+carry q (b-1))/10:=by rw [←show b-1+1=b by dsimp [b];omega];rfl
  have hH2:carry q (L-1-(b-1))=(q b+carry q (L-1-b))/10:=by
    have he:=(folded_carry_transition q L b (by dsimp [b];omega) ha.2.2.2.1).2
    rwa [show L-b=L-1-(b-1) by dsimp [b];omega] at he
  have hNext:loDigit q b=0:=by
    have he:=grow0_digits q L b ha (by dsimp [b];omega) (by dsimp [b];omega) hg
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

#print axioms adjacent_both_zero
#print axioms flat0_parent
#print axioms grow0_parent
end Fusion196.ResetCenteredZero

namespace Fusion196.ResetCenteredZero
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option warningAsError true

def Centered (q:Nat→Nat) (L a x:Nat):Prop :=
  3≤L-2*a ∧ RunAt q a (L-2*a) x

theorem centered_parent (q:Nat→Nat) (L a:Nat) (ha:Admissible L q)
    (h:Centered (nextColumns q L) (nextWidth q L) a 0):
    ∃b, (nextWidth q L)-2*a≤L-2*b ∧
      (Centered q L b 0 ∨ Centered q L b 9):=by
  have hNext:=NormalizationBridge.admissible_next q L ha
  have ha0:0<a:=by
    by_cases e:a=0
    · subst a
      have hz:=h.2 0 (by have :=h.1;omega)
      have hs:=hNext.2.1
      simp only [Nat.zero_add] at hz
      omega
    · omega
  have hg:=carry_bounded q L ha.2.2.1 L (by omega)
  rcases (show carry q L=0∨carry q L=1 by omega) with hF|hG
  · have hW:nextWidth q L=L:=by simp [nextWidth,hF]
    rw [hW] at h
    obtain ⟨h9,_,_⟩ | ⟨h0,_,_⟩ :=
      flat0_parent q L a (L-2*a) ha (by have:=h.1;omega) (by have:=h.1;omega) hF h.2
    · exact ⟨a,by rw [hW]; exact Nat.le_refl _,Or.inr ⟨h.1,h9⟩⟩
    · exact ⟨a,by rw [hW]; exact Nat.le_refl _,Or.inl ⟨h.1,h0⟩⟩
  · have hW:nextWidth q L=L+1:=by simp [nextWidth,hG]
    rw [hW] at h
    obtain ⟨c,hC,hR⟩:=grow0_parent q L a (L+1-2*a) ha ha0
      (by have:=h.1;omega) h.1 hG h.2
    have he:L-2*(a-1)=L+1-2*a+1:=by have:=h.1;omega
    rw [←he] at hR
    refine ⟨a-1,by rw [hW,he];omega,?_⟩
    rcases hC with rfl|rfl
    · right
      exact ⟨by rw [he];have:=h.1;omega,hR⟩
    · left
      exact ⟨by rw [he];have:=h.1;omega,hR⟩

theorem center_value (q:Nat→Nat) (L a x:Nat) (h:Centered q L a x):
    q (L/2)=x:=by
  have h1:=h.1
  have he:=h.2 (L/2-a) (by omega)
  rwa [show a+(L/2-a)=L/2 by omega] at he

theorem centered_nine_even (q:Nat→Nat) (L a:Nat) (ha:Admissible L q)
    (h:Centered q L a 9):
    L%2=0:=by
  have hx:=center_value q L a 9 h
  have h1:=h.1
  by_cases ho:L%2=1
  · have hc:=ha.2.2.2.2 (L/2) (by omega) (by omega)
    rw [hx] at hc
    omega
  · omega

def W (q:Nat→Nat) (L t:Nat):Nat:=(iterPairs q L t).1
def R (q:Nat→Nat) (L t:Nat):Nat→Nat:=(iterPairs q L t).2

theorem centered_ancestry (q:Nat→Nat) (L T a:Nat) (ha:Admissible L q)
    (h:Centered (R q L T) (W q L T) a 0):
    (∃b,Centered q L b 0 ∧ W q L T-2*a≤L-2*b) ∨
    ∃s b c,s<T ∧ Centered (R q L s) (W q L s) b 9 ∧
      (W q L s)%2=0 ∧ Centered (R q L (s+1)) (W q L (s+1)) c 0 ∧
      W q L T-2*a≤W q L s-2*b := by
  induction T generalizing a with
  |zero=>
    left
    exact ⟨a,h,Nat.le_refl _⟩
  |succ T ih=>
    have hAd:Admissible (W q L T) (R q L T):=iterPairs_admissible q L T ha
    have hNext:Centered (nextColumns (R q L T) (W q L T))
        (nextWidth (R q L T) (W q L T)) a 0:=h
    obtain ⟨b,hN,hB⟩:=centered_parent _ _ _ hAd hNext
    change W q L (T+1)-2*a≤W q L T-2*b at hN
    rcases hB with h0|h9
    · rcases ih b h0 with ⟨c,hC,hL⟩|⟨s,c,d,hs,hC,hEven,hD,hL⟩
      · exact Or.inl ⟨c,hC,by omega⟩
      · exact Or.inr ⟨s,c,d,by omega,hC,hEven,hD,by omega⟩
    · right
      exact ⟨T,b,a,by omega,h9,centered_nine_even _ _ _ hAd h9,h,hN⟩

theorem new_centered_zero (q:Nat→Nat) (L T a:Nat) (ha:Admissible L q)
    (hNot:q (L/2)≠0) (h:Centered (R q L T) (W q L T) a 0):
    ∃s b c,s<T ∧ Centered (R q L s) (W q L s) b 9 ∧
      (W q L s)%2=0 ∧ Centered (R q L (s+1)) (W q L (s+1)) c 0 ∧
      W q L T-2*a≤W q L s-2*b:=by
  rcases centered_ancestry q L T a ha h with ⟨b,hB,_⟩|hB
  · exact False.elim (hNot (center_value q L b 0 hB))
  · exact hB

theorem ordinary_terminal_centered (q:Nat→Nat) (L a:Nat) (ha:Admissible L q)
    (hEven:L%2=0) (hN:a+2≤L/2) (hRun:RunAt q a (L/2-a) 0):
    Centered q L a 0:=by
  refine ⟨by omega,?_⟩
  intro j hj
  by_cases hi:a+j<L/2
  · exact hRun j (by omega)
  · have hInv:a≤L-1-(a+j) ∧ L-1-(a+j)<L/2:=by omega
    have he:=ha.2.2.2.1 (a+j) (by omega)
    rw [he]
    have hz:=hRun (L-1-(a+j)-a) (by omega)
    rwa [show a+(L-1-(a+j)-a)=L-1-(a+j) by omega] at hz

theorem terminal_reset_requires_birth (q:Nat→Nat) (L T a:Nat) (ha:Admissible L q)
    (hNot:q (L/2)≠0)
    (hEven:W q L T%2=0) (hN:a+2≤W q L T/2)
    (hRun:RunAt (R q L T) a (W q L T/2-a) 0):
    ∃s b c,s<T ∧ Centered (R q L s) (W q L s) b 9 ∧
      (W q L s)%2=0 ∧ Centered (R q L (s+1)) (W q L (s+1)) c 0 ∧
      W q L T-2*a≤W q L s-2*b:=by
  exact new_centered_zero q L T a ha hNot
    (ordinary_terminal_centered _ _ _ (iterPairs_admissible q L T ha) hEven hN hRun)

#print axioms centered_parent
#print axioms centered_ancestry
#print axioms terminal_reset_requires_birth
end Fusion196.ResetCenteredZero
