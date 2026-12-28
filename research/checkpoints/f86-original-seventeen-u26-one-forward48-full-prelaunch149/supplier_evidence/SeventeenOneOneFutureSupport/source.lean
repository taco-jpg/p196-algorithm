import P196.Foundations.LychrelDigitSums
namespace P196.Research.SeventeenOneOneFutureSupport
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h


private theorem bad_emission (x z b c : Nat)
    (hx : x=7 ∨ x=8 ∨ x=12 ∨ x=13 ∨ x=17) (hb : b≤1) (hc : c≤1)
    (hz : z=(x+1)%10+(x+b)%10)
    (hs : (z+1)%10+(z+c)%10≤9) : False := by
  have bb : b=0 ∨ b=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases bb with rfl | rfl <;> rcases cb with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hs <;> omega

private theorem support_of_exclusions (y : Nat) (hy : y≤18)
    (hn : ¬ (y=0 ∨ y=4 ∨ y=5 ∨ y=9 ∨ y=13 ∨ y=14 ∨ y=18)) :
    y=1 ∨ y=2 ∨ y=3 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=15 ∨ y=16 ∨ y=17 := by omega

private theorem next_support_scalar (y k x z b c d : Nat)
    (hy : y≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (hk : k=(y+d)/10)
    (hx : x=(y+1)%10+(17+k)%10)
    (hz : z=(x+1)%10+(x+b)%10)
    (hs : (z+1)%10+(z+c)%10≤9) :
    y=1 ∨ y=2 ∨ y=3 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=15 ∨ y=16 ∨ y=17 := by
  have notBad : ¬ (y=0 ∨ y=4 ∨ y=5 ∨ y=9 ∨ y=13 ∨ y=14 ∨ y=18) := by
    intro bad
    apply bad_emission x z b c ?_ hb hc hz hs
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have kk : k=0 := by
        clear hx hz hs hb hc
        omega
      have xx : x=8 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
      exact Or.inr (Or.inl xx)
    · have kk : k=0 := by
        clear hx hz hs hb hc
        omega
      have xx : x=12 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
      exact Or.inr (Or.inr (Or.inl xx))
    · have kk : k=0 := by
        clear hx hz hs hb hc
        omega
      have xx : x=13 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
      exact Or.inr (Or.inr (Or.inr (Or.inl xx)))
    · have kk : k=0 ∨ k=1 := by
        clear hx hz hs hb hc
        omega
      rcases kk with kk | kk
      · have xx : x=7 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
        exact Or.inl xx
      · have xx : x=8 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
        exact Or.inr (Or.inl xx)
    · have kk : k=1 := by
        clear hx hz hs hb hc
        omega
      have xx : x=12 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
      exact Or.inr (Or.inr (Or.inl xx))
    · have kk : k=1 := by
        clear hx hz hs hb hc
        omega
      have xx : x=13 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
      exact Or.inr (Or.inr (Or.inr (Or.inl xx)))
    · have kk : k=1 := by
        clear hx hz hs hb hc
        omega
      have xx : x=17 := by simpa only [kk,Nat.reduceAdd,Nat.reduceMod] using hx
      exact Or.inr (Or.inr (Or.inr (Or.inr (xx))))
  exact support_of_exclusions y hy notBad

theorem future_seventeen_one_one_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=17)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    q (i+1)=1 ∨ q (i+1)=2 ∨ q (i+1)=3 ∨ q (i+1)=6 ∨ q (i+1)=7 ∨ q (i+1)=8 ∨ q (i+1)=10 ∨ q (i+1)=11 ∨ q (i+1)=12 ∨ q (i+1)=15 ∨ q (i+1)=16 ∨ q (i+1)=17 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change carry B (i+1)=1 at hBl
  change carry C (i+1)=1 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have ql1 : carry q (i+1)=1 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,hqi]
    omega
  have hk : carry q (L-(i+1))=(q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using row_high q L (i+1) hq hi
  have be : B (i+1)=(q (i+1)+1)%10+(17+carry q (L-(i+1)))%10 := by
    simpa only [B,hqi,ql1] using row_grow q L i hq hi hg
  have ce : C (i+1)=(B (i+1)+1)%10+(B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,Nat.add_assoc,Nat.reduceAdd,hBl] using row_ng B (L+1) (i+1) hB (by omega) hB0
  have small : (C (i+1)+1)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have hs : nextColumns C (L+1) (i+1)≤9 := hsmall (i+1) (by omega)
    rw [row_ng C (L+1) (i+1) hC (by omega) hC0] at hs
    simpa only [Nat.add_assoc,Nat.reduceAdd,hCl] using hs
  exact next_support_scalar (q (i+1)) (carry q (L-(i+1))) (B (i+1)) (C (i+1))
    (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2))) (carry q (L-(i+2)))
    (hq.2.2.1 (i+1) hi)
    (row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _))
    (row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _))
    (row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)) hk be ce small


#print axioms future_seventeen_one_one_next_support
end P196.Research.SeventeenOneOneFutureSupport
