import P196.Foundations.LychrelDigitSums
namespace P196.Research.ThreeTwelveFutureFrame
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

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

private theorem small_double_ports (x z b c : Nat)
    (hxlo : 2≤x) (hb : b≤1)
    (hx : (x+b)/10=0) (ez : z=(x+1)%10+(x+b)%10)
    (hz : (z+c)/10=0) (hd : (z+1)%10+(z+c)%10≤9) :
    (x=4 ∨ x=9) ∧ z=9 ∧ b=0 ∧ c=0 := by
  have xhi : x≤9 := by omega
  have zhi : z≤9 := by omega
  have xb : x+b<10 := by omega
  have zc : z+c<10 := by omega
  by_cases x8 : x≤8
  · have xp : x+1<10 := by omega
    rw [Nat.mod_eq_of_lt xp,Nat.mod_eq_of_lt xb] at ez
    have z9 : z=9 := by
      by_cases z8 : z≤8
      · have zp : z+1<10 := by omega
        rw [Nat.mod_eq_of_lt zp,Nat.mod_eq_of_lt zc] at hd
        omega
      · omega
    have x4 : x=4 := by omega
    exact ⟨Or.inl x4,z9,by omega,by omega⟩
  · have x9 : x=9 := by omega
    have b0 : b=0 := by omega
    have z9 : z=9 := by simpa only [x9,b0,Nat.reduceAdd,Nat.reduceMod] using ez
    exact ⟨Or.inr x9,z9,b0,by omega⟩

private theorem q_ports (q k d x : Nat)
    (hq : q≤18) (hk : k≤1) (hd : d≤1)
    (ek : k=(q+d)/10)
    (ex : x=q%10+3+k ∨ x=(q+1)%10+2+k)
    (hx : x=4 ∨ x=9) :
    (q=1 ∧ x=4) ∨ (q=6 ∧ x=9) ∨ (q=10 ∧ x=4) ∨ (q=15 ∧ x=9) := by
  have qcases : q≤8 ∨ q=9 ∨ (10≤q ∧ q≤18) := by omega
  rcases qcases with q8 | q9 | q10
  · have qm : q%10=q := Nat.mod_eq_of_lt (by omega)
    have qpm : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
    have k0 : k=0 := by omega
    rcases ex with e | e
    · rw [qm,k0] at e
      omega
    · rw [qpm,k0] at e
      omega
  · simp only [q9,Nat.reduceAdd,Nat.reduceMod] at ex
    omega
  · have qm : q%10=q-10 := by omega
    have qpm : (q+1)%10=q-9 := by omega
    have k1 : k=1 := by omega
    rcases ex with e | e
    · rw [qm,k1] at e
      omega
    · rw [qpm,k1] at e
      omega

theorem future_three_twelve_next_frame
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=3 ∨ q i=12)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=0)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=0) :
    nextColumns (nextColumns q L) (L+1) (i+1)=9 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=1 ∧
    carry (nextColumns q L) ((L+1)-(i+2))=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=0 ∧
    ((q (i+1)=1 ∧ nextColumns q L (i+1)=4 ∧ carry (nextColumns q L) (i+2)=0) ∨
     (q (i+1)=6 ∧ nextColumns q L (i+1)=9 ∧ carry (nextColumns q L) (i+2)=1) ∨
     (q (i+1)=10 ∧ nextColumns q L (i+1)=4 ∧ carry (nextColumns q L) (i+2)=0) ∨
     (q (i+1)=15 ∧ nextColumns q L (i+1)=9 ∧ carry (nextColumns q L) (i+2)=1)) := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change carry B (i+1)=1 at hBl
  change carry C (i+1)=1 at hCl
  change carry B ((L+1)-(i+1))=0 at hBh
  change carry C ((L+1)-(i+1))=0 at hCh
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have ql0 := row_bit q L i hq (by omega)
  have qk := row_bit q L (L-(i+1)) hq (Nat.sub_le _ _)
  have qd := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qmax : q (i+1)≤18 := hq.2.2.1 (i+1) hi
  have ek := row_high q L (i+1) hq hi
  simp only [Nat.add_assoc,Nat.reduceAdd] at ek
  have eg := row_grow q L i hq hi hg
  change B (i+1)=(q (i+1)+carry q (i+1))%10+(q i+carry q (L-(i+1)))%10 at eg
  have eb : B (i+1)=q (i+1)%10+3+carry q (L-(i+1)) ∨
      B (i+1)=(q (i+1)+1)%10+2+carry q (L-(i+1)) := by
    rcases hqi with qi | qi
    · have ql1 : carry q (i+1)=0 := by rw [row_low q i,qi]; omega
      have small : 3+carry q (L-(i+1))<10 := by omega
      simp only [qi,ql1,Nat.add_zero,Nat.mod_eq_of_lt small] at eg
      exact Or.inl (by omega)
    · have ql1 : carry q (i+1)=1 := by rw [row_low q i,qi]; omega
      have rem : (12+carry q (L-(i+1)))%10=2+carry q (L-(i+1)) := by omega
      simp only [qi,ql1,rem] at eg
      exact Or.inr (by omega)
  have xlo : 2≤B (i+1) := by rcases eb with e | e <;> omega
  have xb := row_high B (L+1) (i+1) hB (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd,hBh] at xb
  have zc := row_high C (L+1) (i+1) hC (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd,hCh] at zc
  have ez := row_ng B (L+1) (i+1) hB (by omega) hB0
  change C (i+1)=(B (i+1)+carry B (i+1))%10+
      (B (i+1)+carry B ((L+1)-((i+1)+1)))%10 at ez
  simp only [Nat.add_assoc,Nat.reduceAdd,hBl] at ez
  have sd : nextColumns C (L+1) (i+1)≤9 := hsmall (i+1) (by omega)
  rw [row_ng C (L+1) (i+1) hC (by omega) hC0] at sd
  simp only [Nat.add_assoc,Nat.reduceAdd,hCl] at sd
  have bb := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  obtain ⟨xs,z9,b0,c0⟩ := small_double_ports (B (i+1)) (C (i+1))
    (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2))) xlo bb xb.symm ez zc.symm sd
  have qp := q_ports (q (i+1)) (carry q (L-(i+1))) (carry q (L-(i+2)))
    (B (i+1)) qmax qk qd ek eb xs
  have cl2 : carry C (i+2)=1 := by
    simpa only [Nat.add_assoc,z9,hCl,Nat.reduceAdd,Nat.reduceDiv] using row_low C (i+1)
  have bl2 := row_low B (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd,hBl] at bl2
  refine ⟨z9,cl2,b0,c0,?_⟩
  rcases qp with h | h | h | h
  · exact Or.inl ⟨h.1,h.2,by simpa only [h.2,Nat.reduceAdd,Nat.reduceDiv] using bl2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2,by simpa only [h.2,Nat.reduceAdd,Nat.reduceDiv] using bl2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2,by simpa only [h.2,Nat.reduceAdd,Nat.reduceDiv] using bl2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2,by simpa only [h.2,Nat.reduceAdd,Nat.reduceDiv] using bl2⟩))

#print axioms future_three_twelve_next_frame
end P196.Research.ThreeTwelveFutureFrame
