import P196.BoundaryProfiles.TwoEndedBoundary.States

namespace PaperTwoEndedBoundary

open DecimalDigits FoldedDecimal Lychrel196 PaperSaturatedReturn

theorem embedWord_columns (n : Nat) (d : Nat → Nat) (L i : Nat) (hc : Canonical n d L) :
    columns (embedWord n d L hc) i=if i<L then columnSum d L i else 0 := by
  by_cases hi : i<L <;> simp [columns,embedWord,hi,columnSum,reflected]

def finiteHigh (d : Nat → Nat) (L i : Nat) : Nat := carry (columnSum d L) (L-i)

theorem finiteHigh_valid (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) :
    High (columns (embedWord n d L hc)) (finiteHigh d L) := by
  have hb := carry_bounded (columnSum d L) L (columnSum_bounded d L hc.2.1)
  refine ⟨fun i=>hb (L-i) (by omega),?_⟩
  intro i
  by_cases hi : i<L
  · have h1 : L-i=(L-1-i)+1 := by omega
    have h2 : L-(i+1)=L-1-i := by omega
    simp only [finiteHigh,embedWord_columns,if_pos hi,h1,h2,carry]
    rw [columnSum_symmetric d L i hi]
  · have h1 : L-i=0 := by omega
    have h2 : L-(i+1)=0 := by omega
    simp [finiteHigh,embedWord_columns,hi,h1,h2,carry]

theorem embedWord_forward (n : Nat) (d : Nat → Nat) (L i : Nat) (hc : Canonical n d L) :
    carry (columns (embedWord n d L hc)) i=
      if i≤L then carry (columnSum d L) i else 0 := by
  let q := columns (embedWord n d L hc)
  have hag : ∀ j,j<L → q j=columnSum d L j := by
    intro j hj
    simp only [q,embedWord_columns,if_pos hj]
  by_cases hi : i≤L
  · simp only [if_pos hi]
    exact forward_agree q (columnSum d L) L hag i hi
  · have hip : i-1+1=i := by omega
    have hq : q (i-1)=0 := by
      simp only [q,embedWord_columns,if_neg (by omega : ¬i-1<L)]
    have hb := carry_bounded q i (fun j _=>columns_bounded _ j) (i-1) (by omega)
    have he : carry q i=(q (i-1)+carry q (i-1))/10 := by
      have hh : carry q (i-1+1)=(q (i-1)+carry q (i-1))/10 := rfl
      simpa only [hip] using hh
    change carry q i=if i≤L then carry (columnSum d L) i else 0
    rw [if_neg hi,he,hq]
    omega

theorem embedWord_output (n : Nat) (d : Nat → Nat) (L i : Nat) (hc : Canonical n d L) :
    output (columns (embedWord n d L hc)) i=
      if i<L then output (columnSum d L) i
      else if i=L then carry (columnSum d L) L else 0 := by
  have hb := carry_bounded (columnSum d L) L (columnSum_bounded d L hc.2.1) L (by omega)
  rw [output,embedWord_columns,embedWord_forward]
  by_cases hi : i<L
  · simp only [if_pos hi,if_pos (by omega : i≤L),output]
  · simp only [if_neg hi]
    by_cases he : i=L
    · subst i
      simp only [if_pos (Nat.le_refl L),if_true,Nat.zero_add]
      omega
    · simp only [if_neg he,if_neg (by omega : ¬i≤L)]

theorem finite_emit_no_overflow (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (hz : carry (columnSum d L) L=0) :
    emit (embedWord n d L hc) (finiteHigh d L) (finiteHigh_valid n d L hc)=
      embedWord (step n) (output (columnSum d L)) L (canonical_next_no_overflow n d L hc hz) := by
  apply state_ext
  · funext i
    change output (columns (embedWord n d L hc)) i=if i<L then output (columnSum d L) i else 0
    rw [embedWord_output,hz]
    split <;> simp
  · funext i
    change highOutput (columns (embedWord n d L hc)) (finiteHigh d L) i=
      if i<L then output (columnSum d L) (L-1-i) else 0
    have hr : finiteHigh d L 0=0 := by simpa only [finiteHigh,Nat.sub_zero] using hz
    simp only [highOutput,hr,if_true,embedWord_columns]
    by_cases hi : i<L
    · simp only [if_pos hi,finiteHigh,output,show L-(i+1)=L-1-i by omega]
      rw [columnSum_symmetric d L i hi]
    · simp [hi,finiteHigh,show L-(i+1)=0 by omega,carry]

theorem finite_emit_overflow (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (ho : carry (columnSum d L) L=1) :
    emit (embedWord n d L hc) (finiteHigh d L) (finiteHigh_valid n d L hc)=
      embedWord (step n) (extended (columnSum d L) L) (L+1)
        (canonical_next_overflow n d L hc ho) := by
  apply state_ext
  · funext i
    change output (columns (embedWord n d L hc)) i=
      if i<L+1 then extended (columnSum d L) L i else 0
    rw [embedWord_output,ho]
    by_cases hi : i<L
    · simp [hi,show i<L+1 by omega,extended]
    · by_cases he : i=L
      · subst i
        simp [extended,ho]
      · simp [hi,he,show ¬i<L+1 by omega]
  · funext i
    change highOutput (columns (embedWord n d L hc)) (finiteHigh d L) i=
      if i<L+1 then extended (columnSum d L) L (L+1-1-i) else 0
    have hr : finiteHigh d L 0=1 := by simpa only [finiteHigh,Nat.sub_zero] using ho
    simp only [highOutput,hr,show ¬(1:Nat)=0 by decide,if_false,Nat.add_sub_cancel]
    by_cases hi0 : i=0
    · subst i
      simp [extended,ho]
    · simp only [if_neg hi0]
      by_cases hi : i<L+1
      · have him : i-1<L := by omega
        have hrfl : L-1-(i-1)=L-i := by omega
        simp only [if_pos hi,extended,if_pos (by omega : L-i<L),
          embedWord_columns,if_pos him,finiteHigh,output]
        rw [columnSum_symmetric d L (i-1) him,hrfl]
      · have him : ¬i-1<L := by omega
        simp only [if_neg hi,embedWord_columns,if_neg him,finiteHigh,
          show L-i=0 by omega,carry,Nat.zero_add,Nat.zero_mod]

theorem finite_emit_embedded (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) :
    Embedded (step n) (emit (embedWord n d L hc) (finiteHigh d L) (finiteHigh_valid n d L hc)) := by
  rcases actual_overflow_cases d L hc.2.1 with hz | ho
  · exact ⟨output (columnSum d L),L,canonical_next_no_overflow n d L hc hz,
      (finite_emit_no_overflow n d L hc hz).symm⟩
  · exact ⟨extended (columnSum d L) L,L+1,canonical_next_overflow n d L hc ho,
      (finite_emit_overflow n d L hc ho).symm⟩

def FiniteStep (s t : State) : Prop := ∃ n,0<n ∧ Embedded n s ∧ Embedded (step n) t

theorem finite_step_high (s t : State) (h : FiniteStep s t) :
    ∃ r,∃ hr : High (columns s) r,emit s r hr=t := by
  obtain ⟨n,_,⟨d,L,hc,rfl⟩,ht⟩:=h
  exact ⟨finiteHigh d L,finiteHigh_valid n d L hc,
    embedded_unique (step n) _ t (finite_emit_embedded n d L hc) ht⟩

end PaperTwoEndedBoundary
