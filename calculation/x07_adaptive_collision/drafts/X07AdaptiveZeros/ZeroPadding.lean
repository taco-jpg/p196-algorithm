import P196.X07AdaptiveZeros.ZeroInsertion

/-! Symmetric insertion of two zero blocks into the same paired row.
The two actual zero-carry cuts preserve normalization. In the overflow
branch, the high insertion slides past one zero output digit, so the
target cut is measured using the actual new width. -/
namespace X07AdaptiveZeros.ZeroPadding

open DecimalDigits FoldedDecimal
open ZeroInsertion (insertZeros)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def symmetricPad (q : Nat → Nat) (L p d : Nat) : Nat → Nat :=
  insertZeros (insertZeros q p d) (L-p+d) d

theorem pad_low (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hi : i<p) :
    symmetricPad q L p d i=q i := by
  have hh : i<L-p+d := by omega
  simp only [symmetricPad,insertZeros,if_pos hh,if_pos hi]

private theorem pad_first_zero (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hlo : p≤i) (hhi : i<p+d) :
    symmetricPad q L p d i=0 := by
  have hh : i<L-p+d := by omega
  have hn : ¬i<p := by omega
  simp only [symmetricPad,insertZeros,if_pos hh,if_neg hn,if_pos hhi]

private theorem pad_middle_index (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hlo : p+d≤i) (hhi : i<L-p+d) :
    symmetricPad q L p d i=q (i-d) := by
  have hn : ¬i<p := by omega
  have hn' : ¬i<p+d := by omega
  simp only [symmetricPad,insertZeros,if_pos hhi,if_neg hn,if_neg hn']

theorem pad_middle (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hlo : p≤i) (hhi : i<L-p) :
    symmetricPad q L p d (i+d)=q i := by
  have h := pad_middle_index q L p d (i+d) hsep (by omega) (by omega)
  simpa only [Nat.add_sub_cancel] using h

private theorem pad_second_zero (q : Nat → Nat) (L p d i : Nat)
    (hlo : L-p+d≤i) (hhi : i<L-p+2*d) :
    symmetricPad q L p d i=0 := by
  have hn : ¬i<L-p+d := by omega
  have hh : i<L-p+d+d := by omega
  simp only [symmetricPad,insertZeros,if_neg hn,if_pos hh]

private theorem pad_high_index (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hi : L-p+2*d≤i) :
    symmetricPad q L p d i=q (i-2*d) := by
  have hn : ¬i<L-p+d := by omega
  have hn' : ¬i<L-p+d+d := by omega
  have hl : ¬i-d<p := by omega
  have hl' : ¬i-d<p+d := by omega
  have he : i-d-d=i-2*d := by omega
  simp only [symmetricPad,insertZeros,if_neg hn,if_neg hn',
    if_neg hl,if_neg hl',he]

theorem pad_high (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hi : L-p≤i) :
    symmetricPad q L p d (i+2*d)=q i := by
  have h := pad_high_index q L p d (i+2*d) hsep (by omega)
  simpa only [Nat.add_sub_cancel] using h

private theorem insert_carry_at (q : Nat → Nat) (k d i : Nat)
    (hcut : carry q k=0) (hi : k+d≤i) :
    carry (insertZeros q k d) i=carry q (i-d) := by
  have h := ZeroInsertion.carry_after q k d (i-(k+d)) hcut
  have he : k+d+(i-(k+d))=i := by omega
  have he' : k+(i-(k+d))=i-d := by omega
  simpa only [he,he'] using h

private theorem insert_output_all (q : Nat → Nat) (k d : Nat)
    (hcut : carry q k=0) :
    output (insertZeros q k d)=insertZeros (output q) k d := by
  funext i
  change output (insertZeros q k d) i=
    (if i<k then output q i else if i<k+d then 0 else output q (i-d))
  by_cases hbefore : i<k
  · rw [if_pos hbefore]
    exact ZeroInsertion.output_before q k d i hbefore
  rw [if_neg hbefore]
  by_cases hmiddle : i<k+d
  · rw [if_pos hmiddle]
    exact ZeroInsertion.output_middle q k d i hcut (by omega) hmiddle
  rw [if_neg hmiddle]
  have h := ZeroInsertion.output_after q k d (i-(k+d)) hcut
  have he : k+d+(i-(k+d))=i := by omega
  have he' : k+(i-(k+d))=i-d := by omega
  simpa only [he,he'] using h

theorem carry_low (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hi : i≤p) :
    carry (symmetricPad q L p d) i=carry q i := by
  change carry (insertZeros (insertZeros q p d) (L-p+d) d) i=carry q i
  rw [ZeroInsertion.carry_before _ (L-p+d) d i (by omega),
    ZeroInsertion.carry_before q p d i hi]

theorem carry_middle (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hcut : carry q p=0)
    (hlo : p≤i) (hhi : i≤L-p) :
    carry (symmetricPad q L p d) (i+d)=carry q i := by
  change carry (insertZeros (insertZeros q p d) (L-p+d) d) (i+d)=carry q i
  rw [ZeroInsertion.carry_before _ (L-p+d) d (i+d) (by omega),
    insert_carry_at q p d (i+d) hcut (by omega),Nat.add_sub_cancel]

private theorem second_cut (q : Nat → Nat) (L p d : Nat)
    (hsep : 2*p≤L) (hleft : carry q p=0) (hright : carry q (L-p)=0) :
    carry (insertZeros q p d) (L-p+d)=0 := by
  rw [insert_carry_at q p d (L-p+d) hleft (by omega),Nat.add_sub_cancel]
  exact hright

theorem carry_high (q : Nat → Nat) (L p d i : Nat)
    (hsep : 2*p≤L) (hleft : carry q p=0) (hright : carry q (L-p)=0)
    (hi : L-p≤i) :
    carry (symmetricPad q L p d) (i+2*d)=carry q i := by
  have hc := second_cut q L p d hsep hleft hright
  have h := insert_carry_at (insertZeros q p d) (L-p+d) d (i+2*d) hc (by omega)
  have he : i+2*d-d=i+d := by omega
  rw [he,insert_carry_at q p d (i+d) hleft (by omega),Nat.add_sub_cancel] at h
  exact h

private theorem pad_output (q : Nat → Nat) (L p d : Nat)
    (hsep : 2*p≤L) (hleft : carry q p=0) (hright : carry q (L-p)=0) :
    output (symmetricPad q L p d)=symmetricPad (output q) L p d := by
  have hc := second_cut q L p d hsep hleft hright
  change output (insertZeros (insertZeros q p d) (L-p+d) d)=
    insertZeros (insertZeros (output q) p d) (L-p+d) d
  rw [insert_output_all _ (L-p+d) d hc,insert_output_all q p d hleft]

theorem pad_congr_upto (f g : Nat → Nat) (L p d : Nat)
    (hsep : 2*p≤L) (he : ∀ i, i<L → f i=g i)
    (i : Nat) (hi : i<L+2*d) :
    symmetricPad f L p d i=symmetricPad g L p d i := by
  by_cases h0 : i<p
  · rw [pad_low f L p d i hsep h0,pad_low g L p d i hsep h0]
    exact he i (by omega)
  by_cases h1 : i<p+d
  · rw [pad_first_zero f L p d i hsep (by omega) h1,
      pad_first_zero g L p d i hsep (by omega) h1]
  by_cases h2 : i<L-p+d
  · rw [pad_middle_index f L p d i hsep (by omega) h2,
      pad_middle_index g L p d i hsep (by omega) h2]
    exact he (i-d) (by omega)
  by_cases h3 : i<L-p+2*d
  · rw [pad_second_zero f L p d i (by omega) h3,
      pad_second_zero g L p d i (by omega) h3]
  rw [pad_high_index f L p d i hsep (by omega),
    pad_high_index g L p d i hsep (by omega)]
  exact he (i-2*d) (by omega)

theorem column_sum_pad (f : Nat → Nat) (L p d : Nat)
    (hsep : 2*p≤L) (i : Nat) (hi : i<L+2*d) :
    columnSum (symmetricPad f L p d) (L+2*d) i=
      symmetricPad (columnSum f L) L p d i := by
  let j := L+2*d-1-i
  change symmetricPad f L p d i+symmetricPad f L p d j=_
  by_cases h0 : i<p
  · rw [pad_low f L p d i hsep h0,
      pad_high_index f L p d j hsep (by dsimp [j]; omega),
      pad_low (columnSum f L) L p d i hsep h0]
    have he : j-2*d=L-1-i := by dsimp [j]; omega
    change f i+f (j-2*d)=f i+f (L-1-i)
    rw [he]
  by_cases h1 : i<p+d
  · rw [pad_first_zero f L p d i hsep (by omega) h1,
      pad_second_zero f L p d j (by dsimp [j]; omega) (by dsimp [j]; omega),
      pad_first_zero (columnSum f L) L p d i hsep (by omega) h1]
  by_cases h2 : i<L-p+d
  · rw [pad_middle_index f L p d i hsep (by omega) h2,
      pad_middle_index f L p d j hsep (by dsimp [j]; omega) (by dsimp [j]; omega),
      pad_middle_index (columnSum f L) L p d i hsep (by omega) h2]
    have he : j-d=L-1-(i-d) := by dsimp [j]; omega
    change f (i-d)+f (j-d)=f (i-d)+f (L-1-(i-d))
    rw [he]
  by_cases h3 : i<L-p+2*d
  · rw [pad_second_zero f L p d i (by omega) h3,
      pad_first_zero f L p d j hsep (by dsimp [j]; omega) (by dsimp [j]; omega),
      pad_second_zero (columnSum f L) L p d i (by omega) h3]
  rw [pad_high_index f L p d i hsep (by omega),
    pad_low f L p d j hsep (by dsimp [j]; omega),
    pad_high_index (columnSum f L) L p d i hsep (by omega)]
  have he : j=L-1-(i-2*d) := by dsimp [j]; omega
  change f (i-2*d)+f j=f (i-2*d)+f (L-1-(i-2*d))
  rw [he]

private theorem pad_extended (q : Nat → Nat) (L p d : Nat)
    (hsep : 2*p≤L) (hleft : carry q p=0) (hright : carry q (L-p)=0) :
    extended (symmetricPad q L p d) (L+2*d)=symmetricPad (extended q L) L p d := by
  funext i
  change (if i<L+2*d then output (symmetricPad q L p d) i
    else carry (symmetricPad q L p d) (L+2*d))=symmetricPad (extended q L) L p d i
  by_cases hi : i<L+2*d
  · rw [if_pos hi,pad_output q L p d hsep hleft hright]
    exact pad_congr_upto (output q) (extended q L) L p d hsep
      (fun j hj => by simp only [extended,if_pos hj]) i hi
  rw [if_neg hi,carry_high q L p d L hsep hleft hright (by omega),
    pad_high_index (extended q L) L p d i hsep (by omega)]
  have hj : ¬i-2*d<L := by omega
  simp only [extended,if_neg hj]

private theorem insert_slide (f : Nat → Nat) (k d : Nat) (hz : f k=0) :
    insertZeros f k d=insertZeros f (k+1) d := by
  funext i
  change (if i<k then f i else if i<k+d then 0 else f (i-d))=
    (if i<k+1 then f i else if i<k+1+d then 0 else f (i-d))
  by_cases h0 : i<k
  · rw [if_pos h0,if_pos (show i<k+1 by omega)]
  rw [if_neg h0]
  by_cases h1 : i<k+1
  · have he : i=k := by omega
    subst i
    simp only [if_pos h1,hz]
    split
    · rfl
    · have hd : d=0 := by omega
      simp only [hd,Nat.sub_zero,hz]
  rw [if_neg h1]
  by_cases h2 : i<k+d
  · rw [if_pos h2,if_pos (show i<k+1+d by omega)]
  rw [if_neg h2]
  by_cases h3 : i<k+1+d
  · have he : i-d=k := by omega
    rw [if_pos h3,he,hz]
  rw [if_neg h3]

private theorem pad_slide (f : Nat → Nat) (L p d : Nat)
    (hsep : 2*p≤L) (hz : f (L-p)=0) :
    symmetricPad f L p d=symmetricPad f (L+1) p d := by
  have he : L+1-p+d=(L-p+d)+1 := by omega
  have hz' : insertZeros f p d (L-p+d)=0 := by
    have hn : ¬L-p+d<p := by omega
    have hn' : ¬L-p+d<p+d := by omega
    simp only [insertZeros,if_neg hn,if_neg hn',Nat.add_sub_cancel,hz]
  unfold symmetricPad
  rw [he]
  exact insert_slide (insertZeros f p d) (L-p+d) d hz'

/-- The two zero columns reset both actual cuts. The first also supplies
the zero output digit needed when overflow shifts the high target cut. -/
theorem zero_ports (q : Nat → Nat) (L p : Nat)
    (ha : Admissible L q) (hp : 1≤p) (hsep : 2*p≤L)
    (hz0 : q (p-1)=0) (hz1 : q p=0) :
    carry q p=0 ∧ carry q (L-p)=0 ∧ output q (L-p)=0 := by
  have hb0 := carry_bounded q L ha.2.2.1 (p-1) (by omega)
  have hl : carry q p=0 := by
    have he : p-1+1=p := by omega
    have hh : carry q ((p-1)+1)=0 := by
      simp only [carry,hz0]
      omega
    simpa only [he] using hh
  have hs0 := ha.2.2.2.1 (p-1) (by omega)
  have hs1 := ha.2.2.2.1 p (by omega)
  have he0 : L-1-(p-1)=L-p := by omega
  have he1 : L-1-p=L-p-1 := by omega
  rw [he0,hz0] at hs0
  rw [he1,hz1] at hs1
  have hq0 : q (L-p)=0 := hs0.symm
  have hq1 : q (L-p-1)=0 := hs1.symm
  have hb1 := carry_bounded q L ha.2.2.1 (L-p-1) (by omega)
  have hr : carry q (L-p)=0 := by
    have he : L-p-1+1=L-p := by omega
    have hh : carry q ((L-p-1)+1)=0 := by
      simp only [carry,hq1]
      omega
    simpa only [he] using hh
  refine ⟨hl,hr,?_⟩
  simp only [output,hq0,hr,Nat.zero_add,Nat.zero_mod]

theorem next_width_of_cuts (q : Nat → Nat) (L p d : Nat)
    (hsep : 2*p≤L) (hleft : carry q p=0) (hright : carry q (L-p)=0) :
    nextWidth (symmetricPad q L p d) (L+2*d)=nextWidth q L+2*d := by
  have hc := carry_high q L p d L hsep hleft hright (by omega)
  simp only [nextWidth,hc]
  split <;> omega

/-- Pure same-row commutation with the exact overflow-dependent width.
The optional zero condition is needed only in the overflowing branch. -/
theorem next_columns_of_cuts (q : Nat → Nat) (L p d : Nat)
    (hp : 1≤p) (hsep : 2*p≤L)
    (hleft : carry q p=0) (hright : carry q (L-p)=0)
    (hslide : carry q L≠0 → output q (L-p)=0)
    (i : Nat) (hi : i<nextWidth q L+2*d) :
    nextColumns (symmetricPad q L p d) (L+2*d) i=
      symmetricPad (nextColumns q L) (nextWidth q L) p d i := by
  have hc := carry_high q L p d L hsep hleft hright (by omega)
  by_cases hg : carry q L=0
  · have hold : nextColumns q L=columnSum (output q) L := by
      funext j
      simp only [nextColumns,hg,if_true]
    rw [hold]
    simp only [nextColumns,nextWidth,hc,hg,if_true] at hi ⊢
    rw [pad_output q L p d hsep hleft hright]
    exact column_sum_pad (output q) L p d hsep i hi
  · have hold : nextColumns q L=columnSum (extended q L) (L+1) := by
      funext j
      simp only [nextColumns,hg,if_false]
    rw [hold]
    have hz : extended q L (L-p)=0 := by
      simp only [extended,if_pos (show L-p<L by omega),hslide hg]
    have he := (pad_extended q L p d hsep hleft hright).trans
      (pad_slide (extended q L) L p d hsep hz)
    simp only [nextColumns,nextWidth,hc,hg,if_false] at hi ⊢
    rw [he]
    have hlen : L+2*d+1=L+1+2*d := by omega
    rw [hlen]
    exact column_sum_pad (extended q L) (L+1) p d (by omega) i hi

theorem next_width (q : Nat → Nat) (L p d : Nat)
    (ha : Admissible L q) (hp : 1≤p) (hsep : 2*p≤L)
    (hz0 : q (p-1)=0) (hz1 : q p=0) :
    nextWidth (symmetricPad q L p d) (L+2*d)=nextWidth q L+2*d := by
  have h := zero_ports q L p ha hp hsep hz0 hz1
  exact next_width_of_cuts q L p d hsep h.1 h.2.1

theorem next_columns (q : Nat → Nat) (L p d : Nat)
    (ha : Admissible L q) (hp : 1≤p) (hsep : 2*p≤L)
    (hz0 : q (p-1)=0) (hz1 : q p=0)
    (i : Nat) (hi : i<nextWidth q L+2*d) :
    nextColumns (symmetricPad q L p d) (L+2*d) i=
      symmetricPad (nextColumns q L) (nextWidth q L) p d i := by
  have h := zero_ports q L p ha hp hsep hz0 hz1
  exact next_columns_of_cuts q L p d hp hsep h.1 h.2.1 (fun _ => h.2.2) i hi

#print axioms pad_low
#print axioms pad_middle
#print axioms pad_high
#print axioms carry_low
#print axioms carry_middle
#print axioms carry_high
#print axioms zero_ports
#print axioms next_width_of_cuts
#print axioms next_columns_of_cuts
#print axioms next_width
#print axioms next_columns

end X07AdaptiveZeros.ZeroPadding
