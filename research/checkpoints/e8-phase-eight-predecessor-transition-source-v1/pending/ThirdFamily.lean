import P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction

/-!
A conditional refinement of the accepted third Phase8 suffix family.
All coefficients and both forward carries are taken from the same original
positive return. The theorem does not supply occurrence of that family,
an equal neighboring pair, or the Phase9 [6,10,10,6] suffix.

The accepted Phase8 module supplies its original final coefficient 10;
accepted terminal_fiber is reused for the later actual terminal equations.
This source is uncompiled. The eight-value fourth-last cover is necessary,
not a realization of any surviving case.
-/
namespace NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingThirdFamilyPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingThirdFamilyWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingThirdFamilyEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingThirdFamilyCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingThirdFamilyLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingThirdFamilyLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingThirdFamilyHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingThirdFamilyAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

macro "existingThirdFamilyReverseHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction
    `NeutralNineCap.EightBulkPhaseEightSuffixRestriction.reverse_head_at_last))

macro "existingThirdFamilyOddExit" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction
    `NeutralNineCap.EightBulkPhaseEightSuffixRestriction.odd_terminal_exit_zero))

/-- The actual forward carry before a cap coefficient at distance d. -/
def capLow (k : Nat) (R : Nat → List Nat) (u d : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+(R 0).length-d)

/-- The third-family fourth-last coefficient, its next third-last image,
and two distinct actual forward carries. -/
def FourthProfile (a b t e s : Nat) : Prop :=
  ((a=5 ∨ a=14) ∧ t=10 ∧ s=0) ∨
  ((a=6 ∨ a=15) ∧ t=11 ∧ s=0) ∨
  ((a=7 ∨ a=16) ∧ t=12 ∧ s=0) ∨
  (a=18 ∧ t=14 ∧ s=1) ∨
  (a=9 ∧ b=5 ∧ t=14+e ∧ s=1)

private theorem odd_one_ten_fiber (x l y : Nat)
    (hl : l≤1) (hexit : (x+l)/10=0)
    (hodd : y=(x+l)%10+x%10)
    (hy : y=1 ∨ y=10) :
    (x=0 ∧ l=1 ∧ y=1) ∨ (x=5 ∧ l=0 ∧ y=10) := by
  have hx : x+l<10 := by omega
  have hr : (x+l)%10=x+l := Nat.mod_eq_of_lt hx
  have hx10 : x<10 := by omega
  have hs : x%10=x := Nat.mod_eq_of_lt hx10
  rw [hr,hs] at hodd
  omega

private theorem even_zero_five_fiber (q l d : Nat)
    (hq : q≤18) (hl : l≤1)
    (hd : d=0 ∨ d=5)
    (he : d=(q+l)/10+(q+1)%10) :
    q=4 ∨ q=9 ∨ q=13 := by
  rcases hd with hz | hf
  · have hh := terminal_fiber 0 1 q l (by omega) hq hl (by simpa only [hz] using he)
    have hs : q=0 ∨ q=9 := by simpa [terminalBase] using hh.2
    omega
  · have hh := terminal_fiber 5 1 q l (by omega) hq hl (by simpa only [hf] using he)
    have hs : q=4 ∨ q=13 := by simpa [terminalBase] using hh.2
    omega

private theorem odd_four_nine_thirteen_fiber (p l q : Nat)
    (hl : l≤1) (hexit : (p+l)/10=0)
    (he : q=(p+l)%10+p%10)
    (hq : q=4 ∨ q=9 ∨ q=13) :
    (p=2 ∧ l=0 ∧ q=4) ∨
      (p=4 ∧ l=1 ∧ q=9) ∨
      (p=6 ∧ l=1 ∧ q=13) := by
  have hp : p+l<10 := by omega
  have hr : (p+l)%10=p+l := Nat.mod_eq_of_lt hp
  have hp10 : p<10 := by omega
  have hs : p%10=p := Nat.mod_eq_of_lt hp10
  rw [hr,hs] at he
  omega

private theorem late_penultimate_profile
    (p l q r d13 e13 d14 f14 : Nat)
    (hl : l≤1) (hq : q≤18) (hr : r≤1)
    (he13 : e13≤1) (hd14 : d14≤18) (hf14 : f14≤1)
    (hlo11 : (p+l)/10=0)
    (hod11 : q=(p+l)%10+p%10)
    (hev12 : d13=(q+r)/10+(q+1)%10)
    (hex13 : (d13+e13)/10=0)
    (hod13 : d14=(d13+e13)%10+d13%10)
    (hterm14 : 1=(d14+f14)/10+d14%10) :
    p=2 ∨ p=4 ∨ p=6 := by
  have ht := terminal_fiber 1 0 d14 f14 (by omega) hd14 hf14
    (by simpa only [Nat.add_zero] using hterm14)
  have hd : d14=1 ∨ d14=10 := by simpa [terminalBase] using ht.2
  have ho := odd_one_ten_fiber d13 e13 d14 he13 hex13 hod13 hd
  have hd13 : d13=0 ∨ d13=5 := by omega
  have hqf := even_zero_five_fiber q r d13 hq hr hd13 hev12
  have hp := odd_four_nine_thirteen_fiber p l q hl hlo11 hod11 hqf
  omega

private theorem reference_pair_step
    (b c lb lc ld hc oc od : Nat)
    (hb : b=5 ∨ b=14) (hcv : c=5 ∨ c=14)
    (hlb : lb≤1)
    (hlc : lc=(b+lb)/10) (hld : ld=(c+lc)/10)
    (hhc : hc=(c+1)/10)
    (hec : oc=(c+lc)%10+(b+hc)%10)
    (hed : od=(10+ld)%10+(c+1)%10) :
    oc=10 ∧ od=6 := by
  rcases hb with hb | hb <;> rcases hcv with hcv | hcv <;> omega

private theorem third_image_bound
    (a b e lb hb hn t : Nat)
    (ha : a≤18) (he : e≤1) (hhn : hn≤1)
    (hbv : b=5 ∨ b=14)
    (hlb : lb=(a+e)/10)
    (hhb : hb=(b+hn)/10)
    (ht : t=(b+lb)%10+(a+hb)%10) :
    t≤15 := by
  rcases hbv with h5 | h14 <;> omega

private theorem third_image_reference_fiber
    (v a b e lb hb hn t : Nat)
    (hv0 : 1≤v) (hv8 : v≤8)
    (ha : a≤18) (he : e≤1) (hhn : hn≤1)
    (hbv : b=5 ∨ b=14)
    (hlb : lb=(a+e)/10)
    (hhb : hb=(b+hn)/10)
    (ht : t=(b+lb)%10+(a+hb)%10)
    (htv : t=v+5) :
    a=v ∨ a=v+9 := by
  have hlb1 : lb≤1 := by omega
  have hv9 : v≤9 := by omega
  rcases hbv with h5 | h14
  · have hh : hb=0 := by omega
    have heq : v=(a+e)/10+(a+0)%10 := by omega
    have hf := terminal_fiber v 0 a e (by omega) ha he heq
    simpa only [terminalBase,Nat.sub_zero,if_pos hv9] using hf.2
  · have hh : hb=1 := by omega
    have heq : v+1=(a+e)/10+(a+1)%10 := by omega
    have hf := terminal_fiber (v+1) 1 a e (by omega) ha he heq
    have hs : v+1-1=v := by omega
    simpa only [terminalBase,hs,if_pos hv9] using hf.2

private theorem third_image_upper_fiber
    (a b e lb hb hn t : Nat)
    (ha : a≤18) (he : e≤1) (hhn : hn≤1)
    (hbv : b=5 ∨ b=14)
    (hlb : lb=(a+e)/10)
    (hhb : hb=(b+hn)/10)
    (ht : t=(b+lb)%10+(a+hb)%10)
    (htv : t=14 ∨ t=15) :
    (a=18 ∧ t=14) ∨ (a=9 ∧ b=5 ∧ t=14+e) := by
  have hlb1 : lb≤1 := by omega
  rcases hbv with h5 | h14
  · have hh : hb=0 := by omega
    rcases htv with h14t | h15t
    · have heq : 9=(a+e)/10+(a+0)%10 := by omega
      have hf := terminal_fiber 9 0 a e (by omega) ha he heq
      have hs : a=9 ∨ a=18 := by simpa [terminalBase] using hf.2
      omega
    · have heq : 10=(a+e)/10+(a+0)%10 := by omega
      have hf := terminal_fiber 10 0 a e (by omega) ha he heq
      have hs : a=9 ∨ a=18 := by simpa [terminalBase] using hf.2
      omega
  · have hh : hb=1 := by omega
    rcases htv with h14t | h15t
    · have heq : 10=(a+e)/10+(a+1)%10 := by omega
      have hf := terminal_fiber 10 1 a e (by omega) ha he heq
      have hs : a=9 ∨ a=18 := by simpa [terminalBase] using hf.2
      omega
    · have heq : 11=(a+e)/10+(a+1)%10 := by omega
      have hf := terminal_fiber 11 1 a e (by omega) ha he heq
      have hs : a=9 ∨ a=18 := by simpa [terminalBase] using hf.2
      omega

private theorem third_value_carry_fiber (t s x f p : Nat)
    (ht : t≤15) (hs : s≤1) (hf : f≤1)
    (hlo : (t+s)/10=1)
    (hod : x=(t+s)%10+(t+1)%10)
    (hev : p=1+(x+f)/10+x%10)
    (hp : p=2 ∨ p=4 ∨ p=6) :
    (t=10 ∧ s=0) ∨ (t=11 ∧ s=0) ∨
      (t=12 ∧ s=0) ∨ (t=14 ∧ s=1) ∨ (t=15 ∧ s=1) := by
  have hcases : t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 := by omega
  rcases hcases with h9 | h10 | h11 | h12 | h13 | h14 | h15 <;> omega

private theorem third_image_profile
    (a b e lb hb hn t s x f p : Nat)
    (ha : a≤18) (he : e≤1) (hhn : hn≤1)
    (hbv : b=5 ∨ b=14)
    (hlb : lb=(a+e)/10)
    (hhb : hb=(b+hn)/10)
    (ht : t=(b+lb)%10+(a+hb)%10)
    (hs : s≤1) (hf : f≤1)
    (hlo : (t+s)/10=1)
    (hod : x=(t+s)%10+(t+1)%10)
    (hev : p=1+(x+f)/10+x%10)
    (hp : p=2 ∨ p=4 ∨ p=6) :
    FourthProfile a b t e s := by
  have htb := third_image_bound a b e lb hb hn t ha he hhn hbv hlb hhb ht
  have hpairs := third_value_carry_fiber t s x f p htb hs hf hlo hod hev hp
  rcases hpairs with ⟨ht10,hs0⟩ | ⟨ht11,hs0⟩ | ⟨ht12,hs0⟩ | ⟨ht14,hs1⟩ | ⟨ht15,hs1⟩
  · have ha5 := third_image_reference_fiber 5 a b e lb hb hn t
      (by omega) (by omega) ha he hhn hbv hlb hhb ht (by omega)
    exact Or.inl ⟨ha5,ht10,hs0⟩
  · have ha6 := third_image_reference_fiber 6 a b e lb hb hn t
      (by omega) (by omega) ha he hhn hbv hlb hhb ht (by omega)
    exact Or.inr (Or.inl ⟨ha6,ht11,hs0⟩)
  · have ha7 := third_image_reference_fiber 7 a b e lb hb hn t
      (by omega) (by omega) ha he hhn hbv hlb hhb ht (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨ha7,ht12,hs0⟩))
  · have hau := third_image_upper_fiber a b e lb hb hn t ha he hhn hbv hlb hhb ht (Or.inl ht14)
    rcases hau with ⟨ha18,htv⟩ | ⟨ha9,hb5,hte⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha18,htv,hs1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha9,hb5,hte,hs1⟩)))
  · have hau := third_image_upper_fiber a b e lb hb hn t ha he hhn hbv hlb hhb ht (Or.inr ht15)
    rcases hau with ⟨ha18,htv⟩ | ⟨ha9,hb5,hte⟩
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha9,hb5,hte,hs1⟩)))

private theorem select_last_branch (r v l y : Nat)
    (hr : r≤1) (hv : v=4+r)
    (h : (v=0 ∧ l=1 ∧ y=1) ∨ (v=5 ∧ l=0 ∧ y=10)) :
    r=1 ∧ v=5 ∧ l=0 ∧ y=10 := by
  omega

/-- Only actual phases8--14 are used. Each argument will be supplied by
one fixed complete-row suffix and its two genuine scan functions. -/
private theorem third_family_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18)
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h8 : H 8 4=0) (h9 : H 9 4=0) (h10 : H 10 4=1)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (hodd : ∀ u, u=9 ∨ u=11 ∨ u=13 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=8 ∨ u=10 ∨ u=12 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hd8 : A 8 3=10)
    (hb : A 8 1=5 ∨ A 8 1=14)
    (hc : A 8 2=5 ∨ A 8 2=14)
    (exit11 : L 11 4=0) (exit13 : L 13 4=0)
    (term12 : 2=L 12 4+(A 12 3+1)%10)
    (term14 : 1=L 14 4+A 14 3%10) :
    FourthProfile (A 8 0) (A 8 1) (A 9 1) (L 8 0) (L 9 1) := by
  have lo80 : L 8 1=(A 8 0+L 8 0)/10 := hlow 8 0 (by omega)
  have lo81 : L 8 2=(A 8 1+L 8 1)/10 := hlow 8 1 (by omega)
  have lo82 : L 8 3=(A 8 2+L 8 2)/10 := hlow 8 2 (by omega)
  have hi83 : H 8 3=(A 8 3+H 8 4)/10 := hhigh 8 3 (by omega)
  have high83 : H 8 3=1 := by omega
  have hi82 : H 8 2=(A 8 2+1)/10 := by
    simpa only [high83] using hhigh 8 2 (by omega)
  have hi81 : H 8 1=(A 8 1+H 8 2)/10 := hhigh 8 1 (by omega)
  have ev81 : A 9 1=(A 8 1+L 8 1)%10+(A 8 0+H 8 1)%10 :=
    heven 8 (Or.inl rfl) 1 (by omega) (by omega)
  have ev82 : A 9 2=(A 8 2+L 8 2)%10+(A 8 1+H 8 2)%10 :=
    heven 8 (Or.inl rfl) 2 (by omega) (by omega)
  have ev83 : A 9 3=(10+L 8 3)%10+(A 8 2+1)%10 := by
    simpa only [hd8,high83] using heven 8 (Or.inl rfl) 3 (by omega) (by omega)
  obtain ⟨a92,a93⟩ := reference_pair_step (A 8 1) (A 8 2)
    (L 8 1) (L 8 2) (L 8 3) (H 8 2) (A 9 2) (A 9 3)
    hb hc (hL 8 1) lo81 lo82 hi82 ev82 ev83

  have l92 := hL 9 2
  have l102 := hL 10 2
  have lo92 : L 9 3=(10+L 9 2)/10 := by
    simpa only [a92] using hlow 9 2 (by omega)
  have l93 : L 9 3=1 := by omega
  have hi93 : H 9 3=(6+0)/10 := by
    simpa only [a93,h9] using hhigh 9 3 (by omega)
  have high93 : H 9 3=0 := hi93
  have hi92 : H 9 2=(10+0)/10 := by
    simpa only [a92,high93] using hhigh 9 2 (by omega)
  have high92 : H 9 2=1 := hi92
  have od92 : A 10 2=(10+L 9 2)%10+(10+0)%10 := by
    simpa only [a92,high93] using hodd 9 (Or.inl rfl) 2 (by omega)
  have a102 : A 10 2=L 9 2 := by omega
  have od93 : A 10 3=(6+1)%10+(6+0)%10 := by
    simpa only [a93,l93,h9] using hodd 9 (Or.inl rfl) 3 (by omega)
  have a103 : A 10 3=13 := od93
  have lo102 : L 10 3=(L 9 2+L 10 2)/10 := by
    simpa only [a102] using hlow 10 2 (by omega)
  have l103 : L 10 3=0 := by omega
  have hi103 : H 10 3=(13+1)/10 := by
    simpa only [a103,h10] using hhigh 10 3 (by omega)
  have high103 : H 10 3=1 := hi103
  have hi102 : H 10 2=(L 9 2+1)/10 := by
    simpa only [a102,high103] using hhigh 10 2 (by omega)
  have high102 : H 10 2=0 := by omega
  have ev103 : A 11 3=(13+0)%10+(L 9 2+1)%10 := by
    simpa only [a103,l103,a102,high103] using
      heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have a113shape : A 11 3=4+L 9 2 := by omega

  have lo113 : L 11 4=(A 11 3+L 11 3)/10 := hlow 11 3 (by omega)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+A 11 3%10 := by
    simpa only [h11,Nat.add_zero] using hodd 11 (Or.inr (Or.inl rfl)) 3 (by omega)
  have lo123 : L 12 4=(A 12 3+L 12 3)/10 := hlow 12 3 (by omega)
  have ff12 := terminal_fiber 2 1 (A 12 3) (L 12 3)
    (by omega) (hA 12 3) (hL 12 3) (by simpa only [lo123] using term12)
  have a123cases : A 12 3=1 ∨ A 12 3=10 := by simpa [terminalBase] using ff12.2
  have odd11fiber := odd_one_ten_fiber (A 11 3) (L 11 3) (A 12 3)
    (hL 11 3) (lo113.symm.trans exit11) od113 a123cases
  obtain ⟨l92one,a113,l113,a123⟩ :=
    select_last_branch (L 9 2) (A 11 3) (L 11 3) (A 12 3) l92 a113shape odd11fiber

  have hi113 : H 11 3=(5+0)/10 := by
    simpa only [a113,h11] using hhigh 11 3 (by omega)
  have high113 : H 11 3=0 := hi113
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+A 11 2%10 := by
    simpa only [high113,Nat.add_zero] using hodd 11 (Or.inr (Or.inl rfl)) 2 (by omega)
  have hi123 : H 12 3=(10+1)/10 := by
    simpa only [a123,h12] using hhigh 12 3 (by omega)
  have high123 : H 12 3=1 := hi123
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have ev123 : A 13 3=(10+L 12 3)%10+(A 12 2+1)%10 := by
    simpa only [a123,high123] using
      heven 12 (Or.inr (Or.inr rfl)) 3 (by omega) (by omega)
  have l123 := hL 12 3
  have ev123norm : A 13 3=(A 12 2+L 12 2)/10+(A 12 2+1)%10 := by
    have hmod : (10+L 12 3)%10=L 12 3 := by omega
    simpa only [hmod,lo122] using ev123
  have lo133 : L 13 4=(A 13 3+L 13 3)/10 := hlow 13 3 (by omega)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+A 13 3%10 := by
    simpa only [h13,Nat.add_zero] using hodd 13 (Or.inr (Or.inr rfl)) 3 (by omega)
  have lo143 : L 14 4=(A 14 3+L 14 3)/10 := hlow 14 3 (by omega)
  have term14norm : 1=(A 14 3+L 14 3)/10+A 14 3%10 := by
    simpa only [lo143] using term14
  have p11 := late_penultimate_profile
    (A 11 2) (L 11 2) (A 12 2) (L 12 2)
    (A 13 3) (L 13 3) (A 14 3) (L 14 3)
    (hL 11 2) (hA 12 2) (hL 12 2) (hL 13 3) (hA 14 3) (hL 14 3)
    (lo112.symm.trans l113) od112 ev123norm (lo133.symm.trans exit13) od133 term14norm

  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+1)%10 := by
    simpa only [high92] using hodd 9 (Or.inl rfl) 1 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have a102one : A 10 2=1 := a102.trans l92one
  have ev102 : A 11 2=(1+L 10 2)%10+A 10 1%10 := by
    simpa only [a102one,high102,Nat.add_zero] using
      heven 10 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have ev102norm : A 11 2=1+(A 10 1+L 10 1)/10+A 10 1%10 := by
    have hmod : (1+L 10 2)%10=1+L 10 2 := by omega
    simpa only [hmod,lo101] using ev102
  have high82bound : H 8 2≤1 := by
    rcases hc with hc | hc <;> omega
  exact third_image_profile
    (A 8 0) (A 8 1) (L 8 0) (L 8 1) (H 8 1) (H 8 2)
    (A 9 1) (L 9 1) (A 10 1) (L 10 1) (A 11 2)
    (hA 8 0) (hL 8 0) high82bound hb lo80 hi81 ev81 (hL 9 1) (hL 10 1)
    (lo91.symm.trans l92one) od91 ev102norm p11

/-- Under the accepted third-family premise, the original fourth-last
coefficient has eight possible values with five correlated next-row
value/carry branches. No equality or suffix occurrence is supplied. -/
theorem returning_phase_eight_third_family_fourth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    FourthProfile (capCell k R 8 4) (capCell k R 8 3)
      (capCell k R 9 3) (capLow k R 8 4) (capLow k R 9 3) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingThirdFamilyEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingThirdFamilyPorts u).1
    have hr := existingThirdFamilyWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : 8≤u ∧ u≤14) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingThirdFamilyCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingThirdFamilyLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingThirdFamilyLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingThirdFamilyHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length]
    rfl
  have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
    existingThirdFamilyReverseHead (Q u) (j+3) (by rw [hlen] <;> omega)
  have hodd (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13)
      (i : Nat) (hi : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : 8≤u ∧ u≤14 := by rcases hu with rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by rcases hu with rfl | rfl | rfl <;> omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=8 ∨ u=10 ∨ u=12)
      (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : 8≤u ∧ u≤14 := by rcases hu with rfl | rfl | rfl <;> omega
    have hp : u%2=0 := by rcases hu with rfl | rfl | rfl <;> omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have oddExit (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13) : L u 4=0 := by
    rw [hlowEnd]
    rcases hu with rfl | rfl | rfl
    · exact existingThirdFamilyOddExit (rightFrameAt 9) (Q 9) (Q 10) 5
        (low_in_le 9) (hedge 9) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact existingThirdFamilyOddExit (rightFrameAt 11) (Q 11) (Q 12) 5
        (low_in_le 11) (hedge 11) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact existingThirdFamilyOddExit (rightFrameAt 13) (Q 13) (Q 14) 2
        (low_in_le 13) (hedge 13) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingThirdFamilyPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingThirdFamilyAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hlowcap (u i : Nat) (hi : i≤3) : L u i=capLow k R u (4-i) := by
    have hj : j+i=8+(R 0).length-(4-i) := by dsimp [j]; omega
    change lowAt (Q u) (rightFrameAt u).lowIn (j+i)=
      lowAt (Q u) (rightFrameAt u).lowIn (8+(R 0).length-(4-i))
    exact congrArg (fun n => lowAt (Q u) (rightFrameAt u).lowIn n) hj
  have accepted := returning_phase_eight_suffix_alternatives k R hk h hw
  have hd8 : A 8 3=10 := (hcap 8 3 (by omega)).trans accepted.1
  have hb8 : A 8 1=5 ∨ A 8 1=14 := by
    rcases hb with hb5 | hb14
    · exact Or.inl ((hcap 8 1 (by omega)).trans hb5)
    · exact Or.inr ((hcap 8 1 (by omega)).trans hb14)
  have hc8 : A 8 2=5 ∨ A 8 2=14 := by
    rcases hc with hc5 | hc14
    · exact Or.inl ((hcap 8 2 (by omega)).trans hc5)
    · exact Or.inr ((hcap 8 2 (by omega)).trans hc14)

  have term12 : 2=L 12 4+(A 12 3+1)%10 := by
    have ht := even_edge_last_output 12 (periodicRow (304*k) R 12) (Q 13)
      (by rw [existingThirdFamilyWidth k R hk h 12]; omega) (hedge 12)
      (by rfl) (by rfl) (by change (Q 12).length=(Q 13).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 12) (rightFrameAt 12).lowIn+
      ((Q 12).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 12,hlast 12] using ht
  have term14 : 1=L 14 4+A 14 3%10 := by
    have ht := even_edge_last_output 14 (periodicRow (304*k) R 14) (Q 15)
      (by rw [existingThirdFamilyWidth k R hk h 14]; omega) (hedge 14)
      (by rfl) (by rfl) (by change (Q 14).length=(Q 15).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 14) (rightFrameAt 14).lowIn+
      ((Q 14).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 14,hlast 14] at ht
    omega
  have hs := third_family_scalar A L H hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    hodd heven hd8 hb8 hc8
    (oddExit 11 (Or.inr (Or.inl rfl)))
    (oddExit 13 (Or.inr (Or.inr rfl))) term12 term14
  have ha8 : A 8 0=capCell k R 8 4 := hcap 8 0 (by omega)
  have hb8' : A 8 1=capCell k R 8 3 := hcap 8 1 (by omega)
  have ht9 : A 9 1=capCell k R 9 3 := hcap 9 1 (by omega)
  have he8 : L 8 0=capLow k R 8 4 := hlowcap 8 0 (by omega)
  have hs9 : L 9 1=capLow k R 9 3 := hlowcap 9 1 (by omega)
  simpa only [ha8,hb8',ht9,he8,hs9] using hs

#print axioms returning_phase_eight_third_family_fourth_profile

end NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
