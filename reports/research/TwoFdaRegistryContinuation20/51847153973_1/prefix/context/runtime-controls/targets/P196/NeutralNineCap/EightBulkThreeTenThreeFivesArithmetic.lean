import P196.NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet

/-! Scalar consequences of the actual phase7 alphabet for the original
three-ten-three-fives opening. All quotient and remainder facts are
isolated from the complete physical-window context. -/
namespace NeutralNineCap.EightBulkThreeTenThreeFivesArithmetic
open NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem third_zero (c : Nat) (hc : c≤1) :
    3+(8+0+c)/10+(9+0)%10=12 := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem third_one (c : Nat) (hc : c≤1) :
    3+(8+1+c)/10+(9+1)%10=3+c := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem twelve_q (c : Nat) (hc : c≤1) : (12+c)/10=1 := by omega
private theorem twelve_double (c : Nat) (hc : c≤1) :
    (12+c)%10+12%10=4+c := by
  rcases bit_options c hc with rfl|rfl <;> rfl
private theorem three_q (c : Nat) (hc : c≤1) : (3+c)/10=0 := by omega
private theorem three_double (c : Nat) (hc : c≤1) :
    (3+c)%10+3%10=6+c := by
  rcases bit_options c hc with rfl|rfl <;> rfl
private theorem four_q (c : Nat) (hc : c≤1) : (4+c)/10=0 := by omega
private theorem four_double (c : Nat) (hc : c≤1) :
    (4+c)%10+4%10=8+c := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem middle_fifth (c d : Nat) (hc : c≤1) (hd : d≤1) :
    1+(4+c+d)/10+(4+c+1)%10=6+c := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl
private theorem low_fifth (c d : Nat) (hc : c≤1) (hd : d≤1) :
    0+(6+c+d)/10+(6+c+1)%10=7+c := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl
private theorem eight_fifth (c : Nat) (hc : c≤1) :
    0+(8+0+c)/10+(8+0+1)%10=9 := by
  rcases bit_options c hc with rfl|rfl <;> rfl
private theorem nine_fifth (c : Nat) (hc : c≤1) :
    0+(8+1+c)/10+(8+1+1)%10=c := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem middle_reset (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (6+c+d)/10=0 := by omega
private theorem middle_double (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (6+c+d)%10+(6+c)%10=12+2*c+d := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl
private theorem middle_crop (c d e : Nat) (hc : c≤1) (hd : d≤1) (he : e≤1) :
    (2*1+0)+(12+2*c+d+e)/10+(12+2*c+d+1)%10=6+2*c+d := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;> rfl

private theorem low_reset (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (7+c+d)/10=0 := by omega
private theorem low_double (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (7+c+d)%10+(7+c)%10=14+2*c+d := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl
private theorem low_crop (c d e : Nat) (hc : c≤1) (hd : d≤1) (he : e≤1) :
    (2*0+0)+(14+2*c+d+e)/10+(14+2*c+d+1)%10=6+2*c+d := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;> rfl

private theorem small_reset (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (c+d)/10=0 := by omega
private theorem small_double (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (c+d)%10+c%10=2*c+d := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl
private theorem small_crop (c d e : Nat) (hc : c≤1) (hd : d≤1) (he : e≤1) :
    (2*0+0)+(2*c+d+e)/10+(2*c+d+1)%10=1+2*c+d := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;> rfl

private theorem ten_crop (c : Nat) (hc : c≤1) :
    (2*0+0)+(18+c)/10+(18+1)%10=10 := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem low_upper (a c : Nat) (h : TwoCellOptions 2 a c) : a≤6 := by
  rcases h with ⟨_,h⟩|⟨hf,_⟩|⟨hf,_⟩
  · rcases h with h|h|h|h <;> omega
  · exact False.elim ((by decide : (2 : Nat) ≠ 4) hf)
  · exact False.elim ((by decide : (2 : Nat) ≠ 6) hf)

private theorem middle_lower (a c : Nat) (h : TwoCellOptions 4 a c) : 10≤a := by
  rcases h with ⟨hf,_⟩|⟨_,h⟩|⟨hf,_⟩
  · exact False.elim ((by decide : (4 : Nat) ≠ 2) hf)
  · rcases h with h|h|h|h <;> omega
  · exact False.elim ((by decide : (4 : Nat) ≠ 6) hf)

private theorem odd_impossible (a c : Nat) (h : TwoCellOptions 3 a c) : False := by
  rcases h with ⟨h2,_⟩|⟨h4,_⟩|⟨h6,_⟩
  · exact (by decide : (3 : Nat) ≠ 2) h2
  · exact (by decide : (3 : Nat) ≠ 4) h4
  · exact (by decide : (3 : Nat) ≠ 6) h6

private theorem middle_upper (c d : Nat) (hc : c≤1) (hd : d≤1) :
    6+2*c+d≤9 := by omega
private theorem incompatible (a : Nat) (ha : 10≤a) (hb : a≤9) : False := by omega
private theorem low_forces_zero (c d : Nat) (h : 6+2*c+d≤6) : c=0 ∧ d=0 := by omega

private theorem small_low_forces_zero (c d e : Nat)
    (hc : c≤1) (hd : d≤1)
    (h : TwoCellOptions 2 (1+2*c+d) e) : c=0 ∧ d=0 := by
  rcases h with ⟨_,h⟩|⟨hf,_⟩|⟨hf,_⟩
  · rcases h with h|h|h|h <;> omega
  · exact False.elim ((by decide : (2 : Nat) ≠ 4) hf)
  · exact False.elim ((by decide : (2 : Nat) ≠ 6) hf)

/-- The seven actual prefix carries and the exact phase7 alphabet force
the first carry1, equality of the next two relevant carries, and the
phase5 prefix reset. The scalar rows are precisely the original opening. -/
theorem short_selection
    (c1 c2 c3 c4 c5 c6 c7 s q d e r f g : Nat)
    (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (hc5 : c5≤1) (hc6 : c6≤1)
    (hs : s=3+(8+c1+c2)/10+(9+c1)%10)
    (hq : q=(s+c3)/10)
    (hd : d=(s+c3)%10+s%10)
    (he : e=q+(d+c4)/10+(d+1)%10)
    (hr : r=(e+c5)/10)
    (hf : f=(e+c5)%10+e%10)
    (hg : g=(2*q+r)+(f+c6)/10+(f+1)%10)
    (hopts : TwoCellOptions (2+(2*q+r)) g c7) :
    c1=1 ∧ c3=c2 ∧ c5=0 ∧ (c2=0 → e=7) := by
  rcases bit_options c1 hc1 with h10|h11
  · have hs12 : s=12 := hs.trans (by simpa only [h10] using third_zero c2 hc2)
    have hq1 : q=1 := hq.trans (by simpa only [hs12] using twelve_q c3 hc3)
    have hd4 : d=4+c3 := hd.trans (by simpa only [hs12] using twelve_double c3 hc3)
    have he6 : e=6+c3 :=
      he.trans (by simpa only [hq1,hd4] using middle_fifth c3 c4 hc3 hc4)
    have hr0 : r=0 := hr.trans (by simpa only [he6] using middle_reset c3 c5 hc3 hc5)
    have hf12 : f=12+2*c3+c5 :=
      hf.trans (by simpa only [he6] using middle_double c3 c5 hc3 hc5)
    have hg6 : g=6+2*c3+c5 :=
      hg.trans (by simpa only [hq1,hr0,hf12] using middle_crop c3 c5 c6 hc3 hc5 hc6)
    have hh : TwoCellOptions 4 g c7 := by
      simpa only [hq1,hr0,Nat.reduceMul,Nat.reduceAdd] using hopts
    have hlo := middle_lower g c7 hh
    have hhi : g≤9 := by simpa only [hg6] using middle_upper c3 c5 hc3 hc5
    exact False.elim (incompatible g hlo hhi)
  · rcases bit_options c2 hc2 with h20|h21
    · have hs3 : s=3 := hs.trans (by simpa only [h11,h20] using third_one c2 hc2)
      have hq0 : q=0 := hq.trans (by simpa only [hs3] using three_q c3 hc3)
      have hd6 : d=6+c3 := hd.trans (by simpa only [hs3] using three_double c3 hc3)
      have he7 : e=7+c3 :=
        he.trans (by simpa only [hq0,hd6] using low_fifth c3 c4 hc3 hc4)
      have hr0 : r=0 := hr.trans (by simpa only [he7] using low_reset c3 c5 hc3 hc5)
      have hf14 : f=14+2*c3+c5 :=
        hf.trans (by simpa only [he7] using low_double c3 c5 hc3 hc5)
      have hg6 : g=6+2*c3+c5 :=
        hg.trans (by simpa only [hq0,hr0,hf14] using low_crop c3 c5 c6 hc3 hc5 hc6)
      have hh : TwoCellOptions 2 g c7 := by
        simpa only [hq0,hr0,Nat.reduceMul,Nat.reduceAdd] using hopts
      have hle : 6+2*c3+c5≤6 := by simpa only [hg6] using low_upper g c7 hh
      obtain ⟨h30,h50⟩ := low_forces_zero c3 c5 hle
      refine ⟨h11,h30.trans h20.symm,h50,?_⟩
      intro _
      simpa only [h30,Nat.add_zero] using he7
    · have hs4 : s=4 := hs.trans (by simpa only [h11,h21] using third_one c2 hc2)
      have hq0 : q=0 := hq.trans (by simpa only [hs4] using four_q c3 hc3)
      have hd8 : d=8+c3 := hd.trans (by simpa only [hs4] using four_double c3 hc3)
      rcases bit_options c3 hc3 with h30|h31
      · have he9 : e=9 :=
          he.trans (by simpa only [hq0,hd8,h30] using eight_fifth c4 hc4)
        rcases bit_options c5 hc5 with h50|h51
        · have hr0 : r=0 := by simpa only [he9,h50] using hr
          have hf18 : f=18 := by simpa only [he9,h50] using hf
          have hg10 : g=10 :=
            hg.trans (by simpa only [hq0,hr0,hf18] using ten_crop c6 hc6)
          have hh : TwoCellOptions 2 10 c7 := by
            simpa only [hq0,hr0,hg10,Nat.reduceMul,Nat.reduceAdd] using hopts
          exact False.elim ((by decide : ¬((10 : Nat)≤6)) (low_upper 10 c7 hh))
        · have hr1 : r=1 := by simpa only [he9,h51] using hr
          have hh : TwoCellOptions 3 g c7 := by
            simpa only [hq0,hr1,Nat.reduceMul,Nat.reduceAdd] using hopts
          exact False.elim (odd_impossible g c7 hh)
      · have he4 : e=c4 :=
          he.trans (by simpa only [hq0,hd8,h31] using nine_fifth c4 hc4)
        have hr0 : r=0 := hr.trans (by simpa only [he4] using small_reset c4 c5 hc4 hc5)
        have hf2 : f=2*c4+c5 :=
          hf.trans (by simpa only [he4] using small_double c4 c5 hc4 hc5)
        have hg1 : g=1+2*c4+c5 :=
          hg.trans (by simpa only [hq0,hr0,hf2] using small_crop c4 c5 c6 hc4 hc5 hc6)
        have hh : TwoCellOptions 2 (1+2*c4+c5) c7 := by
          simpa only [hq0,hr0,hg1,Nat.reduceMul,Nat.reduceAdd] using hopts
        have h50 := (small_low_forces_zero c4 c5 c7 hc4 hc5 hh).2
        refine ⟨h11,h31.trans h21.symm,h50,?_⟩
        intro h20
        exact False.elim (Nat.noConfusion (h21.symm.trans h20))

#print axioms short_selection
end NeutralNineCap.EightBulkThreeTenThreeFivesArithmetic
