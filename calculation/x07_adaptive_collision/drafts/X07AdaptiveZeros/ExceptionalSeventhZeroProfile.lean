import P196.X07AdaptiveZeros.ExceptionalSeventhZeroPairFinite
import P196.X07AdaptiveZeros.Front

/-! Actual two-row image of adjacent zeros in the seventh predecessor.
Every port is a carry of its complete source row. This local identity
requires neither a Route completion premise nor a freely chosen port. -/
namespace X07AdaptiveZeros.ExceptionalSeventhZeroPair
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
set_option Elab.async false

theorem actual_zero_profile
    (q7 q6 q5 : Nat → Nat) (L7 L s i : Nat)
    (hs : 2≤s) (hL7 : L7=2*s+1) (hL : L=2*s+2)
    (ha7 : Admissible L7 q7) (ha6 : Admissible L q6)
    (ha5 : Admissible L q5)
    (he6 : q6=nextColumns q7 L7) (he5 : q5=nextColumns q6 L)
    (hg7 : carry q7 L7=1) (hg6 : carry q6 L=0)
    (hi : 2≤i) (hic : i+1<s)
    (hz : q7 i=0) (hz' : q7 (i+1)=0) :
    let v := zeroProfile (q7 (i-2)) (q7 (i-1))
      (carry q7 (i-2)) (carry q6 (i-1)) (carry q5 (i-1))
      (carry q6 (L-i-2))
    q5 (i-1)=v.previous5 ∧ carry q5 i=v.low5 ∧
      carry q5 (L-i)=v.high5 ∧ q5 i=v.first5 ∧
      q5 (i+1)=v.second5 ∧ q5 (i+1)≤2 ∧
      q6 (i+1)=0 ∧ carry q6 (i+2)=0 ∧ carry q7 (i+2)=0 := by
  have h7prev : carry q7 (i-1)=C (q7 (i-2)) (carry q7 (i-2)) := by
    simpa only [C,show i-1-1=i-2 by omega] using
      (carry_pred q7 (i-1) (by omega))
  have h7low : carry q7 i=C (q7 (i-1)) (carry q7 (i-1)) := by
    exact carry_pred q7 i (by omega)
  have h7reset1 : carry q7 (i+1)=0 := by
    have h := carry_after_constant q7 L7 0 i ha7 (Or.inl rfl) (by omega) hz
    simpa only [reset_zero] using h
  have h7reset2 : carry q7 (i+2)=0 := by
    have h := carry_after_constant q7 L7 0 (i+1) ha7
      (Or.inl rfl) (by omega) hz'
    simpa only [show i+1+1=i+2 by omega,reset_zero] using h
  have h7high : carry q7 (L7-i)=0 := by
    have h := right_entry_carry q7 L7 i ha7 (by omega)
    have hb := carry_bounded q7 L7 ha7.2.2.1 (L7-i-1) (by omega)
    rw [hz] at h
    omega
  have h7highNext : carry q7 (L7-i-1)=0 := by
    have h : carry q7 (L7-(i+1))=0 := by
      have he := right_entry_carry q7 L7 (i+1) ha7 (by omega)
      have hb := carry_bounded q7 L7 ha7.2.2.1 (L7-(i+1)-1) (by omega)
      rw [hz'] at he
      omega
    simpa only [show L7-(i+1)=L7-i-1 by omega] using h
  have h7highPrev : carry q7 (L7-i+1)=C (q7 (i-1)) 0 := by
    have h := right_entry_carry q7 L7 (i-1) ha7 (by omega)
    rw [show L7-(i-1)=L7-i+1 by omega,
      show L7-i+1-1=L7-i by omega,h7high] at h
    simpa only [C] using h
  have h6prev : q6 (i-1)=
      D (q7 (i-1)) (carry q7 (i-1))+D (q7 (i-2)) (C (q7 (i-1)) 0) := by
    have h := next_overflow_pos q7 L7 (i-1) ha7 hg7 (by omega) (by omega)
    rw [←he6,show i-1-1=i-2 by omega,
      show L7-(i-1)=L7-i+1 by omega,h7highPrev] at h
    simpa only [D] using h
  have h6first : q6 i=carry q7 i+D (q7 (i-1)) 0 := by
    have h := next_overflow_pos q7 L7 i ha7 hg7 (by omega) (by omega)
    have hb := carry_bounded q7 L7 ha7.2.2.1 i (by omega)
    have hm : carry q7 i%10=carry q7 i := Nat.mod_eq_of_lt (by omega)
    rw [←he6,hz,h7high] at h
    simpa only [D,Nat.zero_add,Nat.add_zero,hm] using h
  have h6zero : q6 (i+1)=0 := by
    have h := next_overflow_pos q7 L7 (i+1) ha7 hg7 (by omega) (by omega)
    rw [←he6,hz',show i+1-1=i by omega,hz,
      show L7-(i+1)=L7-i-1 by omega,h7reset1,h7highNext] at h
    simpa only [Nat.zero_add,Nat.zero_mod] using h
  have h6reset : carry q6 (i+2)=0 := by
    have h := carry_after_constant q6 L 0 (i+1) ha6
      (Or.inl rfl) (by omega) h6zero
    simpa only [show i+1+1=i+2 by omega,reset_zero] using h
  have h6low : carry q6 i=C (q6 (i-1)) (carry q6 (i-1)) := by
    exact carry_pred q6 i (by omega)
  have h6lowNext : carry q6 (i+1)=C (q6 i) (carry q6 i) := by
    change carry q6 (i+1)=(q6 i+carry q6 i)/10
    rfl
  have h6highNext : carry q6 (L-i-1)=0 := by
    have h : carry q6 (L-(i+1))=0 := by
      have he := right_entry_carry q6 L (i+1) ha6 (by omega)
      have hb := carry_bounded q6 L ha6.2.2.1 (L-(i+1)-1) (by omega)
      rw [h6zero] at he
      omega
    simpa only [show L-(i+1)=L-i-1 by omega] using h
  have h6high : carry q6 (L-i)=C (q6 i) 0 := by
    have h := right_entry_carry q6 L i ha6 (by omega)
    rw [h6highNext] at h
    simpa only [C] using h
  have h5prev : q5 (i-1)=
      D (q6 (i-1)) (carry q6 (i-1))+D (q6 (i-1)) (C (q6 i) 0) := by
    have h := next_no_overflow q6 L (i-1) ha6 hg6 (by omega)
    rw [←he5,show L-1-(i-1)=L-i by omega,h6high] at h
    simpa only [D] using h
  have h5low : carry q5 i=C (q5 (i-1)) (carry q5 (i-1)) := by
    exact carry_pred q5 i (by omega)
  have h5first : q5 i=D (q6 i) (carry q6 i)+D (q6 i) 0 := by
    have h := next_no_overflow q6 L i ha6 hg6 (by omega)
    rw [←he5,show L-1-i=L-i-1 by omega,h6highNext] at h
    simpa only [D] using h
  have h6carryLeft := carry_bounded q6 L ha6.2.2.1 (i+1) (by omega)
  have h6carryRight := carry_bounded q6 L ha6.2.2.1 (L-i-2) (by omega)
  have h5secondRaw : q5 (i+1)=carry q6 (i+1)+carry q6 (L-i-2) := by
    have h := next_no_overflow q6 L (i+1) ha6 hg6 (by omega)
    have hmLeft : carry q6 (i+1)%10=carry q6 (i+1) :=
      Nat.mod_eq_of_lt (by omega)
    have hmRight : carry q6 (L-i-2)%10=carry q6 (L-i-2) :=
      Nat.mod_eq_of_lt (by omega)
    rw [←he5,h6zero,show L-1-(i+1)=L-i-2 by omega] at h
    simpa only [Nat.zero_add,hmLeft,hmRight] using h
  have h5bound : q5 (i+1)≤2 := by omega
  have h5second : q5 (i+1)=C (q6 i) (carry q6 i)+carry q6 (L-i-2) := by
    rw [h5secondRaw,h6lowNext]
  have h5highNext : carry q5 (L-i-1)=0 := by
    have h : carry q5 (L-(i+1))=0 := by
      have he := right_entry_carry q5 L (i+1) ha5 (by omega)
      have hb := carry_bounded q5 L ha5.2.2.1 (L-(i+1)-1) (by omega)
      omega
    simpa only [show L-(i+1)=L-i-1 by omega] using h
  have h5high : carry q5 (L-i)=C (q5 i) 0 := by
    have h := right_entry_carry q5 L i ha5 (by omega)
    rw [h5highNext] at h
    simpa only [C] using h
  have hprofile :
      zeroProfile (q7 (i-2)) (q7 (i-1))
        (carry q7 (i-2)) (carry q6 (i-1)) (carry q5 (i-1))
        (carry q6 (L-i-2)) =
      ⟨q5 (i-1),carry q5 i,carry q5 (L-i),q5 i,q5 (i+1)⟩ := by
    dsimp only [zeroProfile]
    rw [←h7prev,←h7low,←h6prev,←h6first,←h6low,
      ←h5prev,←h5low,←h5first,←h5second,←h5high]
  dsimp only
  rw [hprofile]
  exact ⟨rfl,rfl,rfl,rfl,rfl,h5bound,h6zero,h6reset,h7reset2⟩

#print axioms actual_zero_profile
end X07AdaptiveZeros.ExceptionalSeventhZeroPair
