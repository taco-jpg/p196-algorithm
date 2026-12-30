import P196.DigitCarry.Centres.PureProfiles.Refolding

namespace PaperPureProfiles

open Agent422BaseDigits

structure PureWith (b L : Nat) (q : Nat → Nat) (c : Nat) : Prop where
  admissible : Admissible b L q
  positive : 0<c
  low : c<b-1
  values : ∀ i, i<L → q i=c ∨ q i=2*(b-1)-c
  lowOccurs : ∃ i, i<L ∧ q i=c
  highOccurs : ∃ i, i<L ∧ q i=2*(b-1)-c

def Pure (b L : Nat) (q : Nat → Nat) : Prop := ∃ c, PureWith b L q c

def patternBit (i : Nat) : Nat := if i%4=0 ∨ i%4=3 then 0 else 1
def pattern (a h i : Nat) : Nat := if i%4=0 ∨ i%4=3 then a else h

theorem pure_nonneutral (b L c : Nat) (q : Nat → Nat) (hp : PureWith b L q c) :
    Nonneutral b L q := by
  intro i hi
  have hm := hp.values i hi
  have hc := hp.low
  omega

theorem pure_low_bit (b L c : Nat) (q : Nat → Nat) (hp : PureWith b L q c)
    (i : Nat) (he : q i=c) : highBit b q i=0 := by
  have hc := hp.low
  simp only [highBit,he,show ¬b≤c by omega,if_false]

theorem pure_high_bit (b L c : Nat) (q : Nat → Nat) (hp : PureWith b L q c)
    (i : Nat) (he : q i=2*(b-1)-c) : highBit b q i=1 := by
  have hc := hp.low
  simp only [highBit,he,show b≤2*(b-1)-c by omega,if_true]

theorem pattern_mirror (a h L i : Nat) (hL : L%4=0) (hi : i<L) :
    pattern a h (L-1-i)=pattern a h i := by
  unfold pattern
  split <;> split <;> first | rfl | omega

/-- A nonempty repetition of (a,h,h,a), with complementary distinct positive
values, is exactly an admissible pure profile, also when a is the high value. -/
theorem pure_of_pattern (b L a : Nat) (q : Nat → Nat)
    (hL : 0<L) (hmod : L%4=0) (ha : 0<a) (hatop : a<2*(b-1))
    (hne : a≠b-1) (hq : ∀ i, i<L → q i=pattern a (2*(b-1)-a) i) :
    Pure b L q := by
  have hL4 : 4≤L := by omega
  have h0 : q 0=a := by simpa [pattern] using hq 0 (by omega)
  have h1 : q 1=2*(b-1)-a := by simpa [pattern] using hq 1 (by omega)
  have hv : ∀ i, i<L → q i=a ∨ q i=2*(b-1)-a := by
    intro i hi
    rw [hq i hi]
    unfold pattern
    split <;> simp
  have hadm : Admissible b L q := by
    refine ⟨hL,by omega,?_,?_,?_⟩
    · intro i hi; have := hv i hi; omega
    · intro i hi
      rw [hq i hi,hq (L-1-i) (by omega),pattern_mirror a (2*(b-1)-a) L i hmod hi]
    · intro i hi hf; omega
  by_cases hlo : a<b-1
  · exact ⟨a,hadm,ha,hlo,hv,⟨0,by omega,h0⟩,⟨1,by omega,h1⟩⟩
  · have he : 2*(b-1)-(2*(b-1)-a)=a := by omega
    refine ⟨2*(b-1)-a,hadm,by omega,by omega,?_,⟨1,by omega,h1⟩,?_⟩
    · intro i hi
      rw [he]
      exact (hv i hi).symm
    · exact ⟨0,by omega,by simpa only [he] using h0⟩

/-- The elementary padded bit recurrence has only the 0110 pattern. -/
theorem bits_from_neighbors (L : Nat) (x : Nat → Nat)
    (h0 : x 0=0) (h1 : x 1=1)
    (hn : ∀ i, 0<i → i<L → x (i-1)+x (i+1)=1) :
    ∀ k, k≤L → x k=patternBit k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hk
      by_cases hz : k=0
      · simpa [hz,patternBit] using h0
      · by_cases ho : k=1
        · simpa [ho,patternBit] using h1
        · have hk2 : 2≤k := by omega
          have h := hn (k-1) (by omega) (by omega)
          have he1 : k-1-1=k-2 := by omega
          have he2 : k-1+1=k := by omega
          rw [he1,he2,ih (k-2) (by omega) (by omega)] at h
          unfold patternBit at h ⊢
          split at h <;> split <;> omega

theorem zero_ending_pattern_length (L : Nat) (hL : 0<L)
    (h0 : patternBit L=0) (h1 : patternBit (L-1)=0) : L%4=0 := by
  unfold patternBit at h0 h1
  split at h0 <;> split at h1 <;> omega

theorem pattern_neighbor_bits (L i : Nat) (hL : L%4=0) (hi : i<L) :
    (if i=0 then 0 else patternBit (i-1)) +
      (if i+1<L then patternBit (i+1) else 0)=1 := by
  by_cases hz : i=0
  · subst i
    have hnext : 0+1<L := by omega
    simp [patternBit,hnext]
  · by_cases hnext : i+1<L
    · simp only [hz,if_false,hnext,if_true]
      unfold patternBit
      split <;> split <;> omega
    · simp only [hz,if_false,hnext,Nat.add_zero]
      have hprev : (i-1)%4=2 := by omega
      simp [patternBit,hprev]

end PaperPureProfiles
