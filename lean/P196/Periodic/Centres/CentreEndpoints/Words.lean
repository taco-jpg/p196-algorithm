import P196.Periodic.Centres.CentreEndpoints.States
import P196.Periodic.ReturnConstraints.SaturatedReturn.Digits

/-! Literal fixed-width decimal words and their ordinary integer semantics. -/
namespace PaperCentreEndpoints
open DecimalDigits ExactLengthResidues X07GuardBridge PaperX07Rigidity Lychrel196

def runValue (d k : Nat) : Nat := value (fun _=>d) k
def width (K k : Nat) : Nat := K+k+K
def word (K : Nat) (s : State) (k : Nat) : Nat→Nat :=
  joinDigits (paddedDigits s.low) K (joinDigits (fun _=>s.digit) k (paddedDigits s.high))
def number (K : Nat) (s : State) (k : Nat) : Nat :=
  s.low+10^K*(runValue s.digit k+10^k*s.high)

theorem runValue_succ (d k : Nat) : runValue d (k+1)=d+10*runValue d k :=
  value_shift (fun _=>d) k

theorem runValue_repunit (d k : Nat) : runValue d k=d*((10^k-1)/9) := by
  have h1 : 9*runValue 1 k+1=10^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [runValue_succ,Nat.pow_succ]; omega
  have hmul : runValue d k=d*runValue 1 k := by
    clear h1
    induction k with
    | zero => simp [runValue,value]
    | succ k ih =>
      rw [runValue_succ,runValue_succ,ih,Nat.mul_add,Nat.mul_one]
      ac_rfl
  rw [hmul,show (10^k-1)/9=runValue 1 k by omega]

theorem word_low (K : Nat) (s : State) (k i : Nat) (hi : i<K) :
    word K s k i=paddedDigits s.low i := by simp [word,joinDigits,hi]

theorem word_middle (K : Nat) (s : State) (k i : Nat) (hi : K≤i) (hj : i<K+k) :
    word K s k i=s.digit := by
  simp only [word,joinDigits,show ¬i<K by omega,if_false,show i-K<k by omega,if_true]

theorem word_high (K : Nat) (s : State) (k i : Nat) (hi : K+k≤i) :
    word K s k i=paddedDigits s.high (i-(K+k)) := by
  simp only [word,joinDigits,show ¬i<K by omega,if_false,show ¬i-K<k by omega,if_false]
  congr 1
  omega

theorem word_bounded (K : Nat) (s : State) (k : Nat) (hs : Valid K s) :
    ∀i,i<width K k→word K s k i≤9 := by
  intro i hi
  by_cases hl : i<K
  · rw [word_low K s k i hl]; exact paddedDigits_bound _ _
  · by_cases hm : i<K+k
    · rw [word_middle K s k i (by omega) hm]; exact hs.2.2.1
    · rw [word_high K s k i (by omega)]; exact paddedDigits_bound _ _

theorem word_value (K : Nat) (s : State) (k : Nat) (hs : Valid K s) :
    value (word K s k) (width K k)=number K s k := by
  unfold word width
  rw [show K+k+K=K+(k+K) by omega,value_joinDigits,value_joinDigits,
    paddedDigits_value s.low K hs.2.2.2,paddedDigits_value s.high K hs.2.1]
  rfl

theorem word_canonical (K : Nat) (s : State) (k : Nat) (hK : 1≤K) (hs : Valid K s) :
    Canonical (number K s k) (word K s k) (width K k) := by
  refine ⟨by unfold width; omega,word_bounded K s k hs,?_,word_value K s k hs⟩
  rw [word_high K s k (width K k-1) (by unfold width; omega)]
  rw [show width K k-1-(K+k)=K-1 by unfold width; omega]
  exact padded_leading_positive K s.high hK hs.1 hs.2.1

theorem number_positive (K : Nat) (s : State) (k : Nat) (hK : 1≤K) (hs : Valid K s) :
    0<number K s k := by
  have h:=word_canonical K s k hK hs
  rw [←h.2.2.2]
  exact value_positive _ _ h.1 h.2.2.1

theorem word_low_value (K : Nat) (s : State) (k : Nat) (hs : Valid K s) :
    value (word K s k) K=s.low := by
  rw [value_congr _ (paddedDigits s.low) K (fun i hi=>word_low K s k i hi)]
  exact paddedDigits_value _ _ hs.2.2.2

theorem word_reflected_low_value (K : Nat) (s : State) (k : Nat) :
    value (reflected (word K s k) (width K k)) K=paddedReverse K s.high := by
  unfold paddedReverse
  apply value_congr
  intro i hi
  simp only [reflected]
  rw [word_high K s k (width K k-1-i) (by unfold width; omega)]
  congr 1
  unfold width
  omega

theorem number_reverse (K : Nat) (s : State) (k : Nat) (hK : 1≤K) (hs : Valid K s) :
    reverse10 (number K s k)=
      paddedReverse K s.high+10^K*(runValue s.digit k+10^k*paddedReverse K s.low) := by
  have hd:=word_canonical K s k hK hs
  rw [←word_value K s k hs,reverse10_value _ _ hd.2.1 (Or.inr hd.2.2.1)]
  unfold word width
  rw [show K+k+K=K+(k+K) by omega,reflected_joinDigits,reflected_joinDigits]
  change paddedReverse K s.high+10^K*runValue s.digit k+10^(k+K)*paddedReverse K s.low=_
  rw [Nat.pow_add]
  simp only [Nat.mul_add,Nat.mul_assoc]
  ac_rfl

theorem number_step (K : Nat) (s : State) (k : Nat) (hK : 1≤K) (hs : Valid K s) :
    step (number K s k)=
      (s.low+paddedReverse K s.high)+10^K*
        (2*runValue s.digit k+10^k*(s.high+paddedReverse K s.low)) := by
  rw [step,number_reverse K s k hK hs]
  unfold number
  simp only [Nat.mul_add,Nat.mul_assoc,show (2:Nat)*runValue s.digit k=runValue s.digit k+runValue s.digit k by omega]
  ac_rfl

theorem number_palindrome_iff (K : Nat) (s : State) (k : Nat) (hK : 1≤K) (hs : Valid K s) :
    Palindrome (number K s k) ↔ s.low=paddedReverse K s.high := by
  unfold Palindrome
  rw [number_reverse K s k hK hs]
  constructor
  · intro he
    have hh:=congrArg (fun n=>n%10^K) he
    have hr:=paddedReverse_lt K s.high
    have hb:=hs.2.2.2
    change (paddedReverse K s.high+10^K*(runValue s.digit k+10^k*paddedReverse K s.low))%10^K=
      (s.low+10^K*(runValue s.digit k+10^k*s.high))%10^K at hh
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hb] at hh
    exact hh.symm
  · intro he
    unfold number
    rw [he,reverse_involution K s.high hs.2.1]

end PaperCentreEndpoints
