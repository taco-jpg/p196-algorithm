import P196.Periodic.Centres.CentreEndpoints.Transition

/-! The complete two-transition obstruction for one-digit end blocks. -/
namespace PaperCentreEndpoints
open X07GuardBridge PaperX07Rigidity Lychrel196

theorem one_sums (s : State) (hs : Valid 1 s) :
    lowerSum 1 s=s.high+s.low ∧ upperSum 1 s=s.high+s.low+middleCarry s.digit := by
  have ha : s.high<10 := hs.2.1
  have hb : s.low<10 := hs.2.2.2
  simp only [lowerSum,upperSum,reverse_one,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  constructor
  · omega
  · trivial

theorem one_low_digit_pal (s : State) (hs : Valid 1 s) (he : Enabled 1 s) (hd : s.digit≤4) :
    (next 1 s).high=(next 1 s).low := by
  have hc : middleCarry s.digit=0 := by unfold middleCarry; omega
  obtain ⟨hl,hu⟩:=one_sums s hs
  have hb:=he.2.1
  simp only [hl,hc,Nat.zero_add,Nat.one_mul,Nat.pow_one] at hb
  simp only [next,hu,hl,hc,Nat.add_zero,Nat.zero_mul,Nat.sub_zero,if_pos hb]

theorem one_high_digit_shape (s : State) (hs : Valid 1 s) (he : Enabled 1 s) (hd : 5≤s.digit) :
    (next 1 s).high=1 ∧ (next 1 s).low+1=(next 1 s).digit ∧
      (next 1 s).digit≤9 := by
  have hdb:=hs.2.2.1
  have ha : s.high<10 := hs.2.1
  have hb : s.low<10 := hs.2.2.2
  have hc : middleCarry s.digit=1 := by unfold middleCarry; omega
  obtain ⟨hl,hu⟩:=one_sums s hs
  have he0:=he.1
  have he1:=he.2.2
  simp only [hl,hu,hc,Nat.one_mul,Nat.pow_one] at he0 he1
  have ho : ¬s.high+s.low+1<10 := by omega
  have hr:=he1.resolve_left ho
  have hg : digitNext s.digit=2*s.digit-9 := by simp [digitNext,hc]
  have hh : s.high+s.low=2*s.digit := by omega
  simp only [next,hu,hl,hc,Nat.pow_one,if_neg ho,Nat.one_mul]
  rw [hg]
  omega

/-- Every two accepted endpoint edges at K=1 hit equal end digits. -/
theorem one_endpoint_obstruction (s : State) (hs : Valid 1 s)
    (he : Enabled 1 s) (hn : Enabled 1 (next 1 s)) :
    (next 1 s).high=(next 1 s).low ∨ (next 1 (next 1 s)).high=(next 1 (next 1 s)).low := by
  by_cases hd : s.digit≤4
  · exact Or.inl (one_low_digit_pal s hs he hd)
  · obtain ⟨ha,hb,hg⟩:=one_high_digit_shape s hs he (by omega)
    have hv:=next_valid 1 s (by decide) hs he
    have hl:=(one_sums (next 1 s) hv).1
    have hlo:=hn.1
    rw [hl,ha] at hlo
    simp only [middleCarry,Nat.pow_one] at hlo
    have hd' : (next 1 s).digit≤4 := by omega
    exact Or.inr (one_low_digit_pal _ hv hn hd')

theorem one_end_two_transition_palindrome (s t u : State) (k j l : Nat)
    (hs : Valid 1 s) (ht : Valid 1 t) (hu : Valid 1 u) (hk : 2≤k)
    (he : step (number 1 s k)=number 1 t j) (hf : step (number 1 t j)=number 1 u l) :
    Palindrome (number 1 t j) ∨ Palindrome (number 1 u l) := by
  obtain ⟨he',het,hej⟩:=actual_transition_necessary 1 s t k j (by decide) hk hs ht he
  have hj : 2≤j := by omega
  obtain ⟨hf',hfu,_⟩:=actual_transition_necessary 1 t u j l (by decide) hj ht hu hf
  have hn : Enabled 1 (next 1 s) := by rwa [←het]
  rcases one_endpoint_obstruction s hs he' hn with h|h
  · left
    apply (number_palindrome_iff 1 t j (by decide) ht).mpr
    rw [reverse_one,Nat.mod_eq_of_lt ht.2.1]
    simpa only [←het] using h.symm
  · right
    apply (number_palindrome_iff 1 u l (by decide) hu).mpr
    rw [reverse_one,Nat.mod_eq_of_lt hu.2.1]
    simpa only [←het,←hfu] using h.symm

def UniformClass (K n : Nat) : Prop := ∃s k,Valid K s ∧ 2≤k ∧ n=number K s k

/-- No width cutoff: this includes the initial four-digit (k=2) boundary. -/
theorem one_digit_palindrome_or_exit (n : Nat)
    (h0 : UniformClass 1 n) (h1 : UniformClass 1 (step n)) (h2 : UniformClass 1 (step (step n))) :
    Palindrome (step n) ∨ Palindrome (step (step n)) := by
  obtain ⟨s,k,hs,hk,rfl⟩:=h0
  obtain ⟨t,j,ht,hj,he⟩:=h1
  obtain ⟨u,l,hu,hl,hf⟩:=h2
  have hh:=one_end_two_transition_palindrome s t u k j l hs ht hu hk he (by rwa [he] at hf)
  rwa [←he,←hf] at hh

end PaperCentreEndpoints
