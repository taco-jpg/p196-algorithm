import P196.Foundations.LychrelDigitSums

namespace Fusion196.BinaryPalBorrowGauge
open Lychrel196 DecimalDigits
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def shift (c : Nat → Nat) (r i : Nat) : Nat :=
  if r ≤ i then c (i-r) else 0

def borrow (c : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if shift c r i < c i + borrow c r i then 1 else 0

def digit (c : Nat → Nat) (r k i : Nat) : Nat :=
  k*shift c r i+10*borrow c r (i+1)-(k*c i+borrow c r i)

theorem shift_bound (c : Nat → Nat) (r i : Nat) (hc : ∀ j, c j≤1) :
    shift c r i≤1 := by
  unfold shift
  split
  · exact hc _
  · decide

theorem borrow_bound (c : Nat → Nat) (r i : Nat) : borrow c r i≤1 := by
  cases i with
  | zero => simp [borrow]
  | succ i =>
    simp only [borrow]
    split <;> decide

theorem digit_balance (c : Nat → Nat) (r k i : Nat)
    (hc : ∀ j, c j≤1) (hk : k=1 ∨ k=9) :
    digit c r k i+k*c i+borrow c r i =
      k*shift c r i+10*borrow c r (i+1) := by
  have hs:=shift_bound c r i hc
  have hb:=borrow_bound c r i
  have hci:=hc i
  rcases hk with hk|hk <;> subst k
  all_goals
    unfold digit
    simp only [borrow]
    split <;> omega

theorem digit_bound (c : Nat → Nat) (r k i : Nat)
    (hc : ∀ j, c j≤1) (hk : k=1 ∨ k=9) :
    digit c r k i≤9 := by
  have hs:=shift_bound c r i hc
  have hb:=borrow_bound c r i
  have hci:=hc i
  rcases hk with hk|hk <;> subst k
  all_goals
    unfold digit
    simp only [borrow]
    split <;> omega

theorem value_balanced (c : Nat → Nat) (r k L : Nat)
    (hc : ∀ j, c j≤1) (hk : k=1 ∨ k=9) :
    value (digit c r k) L + k*value c L =
      k*value (shift c r) L+borrow c r L*10^L := by
  induction L with
  | zero => simp [value,borrow]
  | succ L ih =>
    have h:=congrArg (fun z=>z*10^L) (digit_balance c r k L hc hk)
    simp only [Nat.add_mul] at h
    rw [show k*c L*10^L=k*(c L*10^L) by ac_rfl,
      show k*shift c r L*10^L=k*(shift c r L*10^L) by ac_rfl,
      show 10*borrow c r (L+1)*10^L=borrow c r (L+1)*10^(L+1) by
        rw [Nat.pow_succ]; ac_rfl] at h
    simp only [value,Nat.mul_add]
    omega

theorem shift_succ (c : Nat → Nat) (r i : Nat) :
    shift c (r+1) (i+1)=shift c r i := by
  unfold shift
  by_cases h:r≤i
  · rw [if_pos (by omega),if_pos h,show i+1-(r+1)=i-r by omega]
  · rw [if_neg (by omega),if_neg h]

theorem shift_value (c : Nat → Nat) (t r : Nat) :
    value (shift c r) (t+r)=10^r*value c t := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,Nat.pow_zero,Nat.one_mul]
    apply value_congr
    intro i _
    simp [shift]
  | succ r ih =>
    rw [show t+(r+1)=(t+r)+1 by omega,value_shift]
    have h : value (fun i=>shift c (r+1) (i+1)) (t+r)=
        value (shift c r) (t+r) := by
      apply value_congr
      intro i _
      exact shift_succ c r i
    rw [h,ih,show shift c (r+1) 0=0 by simp [shift],Nat.zero_add,Nat.pow_succ]
    ac_rfl

theorem padded_value (c : Nat → Nat) (t r : Nat)
    (hz : ∀ i, t≤i → c i=0) :
    value c (t+r)=value c t := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show t+(r+1)=(t+r)+1 by omega]
    simp [value,ih,hz (t+r) (by omega)]

theorem value_lt_pow (d : Nat → Nat) (L : Nat)
    (hd : ∀ i, i<L → d i≤9) : value d L<10^L := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    have h1:=ih (fun i hi=>hd i (by omega))
    have h2:=Nat.mul_le_mul_right (10^L) (hd L (by omega))
    simp only [value,Nat.pow_succ]
    rw [Nat.mul_comm (10^L) 10]
    omega

theorem value_ge_pow (d : Nat → Nat) (L : Nat)
    (hL : 0<L) (hl : 0<d (L-1)) : 10^(L-1)≤value d L := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
  change 0<d j at hl
  change 10^j≤value d j+d j*10^j
  have h:=Nat.mul_le_mul_right (10^j) (show 1≤d j by omega)
  simp only [Nat.one_mul] at h
  omega

theorem reflected_shift (c : Nat → Nat) (t r i : Nat)
    (hz : ∀ j, t≤j → c j=0)
    (hp : ∀ j, j<t → c j=c (t-1-j)) (hi : i<t+r) :
    shift c r (t+r-1-i)=c i := by
  unfold shift
  by_cases hit:i<t
  · rw [if_pos (by omega),show t+r-1-i-r=t-1-i by omega]
    exact (hp i hit).symm
  · rw [if_neg (by omega),hz i (by omega)]

theorem reflected_c (c : Nat → Nat) (t r i : Nat)
    (hz : ∀ j, t≤j → c j=0)
    (hp : ∀ j, j<t → c j=c (t-1-j)) (hi : i<t+r) :
    c (t+r-1-i)=shift c r i := by
  have h:=reflected_shift c t r (t+r-1-i) hz hp (by omega)
  rw [show t+r-1-(t+r-1-i)=i by omega] at h
  exact h.symm

theorem raw_eq (c : Nat → Nat) (t r i : Nat)
    (hc : ∀ j, c j≤1) (hz : ∀ j,t≤j → c j=0)
    (hp : ∀ j,j<t → c j=c (t-1-j)) (hi : i<t+r) :
    columnSum (digit c r 1) (t+r) i=columnSum (digit c r 9) (t+r) i := by
  let j:=t+r-1-i
  have h1:=digit_balance c r 1 i hc (Or.inl rfl)
  have h2:=digit_balance c r 1 j hc (Or.inl rfl)
  have h3:=digit_balance c r 9 i hc (Or.inr rfl)
  have h4:=digit_balance c r 9 j hc (Or.inr rfl)
  have h5 : shift c r j=c i := reflected_shift c t r i hz hp hi
  have h6 : shift c r i=c j := (reflected_c c t r i hz hp hi).symm
  rw [h6] at h1 h3
  rw [h5] at h2 h4
  change digit c r 1 i+digit c r 1 j=digit c r 9 i+digit c r 9 j
  omega

theorem top_shift (c : Nat → Nat) (t r : Nat)
    (ht : 2≤t) (hr : 0<r) (hl : c (t-1)=1) :
    shift c r (t+r-1)=1 := by
  unfold shift
  rw [if_pos (by omega),show t+r-1-r=t-1 by omega,hl]

theorem top_borrow (c : Nat → Nat) (t r : Nat)
    (ht : 2≤t) (hr : 0<r)
    (hz : ∀ j,t≤j → c j=0) (hl : c (t-1)=1) :
    borrow c r (t+r)=0 := by
  have h:=top_shift c t r ht hr hl
  have hb:=borrow_bound c r (t+r-1)
  rw [show t+r=(t+r-1)+1 by omega]
  simp only [borrow]
  rw [h,hz (t+r-1) (by omega)]
  exact if_neg (by omega)

theorem top_digit (c : Nat → Nat) (t r k : Nat)
    (ht : 2≤t) (hr : 0<r)
    (hz : ∀ j,t≤j → c j=0) (hl : c (t-1)=1) :
    digit c r k (t+r-1)=k-borrow c r (t+r-1) := by
  unfold digit
  rw [top_shift c t r ht hr hl,
    show t+r-1+1=t+r by omega,top_borrow c t r ht hr hz hl,
    hz (t+r-1) (by omega)]
  simp

theorem units_digit (c : Nat → Nat) (r k : Nat)
    (hr : 0<r) (h0:c 0=1) (_hk:k=1 ∨ k=9) :
    digit c r k 0=10-k := by
  have hs : shift c r 0=0 := by simp [shift,show ¬r≤0 by omega]
  have hb : borrow c r 1=1 := by simp [borrow,hs,h0]
  simp [digit,hs,h0,borrow,hb]

def N (c : Nat → Nat) (t r : Nat) := (10^r-1)*value c t

theorem actual_value (c : Nat → Nat) (t r k : Nat)
    (ht : 2≤t) (hr : 0<r) (hc : ∀ j,c j≤1)
    (hz : ∀ j,t≤j → c j=0) (hl:c (t-1)=1) (hk:k=1 ∨ k=9) :
    value (digit c r k) (t+r)=k*N c t r := by
  have h1:=value_balanced c r k (t+r) hc hk
  rw [padded_value c t r hz,shift_value c t r,
    top_borrow c t r ht hr hz hl] at h1
  simp only [Nat.zero_mul,Nat.add_zero] at h1
  have h2:=congrArg (fun z=>z*value c t)
    (Nat.sub_add_cancel (show 1≤10^r from Nat.pow_pos (by decide)))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  change N c t r+value c t=10^r*value c t at h2
  rw [←h2,Nat.mul_add] at h1
  omega

theorem width_guard_iff (c : Nat → Nat) (t r : Nat)
    (ht : 2≤t) (hr : 0<r) (hc : ∀ j,c j≤1)
    (hz : ∀ j,t≤j → c j=0) (hl:c (t-1)=1) :
    10^(t+r-1)≤N c t r ↔ borrow c r (t+r-1)=0 := by
  have hv:=actual_value c t r 1 ht hr hc hz hl (Or.inl rfl)
  simp only [Nat.one_mul] at hv
  have hlead:=top_digit c t r 1 ht hr hz hl
  have hb:=borrow_bound c r (t+r-1)
  constructor
  · intro hw
    by_cases h : borrow c r (t+r-1)=0
    · exact h
    · have hzero : digit c r 1 (t+r-1)=0 := by omega
      have hval : value (digit c r 1) ((t+r-1)+1)=value (digit c r 1) (t+r-1) := by
        simp only [value,hzero,Nat.zero_mul,Nat.add_zero]
      rw [show t+r-1+1=t+r by omega] at hval
      have hlt:=value_lt_pow (digit c r 1) (t+r-1)
        (fun i _=>digit_bound c r 1 i hc (Or.inl rfl))
      omega
  · intro h
    have htpos : 0<digit c r 1 (t+r-1) := by omega
    rw [←hv]
    exact value_ge_pow _ _ (by omega) htpos

theorem clear_at (c : Nat → Nat) (r i : Nat)
    (hs : shift c r i=1) (hz : c i=0) :
    borrow c r (i+1)=0 := by
  have hb:=borrow_bound c r i
  simp only [borrow,hs,hz,Nat.zero_add]
  exact if_neg (by omega)

theorem clear_persists (c : Nat → Nat) (r t i : Nat)
    (hz : ∀ j,t≤j → c j=0) (hit:t≤i) (hi:borrow c r i=0)
    (n : Nat) : borrow c r (i+n)=0 := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [show i+(n+1)=i+n+1 by omega]
    simp [borrow,hz (i+n) (by omega),ih]

theorem disjoint_guard (c : Nat → Nat) (t r : Nat)
    (ht:2≤t) (hrt:t≤r) (hz:∀ j,t≤j → c j=0) (h0:c 0=1) :
    borrow c r (t+r-1)=0 := by
  have hs : shift c r r=1 := by simp [shift,h0]
  have hi :=clear_at c r r hs (hz r hrt)
  have he:=clear_persists c r t (r+1) hz (by omega) hi (t-2)
  rw [show r+1+(t-2)=t+r-1 by omega] at he
  exact he

theorem leading11_guard (c : Nat → Nat) (t r : Nat)
    (ht:2≤t) (hr:2≤r) (hz:∀ j,t≤j → c j=0) (h1:c (t-2)=1) :
    borrow c r (t+r-1)=0 := by
  have hs : shift c r (t+r-2)=1 := by
    unfold shift
    rw [if_pos (by omega),show t+r-2-r=t-2 by omega,h1]
  have h:=clear_at c r (t+r-2) hs (hz _ (by omega))
  rw [show t+r-2+1=t+r-1 by omega] at h
  exact h

/-- All widths, genuine original numeric same-next, and nonpalindromic
sources and common successor.  The width premise is the exact guard. -/
theorem binary_pal_mask_gauge (c : Nat → Nat) (t r : Nat)
    (ht : 2≤t) (hr : 0<r)
    (hc : ∀ j,c j≤1) (hz : ∀ j,t≤j → c j=0)
    (hp : ∀ j,j<t → c j=c (t-1-j)) (hl : c (t-1)=1)
    (hw : 10^(t+r-1)≤N c t r) :
    Canonical (N c t r) (digit c r 1) (t+r) ∧
    Canonical (9*N c t r) (digit c r 9) (t+r) ∧
    (∀ i,i<t+r → columnSum (digit c r 1) (t+r) i=
      columnSum (digit c r 9) (t+r) i) ∧
    step (N c t r)=step (9*N c t r) ∧
    ¬Palindrome (N c t r) ∧ ¬Palindrome (9*N c t r) ∧
    ¬Palindrome (step (N c t r)) ∧
    Canonical (step (N c t r)) (extended (columnSum (digit c r 1) (t+r)) (t+r)) (t+r+1) := by
  let L:=t+r
  let d:=digit c r 1
  let e:=digit c r 9
  have hL : 0<L := by dsimp [L]; omega
  have h0 : c 0=1 := by
    have h:=hp 0 (by omega)
    simpa [hl] using h
  have hg:=(width_guard_iff c t r ht hr hc hz hl).mp hw
  have hd0 : d 0=9 := by
    simpa [d] using units_digit c r 1 hr h0 (Or.inl rfl)
  have he0 : e 0=1 := by
    simpa [e] using units_digit c r 9 hr h0 (Or.inr rfl)
  have hdt : d (L-1)=1 := by
    simpa [d,L,hg] using top_digit c t r 1 ht hr hz hl
  have het : e (L-1)=9 := by
    simpa [e,L,hg] using top_digit c t r 9 ht hr hz hl
  have hd : ∀ i,i<L → d i≤9 := fun i _=>digit_bound c r 1 i hc (Or.inl rfl)
  have he : ∀ i,i<L → e i≤9 := fun i _=>digit_bound c r 9 i hc (Or.inr rfl)
  have hvd : value d L=N c t r := by
    simpa [d,L] using actual_value c t r 1 ht hr hc hz hl (Or.inl rfl)
  have hve : value e L=9*N c t r := actual_value c t r 9 ht hr hc hz hl (Or.inr rfl)
  have hs : ∀ i,i<L → columnSum d L i=columnSum e L i :=
    fun i hi=>raw_eq c t r i hc hz hp hi
  have hqd0 : columnSum d L 0=10 := by simp [columnSum,reflected,hd0,hdt]
  have hqdtop : columnSum d L (L-1)=10 := by
    simp [columnSum,reflected,hd0,hdt]
  have hnD : ¬Palindrome (value d L) := by
    intro h
    have h':=(palindrome_value_iff d L hd (Or.inr (by omega))).mp h 0 hL
    rw [hd0,show L-1-0=L-1 by omega,hdt] at h'
    omega
  have hnE : ¬Palindrome (value e L) := by
    intro h
    have h':=(palindrome_value_iff e L he (Or.inr (by omega))).mp h 0 hL
    rw [he0,show L-1-0=L-1 by omega,het] at h'
    omega
  have hsD : ¬Palindrome (step (value d L)) := by
    intro h
    rcases (step_palindrome_iff d L hL hd (by omega)).mp h with h|h
    · have hh:=h 0 hL
      omega
    · omega
  have hstepD : step (value d L)=value (columnSum d L) L := by
    rw [step,reverse10_value d L hd (Or.inr (by omega))]
    exact (value_add d (reflected d L) L).symm
  have hstepE : step (value e L)=value (columnSum e L) L := by
    rw [step,reverse10_value e L he (Or.inr (by omega))]
    exact (value_add e (reflected e L) L).symm
  have hsame : step (value d L)=step (value e L) := by
    rw [hstepD,hstepE]
    exact value_congr _ _ L hs
  have hcarry :=carry_bounded (columnSum d L) L (columnSum_bounded d L hd) (L-1) (by omega)
  have hgrowth : carry (columnSum d L) L=1 := by
    have hx := congrArg (carry (columnSum d L)) (show L=(L-1)+1 by omega)
    rw [hx]
    simp only [carry]
    rw [hqdtop]
    omega
  have hcanon : Canonical (step (value d L)) (extended (columnSum d L) L) (L+1) := by
    refine ⟨by omega,?_,?_,?_⟩
    · intro i _
      unfold extended
      split
      · exact output_bounded _ _
      · omega
    · simp [extended,hgrowth]
    · rw [value_extended,step_value d L hd (Or.inr (by omega))]
  have hdLead : 0<d (L-1) := by rw [hdt]; decide
  have heLead : 0<e (L-1) := by rw [het]; decide
  refine ⟨⟨hL,hd,hdLead,hvd⟩,⟨hL,he,heLead,hve⟩,hs,?_,?_,?_,?_,?_⟩
  · simpa [hvd,hve] using hsame
  · simpa [hvd] using hnD
  · simpa [hve] using hnE
  · simpa [hvd] using hsD
  · simpa [hvd,L,d] using hcanon

#print axioms width_guard_iff
#print axioms raw_eq
#print axioms disjoint_guard
#print axioms leading11_guard
#print axioms binary_pal_mask_gauge
end Fusion196.BinaryPalBorrowGauge
