import P196.RenewalSourceObstructions.SourceRigidity.Padded

namespace Fusion196.CompressedRankBridge
open Lychrel196 X07GuardBridge PaperX07Rigidity
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Block := Nat × Nat

def width : List Block → Nat
  | [] => 0
  | (m,_) :: xs => m + width xs

def num : List Block → Nat
  | [] => 0
  | (m,a) :: xs => a + 10^m * num xs

def scale : List Block → Nat
  | [] => 1
  | (m,_) :: xs => 10^m * scale xs

theorem scale_eq (xs : List Block) : scale xs = 10^(width xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    simp only [scale,width,ih,Nat.pow_add]

def backwards : List Block → Nat
  | [] => 0
  | (m,a) :: xs => backwards xs + scale xs * paddedReverse m a

def Bounded : List Block → Prop
  | [] => True
  | (m,a) :: xs => a < 10^m ∧ Bounded xs

def Full (xs : List Block) : Prop :=
  0 < width xs ∧ 10^(width xs - 1) ≤ num xs ∧ num xs < 10^(width xs)

theorem num_lt (xs : List Block) (h : Bounded xs) : num xs < 10^(width xs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    obtain ⟨ha,ht⟩ := h
    have hx := ih ht
    have hm := Nat.mul_le_mul_left (10^m) (show num xs ≤ 10^(width xs)-1 by omega)
    have hh : 10^m * (10^(width xs)-1) = 10^m * 10^(width xs)-10^m := by
      rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    rw [hh] at hm
    have hp : 0 < 10^m := Nat.pow_pos (by decide)
    have hP : 1 ≤ 10^(width xs) := Nat.pow_pos (by decide)
    have hprod : 10^m ≤ 10^m*10^(width xs) := by
      simpa using Nat.mul_le_mul_left (10^m) hP
    simp only [num,width,Nat.pow_add]
    omega

theorem padded_num (xs : List Block) (h : Bounded xs) :
    paddedReverse (width xs) (num xs) = backwards xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    obtain ⟨ha,ht⟩ := h
    simp only [width,num,backwards]
    rw [reverse_blocks m (width xs) a (num xs) ha (num_lt xs ht),ih ht,scale_eq]

theorem full_single (m a : Nat) (hm : 0<m) (hl : 10^(m-1)≤a) (hh : a<10^m) :
    Full [(m,a)] := by
  simpa [Full,width,num] using And.intro hm (And.intro hl hh)

theorem full_cons (m a : Nat) (xs : List Block) (ha : a<10^m) (h : Full xs) :
    Full ((m,a)::xs) := by
  obtain ⟨hw,hl,hh⟩ := h
  have hm := Nat.mul_le_mul_left (10^m) hl
  have hn := Nat.mul_le_mul_left (10^m) (show num xs ≤ 10^(width xs)-1 by omega)
  have he : 10^m * (10^(width xs)-1) = 10^m * 10^(width xs)-10^m := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [he] at hn
  have hp : 0<10^m := Nat.pow_pos (by decide)
  have hP : 1≤10^(width xs) := Nat.pow_pos (by decide)
  have hprod : 10^m≤10^m*10^(width xs) := by
    simpa using Nat.mul_le_mul_left (10^m) hP
  simp only [Full,width,num]
  rw [show m+width xs-1 = m+(width xs-1) by omega,Nat.pow_add,Nat.pow_add]
  exact ⟨by omega,by omega,by omega⟩

theorem actual_reverse (xs : List Block) (hb : Bounded xs) (hf : Full xs) :
    reverse10 (num xs) = backwards xs := by
  rw [reverse_canonical (width xs) (num xs) hf.1 hf.2.1 hf.2.2,padded_num xs hb]

def X (j : Nat) := 10^(j+1)
def P (j : Nat) := 10^(j+2)
def R (j : Nat) := 10^(j+3)
def K (j : Nat) := (R j-1)*(P j-1)
def S (j : Nat) := 11*X j*(R j-1)

def kw (j : Nat) : List Block := [(1,1),(j+1,0),(2,89),(j+1,X j-1)]
def cw0 (j : Nat) : List Block := [(2,30),(j+1,0),(2,67),(j+1,X j-1),(1,2)]
def cw1 (j : Nat) : List Block := [(2,22),(j,0),(3,747),(j,10^j-1),(2,32)]
def cw2 (j : Nat) : List Block := [(2,45),(j,10^j-1),(3,494),(j,0),(2,55)]
def sw (j : Nat) : List Block := [(j+1,0),(2,89),(j+1,X j-1),(2,10)]

theorem x_pos (j : Nat) : 0<X j := Nat.pow_pos (by decide)
theorem x_split (j : Nat) : X j=10*10^j := by simp [X,Nat.pow_succ,Nat.mul_comm]
theorem p_split (j : Nat) : P j=10*X j := by simp [P,X,Nat.pow_succ,Nat.mul_comm]
theorem r_split (j : Nat) : R j=100*X j := by
  unfold R X
  rw [show j+3=(j+1)+2 by omega]
  simp [Nat.pow_add,Nat.mul_comm]


theorem kw_bounded (j : Nat) : Bounded (kw j) := by
  have h:=x_pos j
  unfold X at h
  simp [kw,Bounded,X] <;> omega
theorem cw0_bounded (j : Nat) : Bounded (cw0 j) := by
  have h:=x_pos j
  unfold X at h
  simp [cw0,Bounded,X] <;> omega
theorem cw1_bounded (j : Nat) : Bounded (cw1 j) := by
  have h : 0<10^j := Nat.pow_pos (by decide)
  simp [cw1,Bounded] <;> omega
theorem cw2_bounded (j : Nat) : Bounded (cw2 j) := by
  have h : 0<10^j := Nat.pow_pos (by decide)
  simp [cw2,Bounded] <;> omega
theorem sw_bounded (j : Nat) : Bounded (sw j) := by
  have h:=x_pos j
  unfold X at h
  simp [sw,Bounded,X] <;> omega

theorem kw_full (j : Nat) : Full (kw j) := by
  unfold kw
  have h : 0<10^j := Nat.pow_pos (by decide)
  have hX := x_pos j
  refine full_cons 1 1 _ (by decide) (full_cons (j+1) 0 _ hX (full_cons 2 89 _ (by decide) ?_))
  apply full_single
  · omega
  · rw [show j+1-1=j by omega,x_split]
    omega
  · unfold X
    omega

theorem cw0_full (j : Nat) : Full (cw0 j) := by
  unfold cw0
  have hX:=x_pos j
  refine full_cons 2 30 _ (by decide) (full_cons (j+1) 0 _ hX
    (full_cons 2 67 _ (by decide) (full_cons (j+1) (X j-1) _ (by unfold X at hX ⊢; omega) ?_)))
  exact full_single 1 2 (by decide) (by decide) (by decide)
theorem cw1_full (j : Nat) : Full (cw1 j) := by
  unfold cw1
  have h : 0<10^j := Nat.pow_pos (by decide)
  refine full_cons 2 22 _ (by decide) (full_cons j 0 _ h (full_cons 3 747 _ (by decide)
    (full_cons j (10^j-1) _ (by omega) ?_)))
  exact full_single 2 32 (by decide) (by decide) (by decide)
theorem cw2_full (j : Nat) : Full (cw2 j) := by
  unfold cw2
  have h : 0<10^j := Nat.pow_pos (by decide)
  refine full_cons 2 45 _ (by decide) (full_cons j (10^j-1) _ (by omega)
    (full_cons 3 494 _ (by decide) (full_cons j 0 _ h ?_)))
  exact full_single 2 55 (by decide) (by decide) (by decide)
theorem sw_full (j : Nat) : Full (sw j) := by
  unfold sw
  have hX:=x_pos j
  refine full_cons (j+1) 0 _ hX (full_cons 2 89 _ (by decide)
    (full_cons (j+1) (X j-1) _ (by unfold X at hX ⊢; omega) ?_))
  exact full_single 2 10 (by decide) (by decide) (by decide)

private theorem reverse_89 : paddedReverse 2 89 = 98 := by decide +kernel
private theorem reverse_67 : paddedReverse 2 67 = 76 := by decide +kernel
private theorem reverse_30 : paddedReverse 2 30 = 3 := by decide +kernel
private theorem reverse_32 : paddedReverse 2 32 = 23 := by decide +kernel
private theorem reverse_22 : paddedReverse 2 22 = 22 := by decide +kernel
private theorem reverse_747 : paddedReverse 3 747 = 747 := by decide +kernel
private theorem reverse_494 : paddedReverse 3 494 = 494 := by decide +kernel
private theorem reverse_45 : paddedReverse 2 45 = 54 := by decide +kernel
private theorem reverse_55 : paddedReverse 2 55 = 55 := by decide +kernel
private theorem reverse_10 : paddedReverse 2 10 = 1 := by decide +kernel


private theorem reverse_X_nines (j : Nat) :
    paddedReverse (j+1) (X j-1) = X j-1 := by
  unfold X
  exact reverse_nines (j+1)

-- Explicit block evaluations, avoiding variable-length normalization by recursion.
theorem num_kw (j : Nat) : num (kw j)=1+10*(X j*(89+100*(X j-1))) := by
  simp [kw,num,X]
theorem back_kw (j : Nat) : backwards (kw j)=X j-1+X j*98+100*X j*X j := by
  simp only [kw,backwards,scale,reverse_X_nines,reverse_zero,reverse_89,reverse_one,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [X,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
theorem num_cw0 (j : Nat) : num (cw0 j)=30+100*(X j*(67+100*(X j-1+2*X j))) := by
  simp [cw0,num,X,Nat.mul_comm]
theorem back_cw0 (j : Nat) : backwards (cw0 j)=2+10*(X j-1+76*X j+300*X j*X j) := by
  simp only [cw0,backwards,scale,reverse_X_nines,reverse_zero,reverse_67,reverse_30,reverse_one,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [X,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [show (300 : Nat) = 3 * 100 by decide]
  ac_rfl
theorem num_cw1 (j : Nat) : num (cw1 j)=22+100*(10^j*(747+1000*(10^j-1+32*10^j))) := by
  simp [cw1,num,Nat.mul_comm]
theorem back_cw1 (j : Nat) : backwards (cw1 j)=23+100*(10^j-1+747*10^j+22000*10^j*10^j) := by
  simp only [cw1,backwards,scale,reverse_nines,reverse_zero,reverse_32,reverse_747,reverse_22,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem num_cw2 (j : Nat) : num (cw2 j)=45+100*(10^j-1+10^j*(494+55000*10^j)) := by
  simp [cw2,num,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
theorem back_cw2 (j : Nat) : backwards (cw2 j)=55+100*(494*10^j+1000*10^j*(10^j-1+54*10^j)) := by
  simp only [cw2,backwards,scale,reverse_nines,reverse_zero,reverse_55,reverse_494,reverse_45,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem num_sw (j : Nat) : num (sw j)=X j*(89+100*(X j-1+10*X j)) := by
  simp [sw,num,X,Nat.mul_comm]
theorem back_sw (j : Nat) : backwards (sw j)=1+100*(X j-1+98*X j) := by
  simp only [sw,backwards,scale,reverse_X_nines,reverse_zero,reverse_89,reverse_10,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [X,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem square_balance (x : Nat) (h : 0<x) :
    x*(x-1)+x=x*x := by
  have he := congrArg (fun z => x*z) (Nat.sub_add_cancel (show 1≤x by omega))
  simpa only [Nat.mul_add,Nat.mul_one] using he

private theorem mul_square (a b x : Nat) :
    (a*x)*(b*x)=(a*b)*(x*x) := by ac_rfl

theorem K_balance (j : Nat) : K j + 110*X j = 1000*(X j*X j)+1 := by
  have h:=x_pos j
  unfold K
  rw [p_split,r_split]
  have h1 := congrArg (fun z => z*(10*X j-1))
    (Nat.sub_add_cancel (show 1≤100*X j by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h1
  have h2 := congrArg (fun z => (100*X j)*z)
    (Nat.sub_add_cancel (show 1≤10*X j by omega))
  simp only [Nat.mul_add,Nat.mul_one,mul_square] at h2
  omega

theorem S_balance (j : Nat) : S j+11*X j=1100*(X j*X j) := by
  have h:=x_pos j
  unfold S
  rw [r_split]
  have he := congrArg (fun z => (11*X j)*z)
    (Nat.sub_add_cancel (show 1≤100*X j by omega))
  simp only [Nat.mul_add,Nat.mul_one,mul_square] at he
  exact he

theorem kw_balance (j : Nat) : num (kw j)+110*X j=1000*(X j*X j)+1 := by
  rw [num_kw]
  have h:=square_balance (X j) (x_pos j)
  have he : 1+10*(X j*(89+100*(X j-1))) =
      1+(10*89)*X j+(10*100)*(X j*(X j-1)) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem kw_rev_balance (j : Nat) : backwards (kw j)+1=100*(X j*X j)+99*X j := by
  rw [back_kw]
  have h:=x_pos j
  have he : X j*98=98*X j := by ac_rfl
  rw [he, Nat.mul_assoc]
  omega

theorem cw0_balance (j : Nat) : num (cw0 j)+3300*X j=30000*(X j*X j)+30 := by
  rw [num_cw0]
  have h:=square_balance (X j) (x_pos j)
  have he : 30+100*(X j*(67+100*(X j-1+2*X j))) =
      30+(100*67)*X j+(100*100)*(X j*(X j-1))+(100*100*2)*(X j*X j) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem cw0_rev_balance (j : Nat) : backwards (cw0 j)+8=3000*(X j*X j)+770*X j := by
  rw [back_cw0]
  have h:=x_pos j
  have he : 2+10*(X j-1+76*X j+300*X j*X j) =
      2+10*(X j-1)+(10*76)*X j+(10*300)*(X j*X j) := by
    simp only [Nat.mul_add]
    ac_rfl
  have hz : 10*(X j-1)+10=10*X j := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z => 10*z)
      (Nat.sub_add_cancel (show 1≤X j by omega))
  rw [he]
  omega

theorem cw1_balance (j : Nat) : num (cw1 j)+25300*10^j=3300000*(10^j*10^j)+22 := by
  rw [num_cw1]
  have h:=square_balance (10^j) (Nat.pow_pos (by decide))
  have he : 22+100*(10^j*(747+1000*(10^j-1+32*10^j))) =
      22+(100*747)*10^j+(100*1000)*(10^j*(10^j-1))+(100*1000*32)*(10^j*10^j) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem cw1_rev_balance (j : Nat) : backwards (cw1 j)+77=2200000*(10^j*10^j)+74800*10^j := by
  rw [back_cw1]
  have h : 0<10^j := Nat.pow_pos (by decide)
  have he : 23+100*(10^j-1+747*10^j+22000*10^j*10^j) =
      23+100*(10^j-1)+(100*747)*10^j+(100*22000)*(10^j*10^j) := by
    simp only [Nat.mul_add]
    ac_rfl
  have hz : 100*(10^j-1)+100=100*10^j := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z => 100*z)
      (Nat.sub_add_cancel (show 1≤10^j by omega))
  rw [he]
  omega

theorem cw2_balance (j : Nat) : num (cw2 j)+55=5500000*(10^j*10^j)+49500*10^j := by
  rw [num_cw2]
  have h : 0<10^j := Nat.pow_pos (by decide)
  have he : 45+100*(10^j-1+10^j*(494+55000*10^j)) =
      45+100*(10^j-1)+(100*494)*10^j+(100*55000)*(10^j*10^j) := by
    simp only [Nat.mul_add]
    ac_rfl
  have hz : 100*(10^j-1)+100=100*10^j := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z => 100*z)
      (Nat.sub_add_cancel (show 1≤10^j by omega))
  rw [he]
  omega

theorem cw2_rev_balance (j : Nat) : backwards (cw2 j)+50600*10^j=5500000*(10^j*10^j)+55 := by
  rw [back_cw2]
  have h:=square_balance (10^j) (Nat.pow_pos (by decide))
  have he : 55+100*(494*10^j+1000*10^j*(10^j-1+54*10^j)) =
      55+(100*494)*10^j+(100*1000)*(10^j*(10^j-1))+(100*1000*54)*(10^j*10^j) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem sw_balance (j : Nat) : num (sw j)+11*X j=1100*(X j*X j) := by
  rw [num_sw]
  have h:=square_balance (X j) (x_pos j)
  have he : X j*(89+100*(X j-1+10*X j)) =
      89*X j+100*(X j*(X j-1))+(100*10)*(X j*X j) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem sw_rev_balance (j : Nat) : backwards (sw j)+99=9900*X j := by
  rw [back_sw]
  have h:=x_pos j
  have hz : 100*(X j-1)+100=100*X j := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z => 100*z)
      (Nat.sub_add_cancel (show 1≤X j by omega))
  have he : 1+100*(X j-1+98*X j) = 1+100*(X j-1)+(100*98)*X j := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem num_kw_eq (j : Nat) : num (kw j)=K j := by
  have h:=K_balance j
  have h' := kw_balance j
  omega

theorem num_sw_eq (j : Nat) : num (sw j)=S j := by
  have h:=S_balance j
  have h' := sw_balance j
  omega

theorem num_cw0_eq (j : Nat) : num (cw0 j)=30*K j := by
  have h:=K_balance j
  have h' := cw0_balance j
  omega

private theorem x_square (j : Nat) : X j*X j=100*(10^j*10^j) := by
  rw [x_split,mul_square]

theorem step_K (j : Nat) : step (K j)=S j := by
  rw [←num_kw_eq,step,actual_reverse _ (kw_bounded j) (kw_full j)]
  have h:=kw_balance j
  have h':=kw_rev_balance j
  have hS:=S_balance j
  omega

theorem step_0 (j : Nat) : step (num (cw0 j))=num (cw1 j) := by
  rw [step,actual_reverse _ (cw0_bounded j) (cw0_full j)]
  have h:=cw0_balance j
  have h':=cw0_rev_balance j
  have h1:=cw1_balance j
  rw [x_square,x_split] at h h'
  omega

theorem step_1 (j : Nat) : step (num (cw1 j))=num (cw2 j) := by
  rw [step,actual_reverse _ (cw1_bounded j) (cw1_full j)]
  have h:=cw1_balance j
  have h':=cw1_rev_balance j
  have h2:=cw2_balance j
  omega

theorem step_2 (j : Nat) : step (num (cw2 j))=S (j+1) := by
  rw [step,actual_reverse _ (cw2_bounded j) (cw2_full j)]
  have h:=cw2_balance j
  have h':=cw2_rev_balance j
  have hS:=S_balance (j+1)
  have hx : X (j+1)=100*10^j := by
    unfold X
    rw [show j+1+1=j+2 by omega,Nat.pow_add]
    simp [Nat.mul_comm]
  rw [hx,mul_square] at hS
  omega

private theorem square_lower (x : Nat) (h : 0<x) : x≤x*x := by
  simpa using Nat.mul_le_mul_left x (show 1≤x by omega)

theorem safeK (j : Nat) : ¬Palindrome (K j) := by
  rw [←num_kw_eq]
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (kw_bounded j) (kw_full j)] at hbad
  have h:=kw_balance j
  have h':=kw_rev_balance j
  have hp:=square_lower (X j) (x_pos j)
  omega

theorem safeS (j : Nat) : ¬Palindrome (S j) := by
  rw [←num_sw_eq]
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (sw_bounded j) (sw_full j)] at hbad
  have h:=sw_balance j
  have h':=sw_rev_balance j
  have h10 : 10≤X j := by
    rw [x_split]
    have hp : 0<10^j := Nat.pow_pos (by decide)
    omega
  have hp : 10*X j≤X j*X j := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (X j) h10
  omega

theorem safe0 (j : Nat) : ¬Palindrome (num (cw0 j)) := by
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (cw0_bounded j) (cw0_full j)] at hbad
  have h:=cw0_balance j
  have h':=cw0_rev_balance j
  have hp:=square_lower (X j) (x_pos j)
  omega

theorem safe1 (j : Nat) : ¬Palindrome (num (cw1 j)) := by
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (cw1_bounded j) (cw1_full j)] at hbad
  have h:=cw1_balance j
  have h':=cw1_rev_balance j
  have hp:=square_lower (10^j) (Nat.pow_pos (by decide))
  omega

theorem safe2 (j : Nat) : ¬Palindrome (num (cw2 j)) := by
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (cw2_bounded j) (cw2_full j)] at hbad
  have h:=cw2_balance j
  have h':=cw2_rev_balance j
  have hp : 0<10^j := Nat.pow_pos (by decide)
  omega

theorem compressed_links (j : Nat) :
    step (K j)=S j ∧ ¬Palindrome (K j) ∧ ¬Palindrome (S j) ∧
    orbit (30*K j) 3=S (j+1) ∧
    (∀ t, t≤3 → ¬Palindrome (orbit (30*K j) t)) := by
  refine ⟨step_K j,safeK j,safeS j,?_,?_⟩
  · change step (step (step (30*K j)))=_
    rw [←num_cw0_eq,step_0,step_1,step_2]
  · intro t ht
    have ht' : t=0∨t=1∨t=2∨t=3 := by omega
    rcases ht' with rfl|rfl|rfl|rfl
    · change ¬Palindrome (30*K j)
      rw [←num_cw0_eq]
      exact safe0 j
    · change ¬Palindrome (step (30*K j))
      rw [←num_cw0_eq,step_0]
      exact safe1 j
    · change ¬Palindrome (step (step (30*K j)))
      rw [←num_cw0_eq,step_0,step_1]
      exact safe2 j
    · change ¬Palindrome (step (step (step (30*K j))))
      rw [←num_cw0_eq,step_0,step_1,step_2]
      exact safeS (j+1)

#print axioms compressed_links
#print axioms step_K
#print axioms step_0
#print axioms step_1
#print axioms step_2

end Fusion196.CompressedRankBridge
