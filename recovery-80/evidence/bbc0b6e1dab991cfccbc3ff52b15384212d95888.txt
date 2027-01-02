import MixedWidthSignedOracle

namespace Fusion196.ResidualPal8Relay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def word (j c a b A B : Nat) : List Block :=
  [(b,B),(j+c,10^(j+c)-1),(a,A)]

theorem word_bound (j c a b A B : Nat) (hA:A<10^a) (hB:B<10^b) :
    Bounded (word j c a b A B) := by
  have hp:0<10^(j+c):=Nat.pow_pos (by decide)
  exact ⟨hB,by omega,hA,True.intro⟩

theorem word_full (j c a b A B : Nat) (ha:0<a)
    (hlo:10^(a-1)≤A) (hA:A<10^a) (hB:B<10^b) :
    Full (word j c a b A B) := by
  have hp:0<10^(j+c):=Nat.pow_pos (by decide)
  exact full_cons b B _ hB (full_cons (j+c) (10^(j+c)-1) _ (by omega)
    (full_single a A ha hlo hA))

theorem word_width (j c a b A B : Nat) :
    width (word j c a b A B)=j+c+a+b := by simp [word,width]; omega

private theorem nine_balance (w b : Nat) :
    10^b*(10^w-1)+10^b=10^(w+b) := by
  have he:=congrArg (fun t=>10^b*t)
    (Nat.sub_add_cancel (show 1≤10^w from Nat.pow_pos (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.pow_add,Nat.mul_comm (10^w) (10^b)]
  exact he

theorem num_balance (j c a b A B : Nat) (hB:B<10^b) :
    num (word j c a b A B)+(10^b-B)=(A+1)*10^(c+b)*10^j := by
  have hb:=nine_balance (j+c) b
  have he:num (word j c a b A B)=B+10^b*(10^(j+c)-1)+A*10^(j+c+b) := by
    simp only [word,num,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.pow_add]
    ac_rfl
  rw [he]
  rw [show j+c+b=j+(c+b) by omega,Nat.pow_add 10 j (c+b)] at hb ⊢
  have he':A*(10^j*10^(c+b))=A*10^(c+b)*10^j:=by ac_rfl
  rw [he']
  simp only [Nat.add_mul,Nat.one_mul]
  have hcomm:10^j*10^(c+b)=10^(c+b)*10^j:=Nat.mul_comm _ _
  omega

theorem rev_balance (j c a b A B : Nat) (ha:0<a)
    (hlo:10^(a-1)≤A) (hA:A<10^a) (hB:B<10^b) :
    reverse10 (num (word j c a b A B))+(10^a-paddedReverse a A)=
      (paddedReverse b B+1)*10^(c+a)*10^j := by
  rw [actual_reverse _ (word_bound j c a b A B hA hB)
    (word_full j c a b A B ha hlo hA hB)]
  have hb:=nine_balance (j+c) a
  have hR:=paddedReverse_lt a A
  have he:backwards (word j c a b A B)=paddedReverse a A+
      10^a*(10^(j+c)-1)+paddedReverse b B*10^(j+c+a) := by
    simp only [word,backwards,scale,reverse_nines,Nat.mul_one,Nat.add_zero,Nat.zero_add]
    simp only [Nat.pow_add]
    ac_rfl
  rw [he]
  rw [show j+c+a=j+(c+a) by omega,Nat.pow_add 10 j (c+a)] at hb ⊢
  have he':paddedReverse b B*(10^j*10^(c+a))=
      paddedReverse b B*10^(c+a)*10^j:=by ac_rfl
  rw [he']
  simp only [Nat.add_mul,Nat.one_mul]
  have hcomm:10^j*10^(c+a)=10^(c+a)*10^j:=Nat.mul_comm _ _
  omega

-- j=E−2, so 10^E=100*10^j.
def n0 (j : Nat) := num (word j 2 1 1 8 9)
theorem n0_numeric (j : Nat) : n0 j+1=9000*10^j := by
  exact num_balance j 2 1 1 8 9 (by decide)
theorem n0_reverse (j : Nat) : reverse10 (n0 j)+2=10000*10^j := by
  have hr:=rev_balance j 2 1 1 8 9 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 1 8=8 by decide +kernel,
    show paddedReverse 1 9=9 by decide +kernel] at hr
  exact hr
theorem n0_width (j : Nat) :
    10^(j+3)≤n0 j ∧ n0 j<10^(j+4) := by
  have hf:=(word_full j 2 1 1 8 9 (by decide) (by decide) (by decide) (by decide)).2
  rw [word_width,show j+2+1+1=j+4 by omega,
    show j+4-1=j+3 by omega] at hf
  exact hf
def n1 (j : Nat) := num (word j 2 2 1 18 7)
theorem n1_numeric (j : Nat) : n1 j+3=19000*10^j := by
  exact num_balance j 2 2 1 18 7 (by decide)
theorem n1_reverse (j : Nat) : reverse10 (n1 j)+19=80000*10^j := by
  have hr:=rev_balance j 2 2 1 18 7 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 2 18=81 by decide +kernel,
    show paddedReverse 1 7=7 by decide +kernel] at hr
  exact hr
theorem n1_width (j : Nat) :
    10^(j+4)≤n1 j ∧ n1 j<10^(j+5) := by
  have hf:=(word_full j 2 2 1 18 7 (by decide) (by decide) (by decide) (by decide)).2
  rw [word_width,show j+2+2+1=j+5 by omega,
    show j+5-1=j+4 by omega] at hf
  exact hf
def n2 (j : Nat) := num (word j 1 2 2 98 78)
theorem n2_numeric (j : Nat) : n2 j+22=99000*10^j := by
  exact num_balance j 1 2 2 98 78 (by decide)
theorem n2_reverse (j : Nat) : reverse10 (n2 j)+11=88000*10^j := by
  have hr:=rev_balance j 1 2 2 98 78 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 2 98=89 by decide +kernel,
    show paddedReverse 2 78=87 by decide +kernel] at hr
  exact hr
theorem n2_width (j : Nat) :
    10^(j+4)≤n2 j ∧ n2 j<10^(j+5) := by
  have hf:=(word_full j 1 2 2 98 78 (by decide) (by decide) (by decide) (by decide)).2
  rw [word_width,show j+1+2+2=j+5 by omega,
    show j+5-1=j+4 by omega] at hf
  exact hf
def n3 (j : Nat) := num (word j 1 3 2 186 67)
theorem n3_numeric (j : Nat) : n3 j+33=187000*10^j := by
  exact num_balance j 1 3 2 186 67 (by decide)
theorem n3_reverse (j : Nat) : reverse10 (n3 j)+319=770000*10^j := by
  have hr:=rev_balance j 1 3 2 186 67 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 3 186=681 by decide +kernel,
    show paddedReverse 2 67=76 by decide +kernel] at hr
  exact hr
theorem n3_width (j : Nat) :
    10^(j+5)≤n3 j ∧ n3 j<10^(j+6) := by
  have hf:=(word_full j 1 3 2 186 67 (by decide) (by decide) (by decide) (by decide)).2
  rw [word_width,show j+1+3+2=j+6 by omega,
    show j+6-1=j+5 by omega] at hf
  exact hf
def n4 (j : Nat) := num (word j 0 3 3 956 648)
theorem n4_numeric (j : Nat) : n4 j+352=957000*10^j := by
  exact num_balance j 0 3 3 956 648 (by decide)
theorem n4_reverse (j : Nat) : reverse10 (n4 j)+341=847000*10^j := by
  have hr:=rev_balance j 0 3 3 956 648 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 3 956=659 by decide +kernel,
    show paddedReverse 3 648=846 by decide +kernel] at hr
  exact hr
theorem n4_width (j : Nat) :
    10^(j+5)≤n4 j ∧ n4 j<10^(j+6) := by
  have hf:=(word_full j 0 3 3 956 648 (by decide) (by decide) (by decide) (by decide)).2
  rw [word_width,show j+0+3+3=j+6 by omega,
    show j+6-1=j+5 by omega] at hf
  exact hf
def n5 (j : Nat) := num (word j 0 4 3 1803 307)
theorem n5_numeric (j : Nat) : n5 j+693=1804000*10^j := by
  exact num_balance j 0 4 3 1803 307 (by decide)
theorem n5_reverse (j : Nat) : reverse10 (n5 j)+6919=7040000*10^j := by
  have hr:=rev_balance j 0 4 3 1803 307 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 4 1803=3081 by decide +kernel,
    show paddedReverse 3 307=703 by decide +kernel] at hr
  exact hr
theorem n5_width (j : Nat) :
    10^(j+6)≤n5 j ∧ n5 j<10^(j+7) := by
  have hf:=(word_full j 0 4 3 1803 307 (by decide) (by decide) (by decide) (by decide)).2
  rw [word_width,show j+0+4+3=j+7 by omega,
    show j+7-1=j+6 by omega] at hf
  exact hf
def p1 (j : Nat) := num (word j 2 1 1 8 8)
theorem p1_numeric (j : Nat) : p1 j+2=9000*10^j := by
  exact num_balance j 2 1 1 8 8 (by decide)
theorem p1_reverse (j : Nat) : reverse10 (p1 j)+2=9000*10^j := by
  have hr:=rev_balance j 2 1 1 8 8 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 1 8=8 by decide +kernel] at hr
  exact hr
def p3 (j : Nat) := num (word j 1 2 2 86 68)
theorem p3_numeric (j : Nat) : p3 j+32=87000*10^j := by
  exact num_balance j 1 2 2 86 68 (by decide)
theorem p3_reverse (j : Nat) : reverse10 (p3 j)+32=87000*10^j := by
  have hr:=rev_balance j 1 2 2 86 68 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 2 86=68 by decide +kernel,
    show paddedReverse 2 68=86 by decide +kernel] at hr
  exact hr
def p5 (j : Nat) := num (word j 0 3 3 803 308)
theorem p5_numeric (j : Nat) : p5 j+692=804000*10^j := by
  exact num_balance j 0 3 3 803 308 (by decide)
theorem p5_reverse (j : Nat) : reverse10 (p5 j)+692=804000*10^j := by
  have hr:=rev_balance j 0 3 3 803 308 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 3 803=308 by decide +kernel,
    show paddedReverse 3 308=803 by decide +kernel] at hr
  exact hr
def m1 (j : Nat) := num (word j 2 1 2 8 80)
theorem m1_numeric (j : Nat) : m1 j+20=90000*10^j := by
  exact num_balance j 2 1 2 8 80 (by decide)
theorem m1_reverse (j : Nat) : reverse10 (m1 j)+2=9000*10^j := by
  have hr:=rev_balance j 2 1 2 8 80 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 1 8=8 by decide +kernel,
    show paddedReverse 2 80=8 by decide +kernel] at hr
  exact hr
def m3 (j : Nat) := num (word j 1 2 3 86 680)
theorem m3_numeric (j : Nat) : m3 j+320=870000*10^j := by
  exact num_balance j 1 2 3 86 680 (by decide)
theorem m3_reverse (j : Nat) : reverse10 (m3 j)+32=87000*10^j := by
  have hr:=rev_balance j 1 2 3 86 680 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 2 86=68 by decide +kernel,
    show paddedReverse 3 680=86 by decide +kernel] at hr
  exact hr
def m5 (j : Nat) := num (word j 0 3 4 803 3080)
theorem m5_numeric (j : Nat) : m5 j+6920=8040000*10^j := by
  exact num_balance j 0 3 4 803 3080 (by decide)
theorem m5_reverse (j : Nat) : reverse10 (m5 j)+692=804000*10^j := by
  have hr:=rev_balance j 0 3 4 803 3080 (by decide) (by decide) (by decide) (by decide)
  rw [show paddedReverse 3 803=308 by decide +kernel,
    show paddedReverse 4 3080=803 by decide +kernel] at hr
  exact hr

theorem source_formula (j : Nat) :
    n0 j=90*10^(j+2)-1 := by
  have h:=n0_numeric j
  rw [Nat.pow_add]
  have h1:90*(10^j*10^2)=9000*10^j:=by
    rw [show 9000=90*10^2 by decide]
    ac_rfl
  rw [h1]
  omega

theorem five_steps (j : Nat) :
    step (n0 j)=n1 j ∧ step (n1 j)=n2 j ∧ step (n2 j)=n3 j ∧
    step (n3 j)=n4 j ∧ step (n4 j)=n5 j := by
  unfold step
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h:=n0_numeric j
    have hr:=n0_reverse j
    have ht:=n1_numeric j
    omega
  · have h:=n1_numeric j
    have hr:=n1_reverse j
    have ht:=n2_numeric j
    omega
  · have h:=n2_numeric j
    have hr:=n2_reverse j
    have ht:=n3_numeric j
    omega
  · have h:=n3_numeric j
    have hr:=n3_reverse j
    have ht:=n4_numeric j
    omega
  · have h:=n4_numeric j
    have hr:=n4_reverse j
    have ht:=n5_numeric j
    omega

theorem six_safe (j : Nat) :
    ¬Palindrome (n0 j) ∧ ¬Palindrome (n1 j) ∧ ¬Palindrome (n2 j) ∧
    ¬Palindrome (n3 j) ∧ ¬Palindrome (n4 j) ∧ ¬Palindrome (n5 j) := by
  have hP:0<10^j:=Nat.pow_pos (by decide)
  unfold Palindrome
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h:=n0_numeric j
    have hr:=n0_reverse j
    omega
  · have h:=n1_numeric j
    have hr:=n1_reverse j
    omega
  · have h:=n2_numeric j
    have hr:=n2_reverse j
    omega
  · have h:=n3_numeric j
    have hr:=n3_reverse j
    omega
  · have h:=n4_numeric j
    have hr:=n4_reverse j
    omega
  · have h:=n5_numeric j
    have hr:=n5_reverse j
    omega

theorem actual_relay (j : Nat) :
    orbit (90*10^(j+2)-1) 5=n5 j ∧
    (∀ t,t≤5 → ¬Palindrome (orbit (90*10^(j+2)-1) t)) := by
  rw [←source_formula j]
  obtain ⟨h0,h1,h2,h3,h4⟩:=five_steps j
  obtain ⟨s0,s1,s2,s3,s4,s5⟩:=six_safe j
  constructor
  · change step (step (step (step (step (n0 j)))))=n5 j
    rw [h0,h1,h2,h3,h4]
  · intro t ht
    have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5:=by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact s0
    · change ¬Palindrome (step (n0 j))
      rw [h0]; exact s1
    · change ¬Palindrome (step (step (n0 j)))
      rw [h0,h1]; exact s2
    · change ¬Palindrome (step (step (step (n0 j))))
      rw [h0,h1,h2]; exact s3
    · change ¬Palindrome (step (step (step (step (n0 j)))))
      rw [h0,h1,h2,h3]; exact s4
    · change ¬Palindrome (step (step (step (step (step (n0 j))))))
      rw [h0,h1,h2,h3,h4]; exact s5

theorem pal_alias (j : Nat) :
    Palindrome (p1 j) ∧ Palindrome (p3 j) ∧ Palindrome (p5 j) ∧
    m1 j=10*p1 j ∧ m3 j=10*p3 j ∧ m5 j=10*p5 j ∧
    step (m1 j)=step (n1 j) ∧ step (m3 j)=step (n3 j) ∧ step (m5 j)=step (n5 j) ∧
    ¬Palindrome (m1 j) ∧ ¬Palindrome (m3 j) ∧ ¬Palindrome (m5 j) := by
  have hP:0<10^j:=Nat.pow_pos (by decide)
  have hp1:=p1_numeric j
  have hpr1:=p1_reverse j
  have hm1:=m1_numeric j
  have hmr1:=m1_reverse j
  have hn1:=n1_numeric j
  have hnr1:=n1_reverse j
  have hp3:=p3_numeric j
  have hpr3:=p3_reverse j
  have hm3:=m3_numeric j
  have hmr3:=m3_reverse j
  have hn3:=n3_numeric j
  have hnr3:=n3_reverse j
  have hp5:=p5_numeric j
  have hpr5:=p5_reverse j
  have hm5:=m5_numeric j
  have hmr5:=m5_reverse j
  have hn5:=n5_numeric j
  have hnr5:=n5_reverse j
  unfold Palindrome step
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

#print axioms five_steps
#print axioms actual_relay
#print axioms pal_alias
#print axioms n5_width
end Fusion196.ResidualPal8Relay
