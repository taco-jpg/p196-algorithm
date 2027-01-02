import CompressedRankBridge

namespace Fusion196.CompressedRankRelay179
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- j is w−4. All three literal words use their true full widths. -/
def w0 (j : Nat) : List Block :=
  [(3,179),(j,0),(4,8031),(j,10^j-1),(3,178)]
def w1 (j : Nat) : List Block :=
  [(2,50),(j+2,0),(2,34),(j+2,10^(j+2)-1),(3,114)]
def w2 (j : Nat) : List Block :=
  [(3,461),(j+1,10^(j+1)-1),(3,373),(j+1,0),(3,165)]

theorem bounded0 (j : Nat) : Bounded (w0 j) := by
  have hp : 0<10^j := Nat.pow_pos (by decide)
  simp [w0,Bounded] <;> omega
theorem bounded1 (j : Nat) : Bounded (w1 j) := by
  have hp : 0<10^(j+2) := Nat.pow_pos (by decide)
  simp [w1,Bounded] <;> omega
theorem bounded2 (j : Nat) : Bounded (w2 j) := by
  have hp : 0<10^(j+1) := Nat.pow_pos (by decide)
  simp [w2,Bounded] <;> omega

theorem full0 (j : Nat) : Full (w0 j) := by
  unfold w0
  have hp : 0<10^j := Nat.pow_pos (by decide)
  refine full_cons 3 179 _ (by decide) (full_cons j 0 _ hp (full_cons 4 8031 _ (by decide)
    (full_cons j (10^j-1) _ (by omega) ?_)))
  exact full_single 3 178 (by decide) (by decide) (by decide)
theorem full1 (j : Nat) : Full (w1 j) := by
  unfold w1
  have hp : 0<10^(j+2) := Nat.pow_pos (by decide)
  refine full_cons 2 50 _ (by decide) (full_cons (j+2) 0 _ hp (full_cons 2 34 _ (by decide)
    (full_cons (j+2) (10^(j+2)-1) _ (by omega) ?_)))
  exact full_single 3 114 (by decide) (by decide) (by decide)
theorem full2 (j : Nat) : Full (w2 j) := by
  unfold w2
  have hp : 0<10^(j+1) := Nat.pow_pos (by decide)
  refine full_cons 3 461 _ (by decide) (full_cons (j+1) (10^(j+1)-1) _ (by omega)
    (full_cons 3 373 _ (by decide) (full_cons (j+1) 0 _ hp ?_)))
  exact full_single 3 165 (by decide) (by decide) (by decide)

private theorem r179 : paddedReverse 3 179=971 := by decide +kernel
private theorem r178 : paddedReverse 3 178=871 := by decide +kernel
private theorem r8031 : paddedReverse 4 8031=1308 := by decide +kernel
private theorem r50 : paddedReverse 2 50=5 := by decide +kernel
private theorem r34 : paddedReverse 2 34=43 := by decide +kernel
private theorem r114 : paddedReverse 3 114=411 := by decide +kernel
private theorem r461 : paddedReverse 3 461=164 := by decide +kernel
private theorem r373 : paddedReverse 3 373=373 := by decide +kernel
private theorem r165 : paddedReverse 3 165=561 := by decide +kernel

theorem num0 (j : Nat) :
    num (w0 j)=179+1000*(10^j*(8031+10000*(10^j-1+178*10^j))) := by
  simp [w0,num,Nat.mul_comm]
theorem rev0 (j : Nat) :
    backwards (w0 j)=871+1000*(10^j-1+10^j*(1308+(10000*971)*10^j)) := by
  simp only [w0,backwards,scale,reverse_nines,reverse_zero,r179,r178,r8031,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem num1 (j : Nat) :
    num (w1 j)=50+100*(10^(j+2)*(34+100*(10^(j+2)-1+114*10^(j+2)))) := by
  simp [w1,num,Nat.mul_comm]
theorem rev1 (j : Nat) :
    backwards (w1 j)=411+1000*(10^(j+2)-1+10^(j+2)*(43+(100*5)*10^(j+2))) := by
  simp only [w1,backwards,scale,reverse_nines,reverse_zero,r50,r34,r114,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [show (500000 : Nat) = 5 * 100000 by decide]
  ac_rfl
theorem num2 (j : Nat) :
    num (w2 j)=461+1000*(10^(j+1)-1+10^(j+1)*(373+(1000*165)*10^(j+1))) := by
  simp [w2,num,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
theorem rev2 (j : Nat) :
    backwards (w2 j)=561+1000*(10^(j+1)*(373+1000*(10^(j+1)-1+164*10^(j+1)))) := by
  simp only [w2,backwards,scale,reverse_nines,reverse_zero,r461,r373,r165,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one]
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem square_balance179 (x : Nat) (hx : 0<x) :
    x*(x-1)+x=x*x := by
  have he := congrArg (fun z => x*z) (Nat.sub_add_cancel (show 1≤x by omega))
  simpa only [Nat.mul_add,Nat.mul_one] using he
private theorem mul_square179 (a b x : Nat) :
    (a*x)*(b*x)=(a*b)*(x*x) := by ac_rfl
private theorem square_lower179 (x : Nat) (h : 0<x) : x≤x*x := by
  simpa using Nat.mul_le_mul_left x (show 1≤x by omega)

theorem bal0 (j : Nat) :
    num (w0 j)+1969000*10^j=1790000000*(10^j*10^j)+179 := by
  rw [num0]
  have h:=square_balance179 (10^j) (Nat.pow_pos (by decide))
  have he : 179+1000*(10^j*(8031+10000*(10^j-1+178*10^j))) =
      179+(1000*8031)*10^j+(1000*10000)*(10^j*(10^j-1))+
        (1000*10000*178)*(10^j*10^j) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega
theorem balr0 (j : Nat) :
    backwards (w0 j)+129=9710000000*(10^j*10^j)+1309000*10^j := by
  rw [rev0]
  have hp : 0<10^j := Nat.pow_pos (by decide)
  have hz : 1000*(10^j-1)+1000=1000*10^j := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z=>1000*z)
      (Nat.sub_add_cancel (show 1≤10^j by omega))
  have he : 871+1000*(10^j-1+10^j*(1308+(10000*971)*10^j)) =
    871+1000*(10^j-1)+(1000*1308)*10^j+(1000*10000*971)*(10^j*10^j) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem bal1_scale (j : Nat) :
    num (w1 j)+6600*10^(j+2)=1150000*(10^(j+2)*10^(j+2))+50 := by
  rw [num1]
  have h:=square_balance179 (10^(j+2)) (Nat.pow_pos (by decide))
  have he : 50+100*(10^(j+2)*(34+100*(10^(j+2)-1+114*10^(j+2)))) =
      50+(100*34)*10^(j+2)+(100*100)*(10^(j+2)*(10^(j+2)-1))+
        (100*100*114)*(10^(j+2)*10^(j+2)) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega
theorem balr1_scale (j : Nat) :
    backwards (w1 j)+589=500000*(10^(j+2)*10^(j+2))+44000*10^(j+2) := by
  rw [rev1]
  have hp : 0<10^(j+2) := Nat.pow_pos (by decide)
  have hz : 1000*(10^(j+2)-1)+1000=1000*10^(j+2) := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z=>1000*z)
      (Nat.sub_add_cancel (show 1≤10^(j+2) by omega))
  have he : 411+1000*(10^(j+2)-1+10^(j+2)*(43+(100*5)*10^(j+2))) =
    411+1000*(10^(j+2)-1)+(1000*43)*10^(j+2)+(1000*100*5)*(10^(j+2)*10^(j+2)) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

theorem bal2_scale (j : Nat) :
    num (w2 j)+539=165000000*(10^(j+1)*10^(j+1))+374000*10^(j+1) := by
  rw [num2]
  have hp : 0<10^(j+1) := Nat.pow_pos (by decide)
  have hz : 1000*(10^(j+1)-1)+1000=1000*10^(j+1) := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z=>1000*z)
      (Nat.sub_add_cancel (show 1≤10^(j+1) by omega))
  have he : 461+1000*(10^(j+1)-1+10^(j+1)*(373+(1000*165)*10^(j+1))) =
      461+1000*(10^(j+1)-1)+(1000*373)*10^(j+1)+(1000*1000*165)*(10^(j+1)*10^(j+1)) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega
theorem balr2_scale (j : Nat) :
    backwards (w2 j)+627000*10^(j+1)=165000000*(10^(j+1)*10^(j+1))+561 := by
  rw [rev2]
  have h:=square_balance179 (10^(j+1)) (Nat.pow_pos (by decide))
  have he : 561+1000*(10^(j+1)*(373+1000*(10^(j+1)-1+164*10^(j+1)))) =
      561+(1000*373)*10^(j+1)+(1000*1000)*(10^(j+1)*(10^(j+1)-1))+
        (1000*1000*164)*(10^(j+1)*10^(j+1)) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [he]
  omega

private theorem y_split (j : Nat) : 10^(j+2)=100*10^j := by
  simp [Nat.pow_add,Nat.mul_comm]
private theorem z_split (j : Nat) : 10^(j+1)=10*10^j := by
  simp [Nat.pow_add,Nat.mul_comm]
private theorem y_square (j : Nat) : 10^(j+2)*10^(j+2)=10000*(10^j*10^j) := by
  rw [y_split,mul_square179]
private theorem z_square (j : Nat) : 10^(j+1)*10^(j+1)=100*(10^j*10^j) := by
  rw [z_split,mul_square179]

theorem bal1 (j : Nat) :
    num (w1 j)+660000*10^j=11500000000*(10^j*10^j)+50 := by
  have h:=bal1_scale j
  rw [y_square,y_split] at h
  omega
theorem balr1 (j : Nat) :
    backwards (w1 j)+589=5000000000*(10^j*10^j)+4400000*10^j := by
  have h:=balr1_scale j
  rw [y_square,y_split] at h
  omega
theorem bal2 (j : Nat) :
    num (w2 j)+539=16500000000*(10^j*10^j)+3740000*10^j := by
  have h:=bal2_scale j
  rw [z_square,z_split] at h
  omega
theorem balr2 (j : Nat) :
    backwards (w2 j)+6270000*10^j=16500000000*(10^j*10^j)+561 := by
  have h:=balr2_scale j
  rw [z_square,z_split] at h
  omega

theorem initial_eq (j : Nat) : num (w0 j)=179*K (j+1) := by
  have h:=bal0 j
  have hK := K_balance (j+1)
  have hx : X (j+1)=100*10^j := by
    unfold X
    simpa [Nat.add_assoc] using y_split j
  rw [hx,mul_square179] at hK
  omega

theorem stepA (j : Nat) : step (num (w0 j))=num (w1 j) := by
  rw [step,actual_reverse _ (bounded0 j) (full0 j)]
  have h:=bal0 j
  have h':=balr0 j
  have h1:=bal1 j
  omega
theorem stepB (j : Nat) : step (num (w1 j))=num (w2 j) := by
  rw [step,actual_reverse _ (bounded1 j) (full1 j)]
  have h:=bal1 j
  have h':=balr1 j
  have h2:=bal2 j
  omega
theorem stepC (j : Nat) : step (num (w2 j))=num (cw1 (j+2)) := by
  rw [step,actual_reverse _ (bounded2 j) (full2 j)]
  have h:=bal2 j
  have h':=balr2 j
  have h3:=cw1_balance (j+2)
  rw [y_square,y_split] at h3
  omega

theorem safeA (j : Nat) : ¬Palindrome (num (w0 j)) := by
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (bounded0 j) (full0 j)] at hbad
  have h:=bal0 j
  have h':=balr0 j
  have hp:=square_lower179 (10^j) (Nat.pow_pos (by decide))
  omega
theorem safeB (j : Nat) : ¬Palindrome (num (w1 j)) := by
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (bounded1 j) (full1 j)] at hbad
  have h:=bal1 j
  have h':=balr1 j
  have hp:=square_lower179 (10^j) (Nat.pow_pos (by decide))
  omega
theorem safeC (j : Nat) : ¬Palindrome (num (w2 j)) := by
  intro hbad
  unfold Palindrome at hbad
  rw [actual_reverse _ (bounded2 j) (full2 j)] at hbad
  have h:=bal2 j
  have h':=balr2 j
  have hp : 0<10^j := Nat.pow_pos (by decide)
  omega

theorem relay179 (j : Nat) :
    orbit (179*K (j+1)) 5 = S (j+3) ∧
    ∀ t, t≤5 → ¬Palindrome (orbit (179*K (j+1)) t) := by
  constructor
  · change step (step (step (step (step (179*K (j+1))))))=_
    rw [←initial_eq,stepA,stepB,stepC,step_1,step_2]
  · intro t ht
    have ht' : t=0∨t=1∨t=2∨t=3∨t=4∨t=5 := by omega
    rcases ht' with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬Palindrome (179*K (j+1))
      rw [←initial_eq]
      exact safeA j
    · change ¬Palindrome (step (179*K (j+1)))
      rw [←initial_eq,stepA]
      exact safeB j
    · change ¬Palindrome (step (step (179*K (j+1))))
      rw [←initial_eq,stepA,stepB]
      exact safeC j
    · change ¬Palindrome (step (step (step (179*K (j+1)))))
      rw [←initial_eq,stepA,stepB,stepC]
      exact safe1 (j+2)
    · change ¬Palindrome (step (step (step (step (179*K (j+1))))))
      rw [←initial_eq,stepA,stepB,stepC,step_1]
      exact safe2 (j+2)
    · change ¬Palindrome (step (step (step (step (step (179*K (j+1)))))))
      rw [←initial_eq,stepA,stepB,stepC,step_1,step_2]
      exact safeS (j+3)

#print axioms relay179
#print axioms stepA
#print axioms stepB
#print axioms stepC
end Fusion196.CompressedRankRelay179
