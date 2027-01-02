import P196.RenewalSourceObstructions.SourceRigidity.Padded

namespace Fusion196.WholeAdaptiveK
open Lychrel196 X07GuardBridge PaperX07Rigidity
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def C (m a x b : Nat) : Nat := b + 10 * (x + 10^m*a)

theorem C_bounds (m a x b : Nat) (ha:0<a) (ha':a<10)
    (hx:x<10^m) (hb:b<10) :
    10^(m+1)≤C m a x b ∧ C m a x b<10^(m+2) := by
  have hLo:=Nat.mul_le_mul_left (10^m) (show 1≤a by omega)
  have hHi:=Nat.mul_le_mul_left (10^m) (show a≤9 by omega)
  unfold C
  simp only [Nat.pow_add, show (10:Nat)^1=10 by decide, show (10:Nat)^2=100 by decide]
  omega

theorem reverse_C (m a x b : Nat) (ha:0<a) (ha':a<10)
    (hx:x<10^m) (hb:b<10) :
    reverse10 (C m a x b)=C m b (R m x) a := by
  have q:=ordinary_reverse_three_blocks 1 m 1 b x a
    (by simpa using hb) hx (by simpa using ha') (by decide)
    (by simpa using ha)
  simpa [C, reverse_one, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb] using q

theorem step_C (m a x b : Nat) (ha:0<a) (ha':a<10)
    (hx:x<10^m) (hb:b<10) :
    step (C m a x b)=(a+b)+10*(x+R m x+10^m*(a+b)) := by
  rw [step,reverse_C m a x b ha ha' hx hb]
  unfold C
  simp only [Nat.mul_add]
  omega

theorem nonpal_C (m a x b : Nat) (ha:0<a) (ha':a<10)
    (hx:x<10^m) (hb:b<10) (hne:a≠b) :
    ¬ Palindrome (C m a x b) := by
  intro h
  unfold Palindrome at h
  rw [reverse_C m a x b ha ha' hx hb] at h
  unfold C at h
  omega

theorem nonpal_inner (m a x : Nat) (ha:0<a) (ha':a<10)
    (hx:x<10^m) (hne:x≠R m x) :
    ¬ Palindrome (C m a x a) := by
  intro h
  unfold Palindrome at h
  rw [reverse_C m a x a ha ha' hx ha'] at h
  unfold C at h
  omega

def S (m k : Nat) := k+R m k
def T (m k : Nat) := S m k+R m (S m k)
def VA (m k : Nat) := T m k-10^m
def UA (m k : Nat) := VA m k+R m (VA m k)
def nextA (m k : Nat) := UA m k+R m (UA m k)+1

def VB (m k : Nat) := T m k+R m (T m k)-10^m
def EB (m k : Nat) := VB m k+R m (VB m k)-10^m
def nextB (m k : Nat) := EB m k+10*R m (EB m k)+1
def val (m k : Nat) := C m 1 k 0

structure GuardA (m k : Nat) : Prop where
  klt : k<10^m
  slt : S m k<10^m
  tgrow : 10^m≤T m k
  ult : UA m k<10^m
  ssafe : S m k≠R m (S m k)
  usafe : UA m k≠R m (UA m k)

structure GuardB (m k : Nat) : Prop where
  klt : k<10^m
  slt : S m k<10^m
  tlt : T m k<10^m
  ugrow : 10^m≤T m k+R m (T m k)
  dgrow : 10^m≤VB m k+R m (VB m k)
  ssafe : S m k≠R m (S m k)
  tsafe : T m k≠R m (T m k)

/-- A: the original four-clock branch, with the exact containing widths. -/
theorem branchA (m k : Nat) (h:GuardA m k) :
    VA m k<10^m ∧ nextA m k<10^(m+1) ∧
    orbit (val m k) 1=C m 1 (S m k) 1 ∧
    orbit (val m k) 2=C m 3 (VA m k) 2 ∧
    orbit (val m k) 3=C m 5 (UA m k) 5 ∧
    orbit (val m k) 4=val (m+1) (nextA m k) ∧
    (∀j,j<4→¬Palindrome (orbit (val m k) j)) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hv:VA m k<10^m := by
    have hr:=paddedReverse_lt m (S m k)
    have hs:=h.slt
    unfold VA T
    omega
  have hn:nextA m k<10^(m+1) := by
    have hr:=paddedReverse_lt m (UA m k)
    have hu:=h.ult
    unfold nextA
    rw [Nat.pow_succ]
    omega
  have e1:step (C m 1 k 0)=C m 1 (S m k) 1 := by
    rw [step_C _ _ _ _ (by decide) (by decide) h.klt (by decide)]
    unfold C S
    omega
  have e2:step (C m 1 (S m k) 1)=C m 3 (VA m k) 2 := by
    rw [step_C _ _ _ _ (by decide) (by decide) h.slt (by decide)]
    have hV:VA m k+10^m=T m k:=Nat.sub_add_cancel h.tgrow
    change VA m k+10^m=S m k+R m (S m k) at hV
    unfold C
    omega
  have e3:step (C m 3 (VA m k) 2)=C m 5 (UA m k) 5 := by
    rw [step_C _ _ _ _ (by decide) (by decide) hv (by decide)]
    unfold C UA
    omega
  have e4:step (C m 5 (UA m k) 5)=C (m+1) 1 (nextA m k) 0 := by
    rw [step_C _ _ _ _ (by decide) (by decide) h.ult (by decide)]
    unfold C nextA
    rw [Nat.pow_succ]
    omega
  refine ⟨hv,hn,?_,?_,?_,?_,?_⟩
  · exact e1
  · change step (step (C m 1 k 0))=_
    rw [e1,e2]
  · change step (step (step (C m 1 k 0)))=_
    rw [e1,e2,e3]
  · change step (step (step (step (C m 1 k 0))))=_
    rw [e1,e2,e3,e4]; rfl
  · intro j hj
    have hj':j=0∨j=1∨j=2∨j=3:=by omega
    rcases hj' with rfl|rfl|rfl|rfl
    · exact nonpal_C _ _ _ _ (by decide) (by decide) h.klt (by decide) (by decide)
    · change ¬Palindrome (step (C m 1 k 0))
      rw [e1]
      exact nonpal_inner _ _ _ (by decide) (by decide) h.slt h.ssafe
    · change ¬Palindrome (step (step (C m 1 k 0)))
      rw [e1,e2]
      exact nonpal_C _ _ _ _ (by decide) (by decide) hv (by decide) (by decide)
    · change ¬Palindrome (step (step (step (C m 1 k 0))))
      rw [e1,e2,e3]
      exact nonpal_inner _ _ _ (by decide) (by decide) h.ult h.usafe

/-- B: five-clock branch for arbitrary padded K, not only K=04 H 04. -/
theorem branchB (m k : Nat) (h:GuardB m k) :
    VB m k<10^m ∧ EB m k<10^m ∧ nextB m k<10^(m+2) ∧
    orbit (val m k) 1=C m 1 (S m k) 1 ∧
    orbit (val m k) 2=C m 2 (T m k) 2 ∧
    orbit (val m k) 3=C m 5 (VB m k) 4 ∧
    orbit (val m k) 4=C (m+1) 1 (EB m k) 9 ∧
    orbit (val m k) 5=val (m+2) (nextB m k) ∧
    (∀j,j<5→¬Palindrome (orbit (val m k) j)) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hv:VB m k<10^m:=by
    have hr:=paddedReverse_lt m (T m k)
    have ht:=h.tlt
    unfold VB
    omega
  have he:EB m k<10^m:=by
    have hr:=paddedReverse_lt m (VB m k)
    unfold EB
    omega
  have hwide:EB m k<10^(m+1):=by rw [Nat.pow_succ]; omega
  have hn:nextB m k<10^(m+2):=by
    have hr:=paddedReverse_lt m (EB m k)
    unfold nextB
    rw [Nat.pow_add]
    simp only [show (10:Nat)^2=100 by decide]
    omega
  have hV:VB m k+10^m=T m k+R m (T m k):=Nat.sub_add_cancel h.ugrow
  have hE:EB m k+10^m=VB m k+R m (VB m k):=Nat.sub_add_cancel h.dgrow
  have e1:step (C m 1 k 0)=C m 1 (S m k) 1 := by
    rw [step_C _ _ _ _ (by decide) (by decide) h.klt (by decide)]
    unfold C S
    omega
  have e2:step (C m 1 (S m k) 1)=C m 2 (T m k) 2 := by
    rw [step_C _ _ _ _ (by decide) (by decide) h.slt (by decide)]
    unfold C T
    omega
  have e3:step (C m 2 (T m k) 2)=C m 5 (VB m k) 4 := by
    rw [step_C _ _ _ _ (by decide) (by decide) h.tlt (by decide)]
    unfold C
    omega
  have e4:step (C m 5 (VB m k) 4)=C (m+1) 1 (EB m k) 9 := by
    rw [step_C _ _ _ _ (by decide) (by decide) hv (by decide)]
    unfold C
    rw [Nat.pow_succ]
    omega
  have e5:step (C (m+1) 1 (EB m k) 9)=C (m+2) 1 (nextB m k) 0 := by
    have hr:R (m+1) (EB m k)=10*R m (EB m k):=by simpa using reverse_high_zeros m 1 (EB m k) he
    rw [step_C _ _ _ _ (by decide) (by decide) hwide (by decide),hr]
    unfold C nextB
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega
  refine ⟨hv,he,hn,?_,?_,?_,?_,?_,?_⟩
  · exact e1
  · change step (step (C m 1 k 0))=_
    rw [e1,e2]
  · change step (step (step (C m 1 k 0)))=_
    rw [e1,e2,e3]
  · change step (step (step (step (C m 1 k 0))))=_
    rw [e1,e2,e3,e4]
  · change step (step (step (step (step (C m 1 k 0)))))=_
    rw [e1,e2,e3,e4,e5]; rfl
  · intro j hj
    have hj':j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases hj' with rfl|rfl|rfl|rfl|rfl
    · exact nonpal_C _ _ _ _ (by decide) (by decide) h.klt (by decide) (by decide)
    · change ¬Palindrome (step (C m 1 k 0))
      rw [e1]
      exact nonpal_inner _ _ _ (by decide) (by decide) h.slt h.ssafe
    · change ¬Palindrome (step (step (C m 1 k 0)))
      rw [e1,e2]
      exact nonpal_inner _ _ _ (by decide) (by decide) h.tlt h.tsafe
    · change ¬Palindrome (step (step (step (C m 1 k 0))))
      rw [e1,e2,e3]
      exact nonpal_C _ _ _ _ (by decide) (by decide) hv (by decide) (by decide)
    · change ¬Palindrome (step (step (step (step (C m 1 k 0)))))
      rw [e1,e2,e3,e4]
      exact nonpal_C _ _ _ _ (by decide) (by decide) hwide (by decide) (by decide)

theorem orbit_add_local (n a b : Nat) :
    orbit n (a+b)=orbit (orbit n a) b := by
  induction b with
  | zero => simp [orbit]
  | succ b ih =>
    change step (orbit n (a+b))=step (orbit (orbit n a) b)
    rw [ih]

inductive Macro : Nat → Nat → Nat → Nat → Nat → Prop
  | a (m k : Nat) (h:GuardA m k) : Macro m k (m+1) (nextA m k) 4
  | b (m k : Nat) (h:GuardB m k) : Macro m k (m+2) (nextB m k) 5

theorem macro_sound {m k m' k' d : Nat} (h:Macro m k m' k' d) :
    k<10^m ∧ k'<10^m' ∧ 0<d ∧
    orbit (val m k) d=val m' k' ∧
    (∀j,j<d→¬Palindrome (orbit (val m k) j)) := by
  cases h with
  | a h =>
    obtain ⟨_,hn,_,_,_,he,hs⟩:=branchA _ _ h
    exact ⟨h.klt,hn,by decide,he,hs⟩
  | b h =>
    obtain ⟨_,_,hn,_,_,_,_,he,hs⟩:=branchB _ _ h
    exact ⟨h.klt,hn,by decide,he,hs⟩

def time (d:Nat→Nat) : Nat→Nat
  | 0 => 0
  | t+1 => time d t+d t

/-- A genuine finite K on any infinite sequence of the two exact guarded branches
proves existence. This does not assert such a sequence has been constructed. -/
theorem existence_of_adaptive_path (m k d : Nat→Nat)
    (h:∀t, Macro (m t) (k t) (m (t+1)) (k (t+1)) (d t)) :
    DecimalLychrelExistence := by
  have he:∀t,orbit (val (m 0) (k 0)) (time d t)=val (m t) (k t):=by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change orbit (val (m 0) (k 0)) (time d t+d t)=_
      rw [orbit_add_local,ih]
      exact (macro_sound (h t)).2.2.2.1
  have hd:∀t,0<d t:=fun t=>(macro_sound (h t)).2.2.1
  have cover:∀j,∃t,time d t≤j ∧ j<time d (t+1):=by
    intro j
    induction j with
    | zero =>
      refine ⟨0,by simp [time],?_⟩
      simpa [time] using hd 0
    | succ j ih =>
      obtain ⟨t,ht,hj⟩:=ih
      by_cases hz:j+1<time d (t+1)
      · exact ⟨t,by omega,hz⟩
      · refine ⟨t+1,by omega,?_⟩
        have hEq:j+1=time d (t+1):=by omega
        rw [hEq]
        change time d (t+1)<time d (t+1)+d (t+1)
        have hpos:=hd (t+1)
        omega
  refine ⟨val (m 0) (k 0),?_⟩
  intro j
  obtain ⟨t,ht,hj⟩:=cover j
  have hlt:j-time d t<d t:=by
    change j<time d t+d t at hj
    omega
  have hsplit:j=time d t+(j-time d t):=by omega
  rw [hsplit,orbit_add_local,he]
  exact (macro_sound (h t)).2.2.2.2 _ hlt

#print axioms Fusion196.WholeAdaptiveK.C_bounds
#print axioms Fusion196.WholeAdaptiveK.branchA
#print axioms Fusion196.WholeAdaptiveK.branchB
#print axioms Fusion196.WholeAdaptiveK.macro_sound
#print axioms Fusion196.WholeAdaptiveK.existence_of_adaptive_path

end Fusion196.WholeAdaptiveK
