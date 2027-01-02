
import ElasticCorridorMorphology
namespace Fusion196.CountIncrementGauge
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def X (j:Nat) := 10^(j+1)
def e (j:Nat) := j+2
def Y (j g:Nat) := 10^(e j+g)
def valid (b d:Nat) : Prop := 1≤d ∧ b+d≤8
def core (j:Nat) : List Block := [(j,10^j-1)]
def aw (j b d:Nat) : List Block := shell 1 (9-b) (9-b-d) (core j)
def ew (j b d:Nat) : List Block := shell 1 (b+d) b (core j)
def bw (j d:Nat) : List Block := shell 1 (d-1) (10-d) (core j)
def A (j b d:Nat) := num (aw j b d)
def E (j b d:Nat) := num (ew j b d)
def B (j d:Nat) := num (bw j d)
theorem x_pos (j:Nat) : 0<X j := Nat.pow_pos (by decide)
theorem x_mul (j:Nat) : X j=10*10^j := by simp [X,Nat.pow_succ,Nat.mul_comm]
theorem core_width (j:Nat) : width (core j)=j := by simp [core,width]
theorem core_num (j:Nat) : num (core j)=10^j-1 := by simp [core,num]
theorem core_back (j:Nat) : backwards (core j)=10^j-1 := by
  simp only [core,backwards,scale,Nat.mul_one,Nat.zero_add]
  have h:=reverse_complement j 0 (Nat.pow_pos (by decide))
  change paddedReverse j (10^j-1-0)+paddedReverse j 0+1=10^j at h
  rw [Nat.sub_zero,reverse_zero] at h
  have hp:=Nat.pow_pos (n:=j) (show 0<10 by decide)
  omega
theorem core_bound (j:Nat) : Bounded (core j) := by
  have hp:=Nat.pow_pos (n:=j) (show 0<10 by decide)
  exact ⟨by change 10^j-1<10^j;omega,True.intro⟩
theorem width_aw (j b d:Nat) : width (aw j b d)=e j := by
  simp [aw,shell_width,core_width,e]
  omega
theorem width_ew (j b d:Nat) : width (ew j b d)=e j := by
  simp [ew,shell_width,core_width,e]
  omega
theorem width_bw (j d:Nat) : width (bw j d)=e j := by
  simp [bw,shell_width,core_width,e]
  omega
theorem bound_aw (j b d:Nat) (h:valid b d) : Bounded (aw j b d) :=
  shell_bound _ _ _ _ (by unfold valid at h;omega) (by unfold valid at h;omega) (core_bound j)
theorem bound_ew (j b d:Nat) (h:valid b d) : Bounded (ew j b d) :=
  shell_bound _ _ _ _ (by unfold valid at h;omega) (by unfold valid at h;omega) (core_bound j)
theorem bound_bw (j b d:Nat) (h:valid b d) : Bounded (bw j d) :=
  shell_bound _ _ _ _ (by unfold valid at h;omega) (by unfold valid at h;omega) (core_bound j)

theorem num_cap (j l h:Nat) : num (shell 1 l h (core j))=l+10*(10^j-1)+X j*h := by
  rw [shell_num,core_num,core_width]
  rw [show 1+j=j+1 by omega]
  rfl
theorem reverse_one (n:Nat) (hn:n<10) : paddedReverse 1 n=n := by
  have h:n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6∨n=7∨n=8∨n=9 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h
  all_goals subst n
  all_goals decide +kernel

theorem back_cap (j l h:Nat) (hl:l<10) (hh:h<10) :
    backwards (shell 1 l h (core j))=h+10*(10^j-1)+X j*l := by
  rw [shell_back,core_back,core_width,reverse_one _ hh,reverse_one _ hl,show 1+j=j+1 by omega]
  rfl

theorem a_num (j b d:Nat) : A j b d=(9-b)+10*(10^j-1)+X j*(9-b-d) := num_cap _ _ _
theorem e_num (j b d:Nat) : E j b d=(b+d)+10*(10^j-1)+X j*b := num_cap _ _ _
theorem b_num (j d:Nat) : B j d=(d-1)+10*(10^j-1)+X j*(10-d) := num_cap _ _ _

theorem a_rev (j b d:Nat) (h:valid b d) :
    paddedReverse (e j) (A j b d)=(9-b-d)+10*(10^j-1)+X j*(9-b) := by
  unfold A
  rw [←width_aw j b d,padded_num _ (bound_aw _ _ _ h)]
  exact back_cap _ _ _ (by unfold valid at h;omega) (by unfold valid at h;omega)
theorem e_rev (j b d:Nat) (h:valid b d) :
    paddedReverse (e j) (E j b d)=b+10*(10^j-1)+X j*(b+d) := by
  unfold E
  rw [←width_ew j b d,padded_num _ (bound_ew _ _ _ h)]
  exact back_cap _ _ _ (by unfold valid at h;omega) (by unfold valid at h;omega)
theorem b_rev (j b d:Nat) (h:valid b d) :
    paddedReverse (e j) (B j d)=(10-d)+10*(10^j-1)+X j*(d-1) := by
  unfold B
  rw [←width_bw j d,padded_num _ (bound_bw j b d h)]
  exact back_cap _ _ _ (by unfold valid at h;omega) (by unfold valid at h;omega)

theorem a_bound (j b d:Nat) (h:valid b d) : A j b d<10^(e j) := by
  have h1:=num_lt _ (bound_aw j b d h)
  rw [width_aw] at h1
  exact h1
theorem e_bound (j b d:Nat) (h:valid b d) : E j b d<10^(e j) := by
  have h1:=num_lt _ (bound_ew j b d h)
  rw [width_ew] at h1
  exact h1
theorem b_bound (j b d:Nat) (h:valid b d) : B j d<10^(e j) := by
  have h1:=num_lt _ (bound_bw j b d h)
  rw [width_bw] at h1
  exact h1
theorem a_lead (j b d:Nat) (h:valid b d) : 10^(e j-1)≤A j b d := by
  rw [a_num]
  change X j≤_
  have ha:1≤9-b-d := by unfold valid at h;omega
  have hh:=Nat.mul_le_mul_left (X j) ha
  rw [Nat.mul_one] at hh
  omega
theorem b_lead (j b d:Nat) (h:valid b d) : 10^(e j-1)≤B j d := by
  rw [b_num]
  change X j≤_
  have hb:1≤10-d := by unfold valid at h;omega
  have hh:=Nat.mul_le_mul_left (X j) hb
  rw [Nat.mul_one] at hh
  omega

theorem caps_sum (j b d:Nat) (h:valid b d) : A j b d+E j b d=B j d := by
  rw [a_num,e_num,b_num]
  unfold valid at h
  have hx:=x_mul j
  have hp:=Nat.pow_pos (n:=j) (show 0<10 by decide)
  have he:(9-b-d)+b+1=10-d := by omega
  have hh:=congrArg (fun n:Nat=>X j*n) he
  change X j*((9-b-d)+b+1)=X j*(10-d) at hh
  simp only [Nat.mul_add,Nat.mul_one] at hh
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem caps_low (j b d:Nat) (h:valid b d) :
    E j b d+paddedReverse (e j) (A j b d)=B j d+paddedReverse (e j) (B j d) := by
  rw [e_num,a_rev _ _ _ h,b_rev _ b _ h,b_num]
  unfold valid at h
  have he:b+(9-b)=(10-d)+(d-1) := by omega
  have hh:=congrArg (fun n:Nat=>X j*n) he
  change X j*(b+(9-b))=X j*((10-d)+(d-1)) at hh
  simp only [Nat.mul_add] at hh ⊢
  omega
theorem caps_high (j b d:Nat) (h:valid b d) :
    A j b d+paddedReverse (e j) (E j b d)=B j d+paddedReverse (e j) (B j d) := by
  rw [a_num,e_rev _ _ _ h,b_rev _ b _ h,b_num]
  unfold valid at h
  have he:(9-b-d)+(b+d)=(10-d)+(d-1) := by omega
  have hh:=congrArg (fun n:Nat=>X j*n) he
  change X j*((9-b-d)+(b+d))=X j*((10-d)+(d-1)) at hh
  simp only [Nat.mul_add] at hh ⊢
  omega

def Geo (y:Nat) : Nat→Nat
  | 0=>0
  | n+1=>1+y*Geo y n
theorem geo_right (y n:Nat) : Geo y (n+1)=Geo y n+y^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change 1+y*Geo y (n+1)=(1+y*Geo y n)+y^(n+1)
    rw [ih,Nat.pow_succ,Nat.mul_add]
    ac_rfl

def D (j g b d:Nat) := A j b d*Y j g+E j b d
def chunk (j g d:Nat) : List Block := [(e j,B j d),(g,0)]
def repeatChunk (j g d:Nat) : Nat→List Block
  | 0=>[]
  | n+1=>chunk j g d++repeatChunk j g d n
def inner (j g d n:Nat) := (g,0)::repeatChunk j g d n
def wleft (j g b d n:Nat) := shell (e j) (E j b d) (A j b d) (inner j g d n)
def wright (j g d n:Nat) := shell (e j) (B j d) (B j d) (inner j g d n)

theorem chunk_bound (j g b d:Nat) (h:valid b d) : Bounded (chunk j g d) :=
  ⟨b_bound _ b _ h,Nat.pow_pos (by decide),True.intro⟩
theorem repeat_bound (j g b d n:Nat) (h:valid b d) : Bounded (repeatChunk j g d n) := by
  induction n with
  | zero=>exact True.intro
  | succ n ih=>exact bound_append _ _ (chunk_bound j g b d h) ih
theorem inner_bound (j g b d n:Nat) (h:valid b d) : Bounded (inner j g d n) :=
  ⟨Nat.pow_pos (by decide),repeat_bound j g b d n h⟩
theorem same (j g b d n:Nat) (h:valid b d) : Same (wleft j g b d n) (wright j g d n) :=
  shell_same _ _ _ _ _ _ _ (e_bound _ _ _ h) (a_bound _ _ _ h) (b_bound _ b _ h) (b_bound _ b _ h)
    (caps_low _ _ _ h) (caps_high _ _ _ h) ⟨rfl,inner_bound j g b d n h,inner_bound j g b d n h,rfl⟩
theorem left_full (j g b d n:Nat) (h:valid b d) : Full (wleft j g b d n) := by
  unfold wleft shell
  change Full (((e j,E j b d)::inner j g d n)++[(e j,A j b d)])
  exact full_append _ _ ⟨e_bound _ _ _ h,inner_bound j g b d n h⟩
    (full_single _ _ (by unfold e;omega) (a_lead _ _ _ h) (a_bound _ _ _ h))
theorem right_full (j g b d n:Nat) (h:valid b d) : Full (wright j g d n) := by
  unfold wright shell
  change Full (((e j,B j d)::inner j g d n)++[(e j,B j d)])
  exact full_append _ _ ⟨b_bound _ b _ h,inner_bound j g b d n h⟩
    (full_single _ _ (by unfold e;omega) (b_lead _ b _ h) (b_bound _ b _ h))
theorem common_next (j g b d n:Nat) (h:valid b d) :
    step (num (wleft j g b d n))=step (num (wright j g d n)) := by
  rw [step,step,actual_reverse _ (same j g b d n h).leftBound (left_full j g b d n h),
    actual_reverse _ (same j g b d n h).rightBound (right_full j g b d n h)]
  exact (same j g b d n h).sum_eq

theorem chunk_width (j g d:Nat) : width (chunk j g d)=e j+g := by simp [chunk,width]
theorem chunk_num (j g d:Nat) : num (chunk j g d)=B j d := by simp [chunk,num]
theorem repeat_width (j g d n:Nat) : width (repeatChunk j g d n)=(e j+g)*n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [repeatChunk,width_append,chunk_width,ih,Nat.mul_succ];omega
theorem repeat_num (j g d n:Nat) : num (repeatChunk j g d n)=B j d*Geo (Y j g) n := by
  induction n with
  | zero=>simp [repeatChunk,Geo,num]
  | succ n ih=>
    rw [repeatChunk,num_append,chunk_num,scale_eq,chunk_width,ih,Geo]
    change B j d+Y j g*(B j d*Geo (Y j g) n)=_
    simp only [Nat.mul_add,Nat.mul_one]
    ac_rfl
theorem inner_width (j g d n:Nat) : width (inner j g d n)=g+(e j+g)*n := by
  change g+width (repeatChunk j g d n)=_
  rw [repeat_width]
theorem inner_num (j g d n:Nat) : num (inner j g d n)=10^g*(B j d*Geo (Y j g) n) := by
  change 0+10^g*num (repeatChunk j g d n)=_
  rw [repeat_num,Nat.zero_add]
theorem inner_pow (j g d n:Nat) :
    10^(e j+width (inner j g d n))=(Y j g)^(n+1) := by
  rw [inner_width,Nat.pow_succ,Y,←Nat.pow_mul,←Nat.pow_add]
  congr 1
  omega
theorem left_num (j g b d n:Nat) (h:valid b d) :
    num (wleft j g b d n)=D j g b d*Geo (Y j g) (n+1) := by
  have hh:=caps_sum j b d h
  unfold wleft
  rw [shell_num,inner_num,inner_pow]
  have he:10^(e j)*(10^g*(B j d*Geo (Y j g) n))=Y j g*B j d*Geo (Y j g) n := by
    unfold Y
    rw [Nat.pow_add]
    ac_rfl
  rw [he,←hh,D]
  have hy:Y j g*Geo (Y j g) (n+1)=Y j g*Geo (Y j g) n+(Y j g)^(n+1) := by
    rw [geo_right,Nat.mul_add,Nat.pow_succ,Nat.mul_comm (Y j g) ((Y j g)^n)]
  have hg:Geo (Y j g) (n+1)=1+Y j g*Geo (Y j g) n:=rfl
  symm
  rw [Nat.add_mul,Nat.mul_assoc,hy,hg]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  ac_rfl

theorem right_num (j g d n:Nat) :
    num (wright j g d n)=B j d*Geo (Y j g) (n+2) := by
  unfold wright
  rw [shell_num,inner_num,inner_pow]
  have he:10^(e j)*(10^g*(B j d*Geo (Y j g) n))=Y j g*B j d*Geo (Y j g) n := by
    unfold Y
    rw [Nat.pow_add]
    ac_rfl
  rw [he,show n+2=(n+1)+1 by omega,geo_right (Y j g) (n+1),Geo]
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

#print axioms common_next
#print axioms left_num
#print axioms right_num

theorem repeat_back (j g d n:Nat) :
    backwards (repeatChunk j g d n)=
      10^g*paddedReverse (e j) (B j d)*Geo (Y j g) n := by
  induction n with
  | zero=>simp [repeatChunk,Geo,backwards]
  | succ n ih=>
    rw [repeatChunk,back_append,ih,scale_eq,repeat_width]
    have hc:backwards (chunk j g d)=10^g*paddedReverse (e j) (B j d) := by
      unfold chunk
      simp [backwards,scale,reverse_zero]
    rw [hc]
    have hp:10^((e j+g)*n)=(Y j g)^n := by rw [Y,Nat.pow_mul]
    rw [hp,geo_right]
    simp only [Nat.mul_add]
    ac_rfl
theorem inner_back (j g d n:Nat) :
    backwards (inner j g d n)=10^g*paddedReverse (e j) (B j d)*Geo (Y j g) n := by
  change backwards (repeatChunk j g d n)+scale (repeatChunk j g d n)*paddedReverse g 0=_
  rw [reverse_zero,Nat.mul_zero,Nat.add_zero,repeat_back]
theorem right_back (j g d n:Nat) :
    backwards (wright j g d n)=paddedReverse (e j) (B j d)*Geo (Y j g) (n+2) := by
  unfold wright
  rw [shell_back,inner_back,inner_pow]
  have he:10^(e j)*(10^g*paddedReverse (e j) (B j d)*Geo (Y j g) n)=Y j g*paddedReverse (e j) (B j d)*Geo (Y j g) n := by
    unfold Y
    rw [Nat.pow_add]
    ac_rfl
  rw [he,show n+2=(n+1)+1 by omega,geo_right (Y j g) (n+1),Geo]
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl
theorem cap_f (j b d:Nat) (h:valid b d) :
    B j d+paddedReverse (e j) (B j d)=11*(X j-1) := by
  rw [b_rev _ b _ h,b_num]
  unfold valid at h
  have he:10-d+(d-1)=9 := by omega
  have hh:=congrArg (fun z:Nat=>X j*z) he
  change X j*((10-d)+(d-1))=X j*9 at hh
  simp only [Nat.mul_add] at hh
  have hx:=x_mul j
  have hp:=Nat.pow_pos (n:=j) (show 0<10 by decide)
  rw [Nat.mul_sub,Nat.mul_one]
  omega
theorem exact_shared (j g b d n:Nat) (h:valid b d) :
    step (num (wright j g d n))=11*(X j-1)*Geo (Y j g) (n+2) := by
  rw [step,actual_reverse _ (same j g b d n h).rightBound (right_full j g b d n h),right_num,right_back]
  rw [←Nat.add_mul,cap_f j b d h]

theorem y_pos (j g:Nat):0<Y j g := Nat.pow_pos (by decide)
theorem y_even (j g:Nat):Y j g%2=0 := by
  unfold Y
  have he:e j+g=(j+1+g)+1 := by unfold e;omega
  rw [he,Nat.pow_succ,Nat.mul_mod]
  simp
theorem x_even (j:Nat):X j%2=0 := by rw [x_mul,Nat.mul_mod];simp
theorem geo_odd (j g n:Nat) : Geo (Y j g) (n+1)%2=1 := by
  rw [Geo,Nat.add_mod,Nat.mul_mod,y_even]
  simp
theorem step_odd (j g b d n:Nat) (h:valid b d) :
    step (num (wright j g d n))%2=1 := by
  have hx:=x_pos j
  have he:=x_even j
  have ho:(X j-1)%2=1 := by omega
  have h11:(11*(X j-1))%2=1 := by
    rw [Nat.mul_mod,ho]
  rw [exact_shared j g b d n h,Nat.mul_mod,h11,geo_odd]
theorem nonpal_of_odd_step (n:Nat) (h:step n%2=1) : ¬Palindrome n := by
  intro hp
  unfold Palindrome at hp
  unfold step at h
  rw [hp] at h
  omega
theorem right_safe (j g b d n:Nat) (h:valid b d) : ¬Palindrome (num (wright j g d n)) :=
  nonpal_of_odd_step _ (step_odd _ _ _ _ _ h)
theorem left_safe (j g b d n:Nat) (h:valid b d) : ¬Palindrome (num (wleft j g b d n)) := by
  apply nonpal_of_odd_step
  rw [common_next _ _ _ _ _ h]
  exact step_odd _ _ _ _ _ h

theorem count_edge (j g b d n:Nat) (h:valid b d) :
    SafeComponent.Connected step Palindrome
      (D j g b d*Geo (Y j g) (n+1)) (B j d*Geo (Y j g) (n+2)) := by
  rw [←left_num _ _ _ _ _ h,←right_num]
  have h1:SafeComponent.Connected step Palindrome
     (num (wleft j g b d n)) (num (wleft j g b d n)):=.refl
  have h2:=h1.forward (left_safe j g b d n h)
  rw [common_next _ _ _ _ _ h] at h2
  exact h2.backward (right_safe j g b d n h)

/-- The missing edge is deliberately a hypothesis, not inferred from scaling. -/
theorem component_trans {f:Nat→Nat} {p:Nat→Prop} {root mid n:Nat}
    (h:SafeComponent.Connected f p root mid) (h':SafeComponent.Connected f p mid n) :
    SafeComponent.Connected f p root n := by
  induction h' with
  | refl=>exact h
  | forward _ hp ih=>exact ih.forward hp
  | backward _ hp ih=>exact ih.backward hp

theorem geo_min (y:Nat) (hy:0<y) (n:Nat) : n≤Geo y n := by
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    rw [Geo]
    have hh:=Nat.le_mul_of_pos_left (Geo y n) hy
    omega
theorem b_pos (j b d:Nat) (h:valid b d) : 0<B j d :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (b_lead _ b _ h)

theorem conditional_count_renewal (j g b d:Nat) (h:valid b d)
    (join:∀ n,SafeComponent.Connected step Palindrome
      (B j d*Geo (Y j g) (n+1)) (D j g b d*Geo (Y j g) (n+1))) :
    ∃ n:Nat,0<n∧Lychrel196.IsLychrel n := by
  let Root:=B j d*Geo (Y j g) 1
  have hchain:∀ n,SafeComponent.Connected step Palindrome Root (B j d*Geo (Y j g) (n+1)) := by
    intro n
    induction n with
    | zero=>exact .refl
    | succ n ih=>
      exact component_trans ih (component_trans (join n) (count_edge _ _ _ _ n h))
  apply SafeComponent.original_positive_existence_of_unbounded_component Root
  intro K
  refine ⟨B j d*Geo (Y j g) (K+1),hchain K,?_⟩
  have hp:=b_pos j b d h
  have he:=geo_min (Y j g) (y_pos j g) (K+1)
  have hh:=Nat.le_mul_of_pos_left (Geo (Y j g) (K+1)) hp
  omega

#print axioms count_edge
#print axioms conditional_count_renewal


theorem geo_lower (y n:Nat) : y^n≤Geo y (n+1) := by rw [geo_right];omega
theorem geo_upper (y n:Nat) (hy:3≤y) : 2*Geo y (n+1)+1≤3*y^n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    change 2*(1+y*Geo y (n+1))+1≤3*y^(n+1)
    have hh:=Nat.mul_le_mul_left y ih
    rw [Nat.pow_succ]
    simp only [Nat.mul_add,Nat.mul_one] at hh ⊢
    have he:y*(2*Geo y (n+1))=2*(y*Geo y (n+1)) := by ac_rfl
    have he':y*(3*y^n)=3*(y^n*y) := by ac_rfl
    rw [he,he'] at hh
    omega

theorem leading_one_nonpal (q z:Nat) (hlo:10^q≤z) (hhi:z<2*10^q) (hu:z%10=9) :
    ¬Palindrome z := by
  let l:=z-10^q
  have hl:l<10^q := by unfold l;omega
  have hz:z=l+10^q*1 := by unfold l;omega
  have hwlo:10^((q+1)-1)≤z := by simpa using hlo
  have hwhi:z<10^(q+1) := by rw [Nat.pow_succ];omega
  have hr:reverse10 z=paddedReverse (q+1) z := reverse_canonical _ _ (by omega) hwlo hwhi
  rw [hz,reverse_blocks q 1 l 1 hl (by decide),show paddedReverse 1 1=1 by decide +kernel] at hr
  rw [←hz] at hr
  intro hp
  unfold Palindrome at hp
  rw [hr] at hp
  have hh:=congrArg (fun n:Nat=>n%10) hp
  change (1+10^1*paddedReverse q l)%10=z%10 at hh
  rw [hu,Nat.add_mod,Nat.mul_mod] at hh
  simp at hh

theorem shared_safe (j g b d n:Nat) (h:valid b d) (hj:1≤j) :
    ¬Palindrome (step (num (wright j g d n))) := by
  rw [exact_shared j g b d n h]
  let y:=Y j g
  let x:=X j
  let F:=11*(x-1)*Geo y (n+2)
  let q:=j+2+(e j+g)*(n+1)
  have hx:100≤x := by
    change 10^2≤10^(j+1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hy:3≤y := by
    change 3≤10^(e j+g)
    have hp:10≤10^(e j+g) := Nat.le_pow (by unfold e;omega)
    omega
  have hT:10^q=10*x*y^(n+1) := by
    change 10^(j+2+(e j+g)*(n+1))=10*10^(j+1)*(10^(e j+g))^(n+1)
    rw [Nat.pow_add,Nat.pow_mul,show j+2=j+1+1 by omega,Nat.pow_succ]
    ac_rfl
  have hH1:10*x≤11*(x-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hH2:11*(x-1)≤11*x := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hlo:10^q≤F := by
    rw [hT]
    exact Nat.mul_le_mul hH1 (geo_lower y (n+1))
  have hhi:F<2*10^q := by
    rw [hT]
    have hg:=geo_upper y (n+1) hy
    change 2*Geo y (n+2)+1≤3*y^(n+1) at hg
    have hh:=Nat.mul_le_mul hH2 (show 2*Geo y (n+2)≤3*y^(n+1) by omega)
    have hleft:11*(x-1)*(2*Geo y (n+2))=2*F := by unfold F;ac_rfl
    have hright:11*x*(3*y^(n+1))=33*(x*y^(n+1)) := by
      calc
        _=(11*3)*(x*y^(n+1)) := by ac_rfl
        _=_ := rfl
    rw [hleft,hright] at hh
    have ht:0<x*y^(n+1) := Nat.mul_pos (x_pos j) (Nat.pow_pos (y_pos j g))
    have he:2*(10*x*y^(n+1))=20*(x*y^(n+1)) := by
      calc
        _=(2*10)*(x*y^(n+1)) := by ac_rfl
        _=_ := rfl
    rw [he]
    omega
  have hx0:x%10=0 := by change X j%10=0;rw [x_mul,Nat.mul_mod];simp
  have hy0:y%10=0 := by
    change Y j g%10=0
    unfold Y
    rw [show e j+g=(j+1+g)+1 by unfold e;omega,Nat.pow_succ,Nat.mul_mod]
    simp
  have hG:Geo y (n+2)%10=1 := by rw [Geo,Nat.add_mod,Nat.mul_mod,hy0];simp
  have hM:(x-1)%10=9 := by omega
  have hH:(11*(x-1))%10=9 := by rw [Nat.mul_mod,hM]
  have hu:F%10=9 := by unfold F;rw [Nat.mul_mod,hH,hG]
  exact leading_one_nonpal q F hlo hhi hu

#print axioms shared_safe

end Fusion196.CountIncrementGauge
