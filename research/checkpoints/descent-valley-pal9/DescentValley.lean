
import CyclotomicPalFiber
import ReverseMaskPalRelay
namespace Fusion196.CorridorRankRepick.DescentValley
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset Fusion196.CorridorRankRepick
open Fusion196.CorridorRankRepick.Elastic
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def bx (lo mid d a:Nat):Spec:=⟨[lo],[mid],[],d,a⟩
def bx2 (lo mid d a:Nat):Spec:=⟨[lo],[mid],[mid],d,a⟩
def N:Spec:=bx 911816 911817 4 3817
def F:Spec:=bx 108999 108999 4 9999
def Y:Spec:=bx 128998 128997 5 19997
def P10:Spec:=bx 189990 189981 5 99981
def V:Spec:=bx 308989 308979 6 109979
def Q:Spec:=bx 118999 118998 4 9998
theorem x6 : X 3=1000000 := by decide +kernel
theorem sz6 : sz 3=6 := rfl
theorem bx_cells (l m d a:Nat) (hl:l<X 3) (hm:m<X 3) :
  ∀ b∈(bx l m d a).lo++((bx l m d a).mid++(bx l m d a).hi),b<X 3 := by
  intro b hb
  simp [bx] at hb
  rcases hb with h|h <;> subst b <;> assumption
theorem bx2_cells (l m d a:Nat) (hl:l<X 3) (hm:m<X 3) :
  ∀ b∈(bx2 l m d a).lo++((bx2 l m d a).mid++(bx2 l m d a).hi),b<X 3 := by
  intro b hb
  simp [bx2] at hb
  rcases hb with h|h <;> subst b <;> assumption
theorem bx_word_succ (l m d a n:Nat):word 3 (bx l m d a) (n+1)=word 3 (bx2 l m d a) n := by
  unfold word
  have h:vals (bx l m d a) (n+1)=vals (bx2 l m d a) n := by
    change [l]++(reps [m] (n+1)++[])=_
    rw [reps_add]
    simp [vals,bx,bx2,reps,List.append_assoc]
  rw [h]
  rfl

theorem step_bx (l m d a l' m' d' a' ci cm co:Nat)
    (hl:l<X 3) (hm:m<X 3) (hd:0<d) (ha1:10^(d-1)≤a) (ha:a<10^d)
    (ha':a'<10^d') (hci:ci=paddedReverse d a) (ht:a+co=a')
    (h0:Trace (X 3) (10^d) ci [l] (revs 3 [l]) [l'] co)
    (hp:Trace (X 3) (10^d) ci [l] (revs 3 [m]) [l'] cm)
    (hloop:Trace (X 3) (10^d) cm [m] (revs 3 [m]) [m'] cm)
    (hh:Trace (X 3) (10^d) cm [m] (revs 3 [l]) [m'] co)
    (n:Nat) :
    step (num (word 3 (bx l m d a) n))=num (word 3 (bx l' m' d' a') n) := by
  cases n with
  | zero=>
    apply row_step 3 0 (bx l m d a) (bx l' m' d' a') co ha ha'
    · exact word_bound _ _ _ ha (bx_cells _ _ _ _ hl hm)
    · exact word_full_cap _ _ _ hd ha1 ha (bx_cells _ _ _ _ hl hm)
    · simpa [bx,vals,reps,hci] using h0
    · exact ht
  | succ n=>
    rw [bx_word_succ,bx_word_succ]
    apply row_step 3 n (bx2 l m d a) (bx2 l' m' d' a') co ha ha'
    · exact word_bound _ _ _ ha (bx2_cells _ _ _ _ hl hm)
    · exact word_full_cap _ _ _ hd ha1 ha (bx2_cells _ _ _ _ hl hm)
    · change Trace (X 3) (10^d) (paddedReverse d a) (vals (bx2 l m d a) n) (revs 3 (vals (bx2 l m d a) n)) (vals (bx2 l' m' d' a') n) co
      rw [←hci]
      exact row_trace 3 n (bx2 l m d a) (bx2 l' m' d' a') ci cm co hp hloop hh
    · exact ht

theorem step_N (n:Nat):step (num (word 3 N n))=num (word 3 F n) := by
  apply step_bx 911816 911817 4 3817 108999 108999 4 9999 7183 7182 6182
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)

theorem step_F (n:Nat):step (num (word 3 F n))=num (word 3 Y n) := by
  apply step_bx 108999 108999 4 9999 128998 128997 5 19997 9999 9998 9998
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)

theorem step_Y (n:Nat):step (num (word 3 Y n))=num (word 3 V n) := by
  apply step_bx 128998 128997 5 19997 308989 308979 6 109979 79991 79982 89982
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)

theorem step_P10 (n:Nat):step (num (word 3 P10 n))=num (word 3 V n) := by
  apply step_bx 189990 189981 5 99981 308989 308979 6 109979 18999 18998 9998
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)

def U:Spec:=bx 212424 212424 3 424
def E:Spec:=bx 1101 1101 3 101
theorem scale_bx (l m d a l' m' d' a' k co:Nat)
    (ha:a<10^d) (ha':a'<10^d')
    (hcap:(k+1)*a+co=a')
    (hp:Trace (X 3) k 0 [l] [l] [l'] co)
    (hm:Trace (X 3) k co [m] [m] [m'] co)
    (n:Nat) :
    num (word 3 (bx l' m' d' a') n)=(k+1)*num (word 3 (bx l m d a) n) := by
  have tr:Trace (X 3) k 0 (vals (bx l m d a) n) (vals (bx l m d a) n) (vals (bx l' m' d' a') n) co := by
    simpa [vals,bx] using trace_append hp (trace_reps hm n)
  have he:=trace_ev tr
  have hl:=trace_len tr
  simp only [Nat.add_zero] at he
  have ha0:(bx l m d a).a<10^(bx l m d a).d:=ha
  have ha0':(bx l' m' d' a').a<10^(bx l' m' d' a').d:=ha'
  rw [word_num _ _ _ ha0',word_num _ _ _ ha0,←hl]
  let A:=ev (X 3) (vals (bx l m d a) n)
  let B:=ev (X 3) (vals (bx l' m' d' a') n)
  let H:=(X 3)^(vals (bx l m d a) n).length
  change B+H*a'=(k+1)*(A+H*a)
  have h0:B+H*co=(k+1)*A := by
    rw [Nat.add_mul,Nat.one_mul]
    change B+H*co=k*A+A
    change A+k*A=B+H*co at he
    omega
  rw [←hcap,Nat.mul_add,Nat.mul_add,←h0]
  ac_rfl

theorem literal_N (n:Nat):num (word 3 N n)=9*num (word 3 U n) := by
  apply scale_bx 212424 212424 3 424 911816 911817 4 3817 8 1
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)
theorem literal_F (n:Nat):num (word 3 F n)=99*num (word 3 E n) := by
  apply scale_bx 1101 1101 3 101 108999 108999 4 9999 98 0
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)
theorem literal_P10 (n:Nat):num (word 3 P10 n)=10*num (word 3 Q n) := by
  apply scale_bx 118999 118998 4 9998 189990 189981 5 99981 9 1
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)
theorem literal_V (n:Nat):num (word 3 V n)=11*num (word 3 Q n) := by
  apply scale_bx 118999 118998 4 9998 308989 308979 6 109979 10 1
  all_goals first | decide +kernel | exact Trace.cons (by decide +kernel) (Trace.nil _)
theorem bx_width (l m d a n:Nat):width (word 3 (bx l m d a) n)=6*(n+1)+d := by
  rw [word_width]
  simp [bx,vals,reps_len,sz]
theorem widths (n:Nat):
    width (word 3 N n)=6*(n+1)+4 ∧
    width (word 3 F n)=6*(n+1)+4 ∧
    width (word 3 Y n)=6*(n+1)+5 ∧
    width (word 3 P10 n)=6*(n+1)+5 ∧
    width (word 3 V n)=6*(n+1)+6 :=
  ⟨bx_width _ _ _ _ _,bx_width _ _ _ _ _,bx_width _ _ _ _ _,bx_width _ _ _ _ _,bx_width _ _ _ _ _⟩
theorem full_bx (l m d a n:Nat) (hl:l<X 3) (hm:m<X 3) (hd:0<d)
    (ha:10^(d-1)≤a) (ha':a<10^d) : Full (word 3 (bx l m d a) n) :=
  word_full_cap _ _ _ hd ha ha' (bx_cells _ _ _ _ hl hm)
theorem bound_bx (l m d a n:Nat) (hl:l<X 3) (hm:m<X 3) (ha:a<10^d) : Bounded (word 3 (bx l m d a) n) :=
  word_bound _ _ _ ha (bx_cells _ _ _ _ hl hm)
theorem Q_pal (n:Nat):Palindrome (num (word 3 Q n)) := by
  have hq:Full (word 3 Q n) := full_bx _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have h:=step_P10 n
  rw [literal_P10,literal_V] at h
  unfold step at h
  rw [Fusion196.ReverseMaskPalRelay.reverse_actual_mul10 _ _ hq.1 hq.2.1 hq.2.2] at h
  unfold Palindrome
  omega
theorem mod_bx (l m d a n:Nat) (hl:l<X 3) (ha:a<10^d):
    num (word 3 (bx l m d a) n)%(X 3)=l := by
  have hap:(bx l m d a).a<10^(bx l m d a).d:=ha
  rw [word_num _ _ _ hap]
  change (l+X 3*ev (X 3) (reps [m] n++[])+X 3^((vals (bx l m d a) n).length)*a)%(X 3)=l
  have hlen:(vals (bx l m d a) n).length=n+1 := by simp [vals,bx,reps_len]
  rw [hlen,Nat.pow_succ]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hl]
theorem nonpal_by_next (l m d a l' m' d' a' n:Nat)
    (hl:l<X 3) (hl':l'<X 3) (ha:a<10^d) (ha':a'<10^d')
    (h:step (num (word 3 (bx l m d a) n))=num (word 3 (bx l' m' d' a') n))
    (hne:(l+l)%(X 3)≠l') : ¬Palindrome (num (word 3 (bx l m d a) n)) := by
  intro hp
  unfold Palindrome at hp
  unfold step at h
  rw [hp] at h
  have he:=congrArg (fun z:Nat=>z%(X 3)) h
  change (num (word 3 (bx l m d a) n)+num (word 3 (bx l m d a) n))%(X 3)=num (word 3 (bx l' m' d' a') n)%(X 3) at he
  rw [Nat.add_mod,mod_bx _ _ _ _ _ hl ha,mod_bx _ _ _ _ _ hl' ha'] at he
  exact hne he

theorem safe_N (n:Nat):¬Palindrome (num (word 3 N n)) := by
  exact nonpal_by_next _ _ _ _ _ _ _ _ n (by decide +kernel) (by decide +kernel) (by decide) (by decide) (step_N n) (by decide +kernel)

theorem safe_F (n:Nat):¬Palindrome (num (word 3 F n)) := by
  exact nonpal_by_next _ _ _ _ _ _ _ _ n (by decide +kernel) (by decide +kernel) (by decide) (by decide) (step_F n) (by decide +kernel)

theorem safe_Y (n:Nat):¬Palindrome (num (word 3 Y n)) := by
  exact nonpal_by_next _ _ _ _ _ _ _ _ n (by decide +kernel) (by decide +kernel) (by decide) (by decide) (step_Y n) (by decide +kernel)

theorem safe_P10 (n:Nat):¬Palindrome (num (word 3 P10 n)) := by
  exact nonpal_by_next _ _ _ _ _ _ _ _ n (by decide +kernel) (by decide +kernel) (by decide) (by decide) (step_P10 n) (by decide +kernel)

theorem safe_V (n:Nat):¬Palindrome (num (word 3 V n)) := by
  intro hp
  unfold Palindrome at hp
  have hb:Bounded (word 3 V n):=bound_bx _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide)
  have hf:Full (word 3 V n):=full_bx _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  rw [actual_reverse _ hb hf] at hp
  have h:=congrArg (fun z:Nat=>z%(X 3)) hp
  change backwards (word 3 V n)%(X 3)=num (word 3 V n)%(X 3) at h
  rw [show V=bx 308989 308979 6 109979 by rfl,mod_bx _ _ _ _ _ (by decide +kernel) (by decide),word_back _ _ _ (by decide)] at h
  change (paddedReverse 6 109979+1000000*ev (X 3) (revs 3 (vals V n)))%(X 3)=308989 at h
  rw [show paddedReverse 6 109979=979901 by decide +kernel,x6,Nat.add_mod,Nat.mul_mod] at h
  simp at h
theorem connected (n:Nat):SafeComponent.Connected step Palindrome (num (word 3 N n)) (num (word 3 P10 n)) := by
  have h:SafeComponent.Connected step Palindrome (num (word 3 N n)) (num (word 3 N n)):=.refl
  have h1:=h.forward (safe_N n)
  rw [step_N] at h1
  have h2:=h1.forward (safe_F n)
  rw [step_F] at h2
  have h3:=h2.forward (safe_Y n)
  rw [step_Y,←step_P10] at h3
  exact h3.backward (safe_P10 n)
#print axioms connected
#print axioms step_N
#print axioms step_F
#print axioms step_Y
#print axioms step_P10
#print axioms Q_pal
#print axioms safe_V
#print axioms widths
#print axioms literal_N
#print axioms literal_F
#print axioms literal_P10
#print axioms literal_V

end Fusion196.CorridorRankRepick.DescentValley
