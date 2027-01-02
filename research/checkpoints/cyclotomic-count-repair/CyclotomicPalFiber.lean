
import CyclotomicCountRepair
namespace Fusion196.CorridorRankRepick.CyclotomicCountRepair.Fiber
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset Fusion196.CorridorRankRepick
open Fusion196.CorridorRankRepick.Elastic
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def AS (r c s:Nat):Spec:=⟨[X r-c,s-1,X r-s,X r-(s+1),s-1,X r-s],[X r-1,s-1,X r-s],[s-1,s,X r-s],1,c-1⟩
def A2 (r c s:Nat):Spec:=⟨[X r-c,s-1,X r-s,X r-(s+1)],[s-1],[X r-s,s-1,s,X r-s],1,c-1⟩
def A4 (r c s:Nat):Spec:=⟨[X r-c,s-1,X r-s,X r-(s+1),s-1,X r-s],[X r-1,s-1,X r-s],[X r-1,s-1,X r-s,s-1,s,X r-s],1,c-1⟩

theorem ten_rev_small (r a:Nat) (ha:a<10): 10*paddedReverse (sz r) a=X r*a := by
  rw [rev_small _ _ (by omega)]
  have h:paddedReverse 3 a=100*a := by
    have h0:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9 := by omega
    rcases h0 with h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide +kernel
  rw [h,x_eq]
  ac_rfl
theorem ten_rev_sub (r a:Nat) (ha:1≤a) (hb:a≤9): 10*paddedReverse (sz r) (X r-a)=(11-a)*X r-10 := by
  rw [rev_neg _ _ (by omega) (by omega)]
  have h:paddedReverse 3 (a-1)=100*(a-1) := by
    have h0:a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9 := by omega
    rcases h0 with h|h|h|h|h|h|h|h|h <;> subst a <;> decide +kernel
  rw [h, Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
  have hh:10*(V r*(100*(a-1)))=X r*(a-1) := by
    calc
      _=(10*100)*(V r*(a-1)) := by ac_rfl
      _=_ := by rw [show 10*100=1000 by decide,x_eq];ac_rfl
  rw [hh,Nat.mul_sub (X r) a 1,Nat.mul_one,Nat.sub_mul,Nat.mul_comm (X r) a]
  have hc: a*X r≤9*X r := Nat.mul_le_mul_right _ hb
  have hl:=Nat.mul_le_mul_right (X r) ha
  rw [Nat.one_mul] at hl
  have hx:=x_large r
  omega
theorem rev_cap (a:Nat) (ha:a<10):paddedReverse 1 a=a := by
  have h0:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9 := by omega
  rcases h0 with h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide +kernel

theorem trace_A2_lo (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
  Trace (X r) 10 (c-1) (A2 r c s).lo (revs r (A2 r c s).hi) (F2 r).lo (11-s) := by
  change Trace (X r) 10 (c-1) [X r-c,s-1,X r-s,X r-(s+1)] [paddedReverse (sz r) (X r-s),paddedReverse (sz r) (s),paddedReverse (sz r) (s-1),paddedReverse (sz r) (X r-s)] [X r-11,10,0,X r-11] (11-s)
  refine Trace.cons (cnext:=(11-s)) ?_ (Trace.cons (cnext:=(s)) ?_ (Trace.cons (cnext:=(s)) ?_ (Trace.cons (cnext:=(11-s)) ?_ (Trace.nil (11-s)))))
  all_goals first | rw [ten_rev_sub _ _ (by omega) (by omega)] | rw [ten_rev_small _ _ (by omega)]
  all_goals try simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm s (X r),Nat.mul_comm c (X r)]
  all_goals have hxs:=Nat.mul_le_mul_left (X r) (show s≤8 by omega)
  all_goals have hxc:=Nat.mul_le_mul_left (X r) hC
  all_goals have hls:=Nat.mul_le_mul_left (X r) hs
  all_goals have hlc:=Nat.mul_le_mul_left (X r) (show 1≤c by omega)
  all_goals rw [Nat.mul_comm (X r) 8] at hxs hxc
  all_goals simp only [Nat.mul_one] at hls hlc
  all_goals have hx:=x_large r
  all_goals omega

theorem trace_A2_mid (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
  Trace (X r) 10 (11-s) (A2 r c s).mid (revs r (A2 r c s).mid) (F2 r).mid (s-1) := by
  change Trace (X r) 10 (11-s) [s-1] [paddedReverse (sz r) (s-1)] [10] (s-1)
  refine Trace.cons (cnext:=(s-1)) ?_ (Trace.nil (s-1))
  all_goals first | rw [ten_rev_sub _ _ (by omega) (by omega)] | rw [ten_rev_small _ _ (by omega)]
  all_goals try simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm s (X r),Nat.mul_comm c (X r)]
  all_goals have hxs:=Nat.mul_le_mul_left (X r) (show s≤8 by omega)
  all_goals have hxc:=Nat.mul_le_mul_left (X r) hC
  all_goals have hls:=Nat.mul_le_mul_left (X r) hs
  all_goals have hlc:=Nat.mul_le_mul_left (X r) (show 1≤c by omega)
  all_goals rw [Nat.mul_comm (X r) 8] at hxs hxc
  all_goals simp only [Nat.mul_one] at hls hlc
  all_goals have hx:=x_large r
  all_goals omega

theorem trace_A2_hi (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
  Trace (X r) 10 (s-1) (A2 r c s).hi (revs r (A2 r c s).lo) (F2 r).hi (11-c) := by
  change Trace (X r) 10 (s-1) [X r-s,s-1,s,X r-s] [paddedReverse (sz r) (X r-(s+1)),paddedReverse (sz r) (X r-s),paddedReverse (sz r) (s-1),paddedReverse (sz r) (X r-c)] [X r-11,X r-1,10,X r-11] (11-c)
  refine Trace.cons (cnext:=(10-s)) ?_ (Trace.cons (cnext:=(10-s)) ?_ (Trace.cons (cnext:=(s-1)) ?_ (Trace.cons (cnext:=(11-c)) ?_ (Trace.nil (11-c)))))
  all_goals first | rw [ten_rev_sub _ _ (by omega) (by omega)] | rw [ten_rev_small _ _ (by omega)]
  all_goals try simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm s (X r),Nat.mul_comm c (X r)]
  all_goals have hxs:=Nat.mul_le_mul_left (X r) (show s≤8 by omega)
  all_goals have hxc:=Nat.mul_le_mul_left (X r) hC
  all_goals have hls:=Nat.mul_le_mul_left (X r) hs
  all_goals have hlc:=Nat.mul_le_mul_left (X r) (show 1≤c by omega)
  all_goals rw [Nat.mul_comm (X r) 8] at hxs hxc
  all_goals simp only [Nat.mul_one] at hls hlc
  all_goals have hx:=x_large r
  all_goals omega

theorem trace_A4_lo (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
  Trace (X r) 10 (c-1) (A4 r c s).lo (revs r (A4 r c s).hi) (F4 r).lo (10) := by
  change Trace (X r) 10 (c-1) [X r-c,s-1,X r-s,X r-(s+1),s-1,X r-s] [paddedReverse (sz r) (X r-s),paddedReverse (sz r) (s),paddedReverse (sz r) (s-1),paddedReverse (sz r) (X r-s),paddedReverse (sz r) (s-1),paddedReverse (sz r) (X r-1)] [X r-11,10,0,X r-11,10,X r-11] (10)
  refine Trace.cons (cnext:=(11-s)) ?_ (Trace.cons (cnext:=(s)) ?_ (Trace.cons (cnext:=(s)) ?_ (Trace.cons (cnext:=(11-s)) ?_ (Trace.cons (cnext:=(s-1)) ?_ (Trace.cons (cnext:=(10)) ?_ (Trace.nil (10)))))))
  all_goals first | rw [ten_rev_sub _ _ (by omega) (by omega)] | rw [ten_rev_small _ _ (by omega)]
  all_goals try simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm s (X r),Nat.mul_comm c (X r)]
  all_goals have hxs:=Nat.mul_le_mul_left (X r) (show s≤8 by omega)
  all_goals have hxc:=Nat.mul_le_mul_left (X r) hC
  all_goals have hls:=Nat.mul_le_mul_left (X r) hs
  all_goals have hlc:=Nat.mul_le_mul_left (X r) (show 1≤c by omega)
  all_goals rw [Nat.mul_comm (X r) 8] at hxs hxc
  all_goals simp only [Nat.mul_one] at hls hlc
  all_goals have hx:=x_large r
  all_goals omega

theorem trace_A4_mid (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
  Trace (X r) 10 (10) (A4 r c s).mid (revs r (A4 r c s).mid) (F4 r).mid (10) := by
  change Trace (X r) 10 (10) [X r-1,s-1,X r-s] [paddedReverse (sz r) (X r-s),paddedReverse (sz r) (s-1),paddedReverse (sz r) (X r-1)] [X r-1,10,X r-11] (10)
  refine Trace.cons (cnext:=(11-s)) ?_ (Trace.cons (cnext:=(s-1)) ?_ (Trace.cons (cnext:=(10)) ?_ (Trace.nil (10))))
  all_goals first | rw [ten_rev_sub _ _ (by omega) (by omega)] | rw [ten_rev_small _ _ (by omega)]
  all_goals try simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm s (X r),Nat.mul_comm c (X r)]
  all_goals have hxs:=Nat.mul_le_mul_left (X r) (show s≤8 by omega)
  all_goals have hxc:=Nat.mul_le_mul_left (X r) hC
  all_goals have hls:=Nat.mul_le_mul_left (X r) hs
  all_goals have hlc:=Nat.mul_le_mul_left (X r) (show 1≤c by omega)
  all_goals rw [Nat.mul_comm (X r) 8] at hxs hxc
  all_goals simp only [Nat.mul_one] at hls hlc
  all_goals have hx:=x_large r
  all_goals omega

theorem trace_A4_hi (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
  Trace (X r) 10 (10) (A4 r c s).hi (revs r (A4 r c s).lo) (F4 r).hi (11-c) := by
  change Trace (X r) 10 (10) [X r-1,s-1,X r-s,s-1,s,X r-s] [paddedReverse (sz r) (X r-s),paddedReverse (sz r) (s-1),paddedReverse (sz r) (X r-(s+1)),paddedReverse (sz r) (X r-s),paddedReverse (sz r) (s-1),paddedReverse (sz r) (X r-c)] [X r-1,10,X r-11,X r-1,10,X r-11] (11-c)
  refine Trace.cons (cnext:=(11-s)) ?_ (Trace.cons (cnext:=(s-1)) ?_ (Trace.cons (cnext:=(10-s)) ?_ (Trace.cons (cnext:=(10-s)) ?_ (Trace.cons (cnext:=(s-1)) ?_ (Trace.cons (cnext:=(11-c)) ?_ (Trace.nil (11-c)))))))
  all_goals first | rw [ten_rev_sub _ _ (by omega) (by omega)] | rw [ten_rev_small _ _ (by omega)]
  all_goals try simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm s (X r),Nat.mul_comm c (X r)]
  all_goals have hxs:=Nat.mul_le_mul_left (X r) (show s≤8 by omega)
  all_goals have hxc:=Nat.mul_le_mul_left (X r) hC
  all_goals have hls:=Nat.mul_le_mul_left (X r) hs
  all_goals have hlc:=Nat.mul_le_mul_left (X r) (show 1≤c by omega)
  all_goals rw [Nat.mul_comm (X r) 8] at hxs hxc
  all_goals simp only [Nat.mul_one] at hls hlc
  all_goals have hx:=x_large r
  all_goals omega

theorem cells_A2 (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    ∀ a∈(A2 r c s).lo++((A2 r c s).mid++(A2 r c s).hi),a<X r := by
  intro a ha
  simp [A2] at ha
  have hx:=x_large r
  omega
theorem bound_A2 (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    Bounded (word r (A2 r c s) n) :=
  word_bound _ _ _ (by change c-1<10^1;omega) (cells_A2 r c s hc hC hs hS hcs)
theorem full_A2 (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    Full (word r (A2 r c s) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤c-1;omega) (by change c-1<10^1;omega) (cells_A2 r c s hc hC hs hS hcs)

theorem cells_A4 (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    ∀ a∈(A4 r c s).lo++((A4 r c s).mid++(A4 r c s).hi),a<X r := by
  intro a ha
  simp [A4] at ha
  have hx:=x_large r
  omega
theorem bound_A4 (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    Bounded (word r (A4 r c s) n) :=
  word_bound _ _ _ (by change c-1<10^1;omega) (cells_A4 r c s hc hC hs hS hcs)
theorem full_A4 (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    Full (word r (A4 r c s) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤c-1;omega) (by change c-1<10^1;omega) (cells_A4 r c s hc hC hs hS hcs)

theorem cells_AS (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    ∀ a∈(AS r c s).lo++((AS r c s).mid++(AS r c s).hi),a<X r := by
  intro a ha
  simp [AS] at ha
  have hx:=x_large r
  omega
theorem bound_AS (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    Bounded (word r (AS r c s) n) :=
  word_bound _ _ _ (by change c-1<10^1;omega) (cells_AS r c s hc hC hs hS hcs)
theorem full_AS (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    Full (word r (AS r c s) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤c-1;omega) (by change c-1<10^1;omega) (cells_AS r c s hc hC hs hS hcs)

theorem step_A2 (r c s:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    step (num (word r (A2 r c s) 1))=num (word r (F2 r) 1) := by
  apply row_step r 1 (A2 r c s) (F2 r) (11-c) (by change c-1<10^1;omega) (by change 10<10^2;decide)
    (bound_A2 _ _ _ _ hc hC hs hS hcs) (full_A2 _ _ _ _ hc hC hs hS hcs)
  · change Trace (X r) 10 (paddedReverse 1 (c-1)) (vals (A2 r c s) 1) (revs r (vals (A2 r c s) 1)) (vals (F2 r) 1) (11-c)
    rw [rev_cap _ (by omega),vals_revs]
    simpa only [vals,reps,List.append_nil] using trace_append (trace_A2_lo r c s hc hC hs hS hcs)
      (trace_append (trace_A2_mid r c s hc hC hs hS hcs) (trace_A2_hi r c s hc hC hs hS hcs))
  · change c-1+(11-c)=10
    omega
theorem step_A4 (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    step (num (word r (A4 r c s) n))=num (word r (F4 r) n) := by
  apply row_step r n (A4 r c s) (F4 r) (11-c) (by change c-1<10^1;omega) (by change 10<10^2;decide)
    (bound_A4 _ _ _ _ hc hC hs hS hcs) (full_A4 _ _ _ _ hc hC hs hS hcs)
  · change Trace (X r) 10 (paddedReverse 1 (c-1)) (vals (A4 r c s) n) (revs r (vals (A4 r c s) n)) (vals (F4 r) n) (11-c)
    rw [rev_cap _ (by omega)]
    exact row_trace r n (A4 r c s) (F4 r) (c-1) 10 (11-c) (trace_A4_lo r c s hc hC hs hS hcs) (trace_A4_mid r c s hc hC hs hS hcs) (trace_A4_hi r c s hc hC hs hS hcs)
  · change c-1+(11-c)=10
    omega
theorem small_eq_A (r c s:Nat):word r (AS r c s) 0=word r (A2 r c s) 1 := rfl
theorem big_eq_A (r c s n:Nat):word r (AS r c s) (n+1)=word r (A4 r c s) n := by
  unfold word
  have h:vals (AS r c s) (n+1)=vals (A4 r c s) n := by
    change (AS r c s).lo++(reps (AS r c s).mid (n+1)++(AS r c s).hi)=_
    rw [reps_add]
    simp only [vals,AS,A4,reps,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  rw [h]
  rfl
theorem step_AS (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    step (num (word r (AS r c s) n))=num (word r (Fspec r) n) := by
  cases n with
  | zero=>rw [small_eq_A,small_eq_F,step_A2 _ _ _ hc hC hs hS hcs]
  | succ n=>rw [big_eq_A,big_eq_F,step_A4 _ _ _ _ hc hC hs hS hcs]
theorem widths_AS (r c s n:Nat) : width (word r (AS r c s) n)=sz r*(9+3*n)+1 := by
  rw [word_width]
  simp only [vals,List.length_append,reps_len]
  change sz r*(6+(3*n+3))+1=_
  rw [show 6+(3*n+3)=9+3*n by omega]
theorem mod_AS (r c s n:Nat) (hC:c≤8):num (word r (AS r c s) n)%100=(100-c)%100 := by
  rw [word_mod100 _ _ _ (X r-c) _ (by rfl),neg_mod100 _ _ (by omega)]
theorem safe_AS (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    ¬Palindrome (num (word r (AS r c s) n)) := by
  intro hp
  have he:step (num (word r (AS r c s) n))=num (word r (AS r c s) n)+num (word r (AS r c s) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_AS _ _ _ _ hc hC hs hS hcs] at he
  have hh:=congrArg (fun z:Nat=>z%100) he
  change num (word r (Fspec r) n)%100=(num (word r (AS r c s) n)+num (word r (AS r c s) n))%100 at hh
  rw [Nat.add_mod,mod_F,mod_AS _ _ _ _ hC] at hh
  omega
theorem connected_fiber (r c s n:Nat) (hc:2≤c) (hC:c≤8) (hs:1≤s) (hS:s<c) (hcs:c+s≤9) :
    SafeComponent.Connected step Palindrome (num (word r (Nspec r) n)) (num (word r (AS r c s) n)) := by
  have h:SafeComponent.Connected step Palindrome (num (word r (Nspec r) n)) (num (word r (Nspec r) n)):=.refl
  have h1:=h.forward (safe_N r n)
  rw [step_Nspec,←step_AS _ _ _ _ hc hC hs hS hcs] at h1
  exact h1.backward (safe_AS _ _ _ _ hc hC hs hS hcs)

theorem double_lo (r:Nat) : Trace (X r) 1 0 (AS r 2 1).lo (AS r 2 1).lo (AS r 4 2).lo 1 := by
  change Trace (X r) 1 0 [X r-2,0,X r-1,X r-2,0,X r-1] [X r-2,0,X r-1,X r-2,0,X r-1] [X r-4,1,X r-2,X r-3,1,X r-2] 1
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))))))
  all_goals have hx:=x_large r
  all_goals omega
theorem double_mid (r:Nat) : Trace (X r) 1 1 (AS r 2 1).mid (AS r 2 1).mid (AS r 4 2).mid 1 := by
  change Trace (X r) 1 1 [X r-1,0,X r-1] [X r-1,0,X r-1] [X r-1,1,X r-2] 1
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1)))
  all_goals have hx:=x_large r
  all_goals omega
theorem double_hi (r:Nat) : Trace (X r) 1 1 (AS r 2 1).hi (AS r 2 1).hi (AS r 4 2).hi 1 := by
  change Trace (X r) 1 1 [0,1,X r-1] [0,1,X r-1] [1,2,X r-2] 1
  refine Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1)))
  all_goals have hx:=x_large r
  all_goals omega
theorem double_literal (r n:Nat) : num (word r (AS r 4 2) n)=2*num (word r (AS r 2 1) n) := by
  have h:Trace (X r) 1 0 (vals (AS r 2 1) n) (vals (AS r 2 1) n) (vals (AS r 4 2) n) 1 :=
    trace_append (double_lo r) (trace_append (trace_reps (double_mid r) n) (double_hi r))
  have hh:=trace_ev h
  have hl:=trace_len h
  rw [word_num _ _ _ (by change 3<10^1;decide),word_num _ _ _ (by change 1<10^1;decide)]
  rw [←hl]
  change ev (X r) (vals (AS r 4 2) n)+X r^(vals (AS r 2 1) n).length*3=
    2*(ev (X r) (vals (AS r 2 1) n)+X r^(vals (AS r 2 1) n).length*1)
  omega
theorem doubling_same_next (r n:Nat) :
    step (num (word r (AS r 2 1) n))=step (2*num (word r (AS r 2 1) n)) := by
  rw [←double_literal,step_AS _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
    step_AS _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
#print axioms step_AS
#print axioms widths_AS
#print axioms safe_AS
#print axioms connected_fiber
#print axioms double_literal
#print axioms doubling_same_next

end Fusion196.CorridorRankRepick.CyclotomicCountRepair.Fiber
