import CountIncrementGauge
namespace Fusion196.CorridorRankRepick.CyclotomicCountRepair
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset Fusion196.CorridorRankRepick
open Fusion196.CorridorRankRepick.Elastic
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- X is the imported decimal block base of width r+3. Thus k≥3 in this first formal module.
def Nspec (r:Nat) : Spec := ⟨[X r-2,1,X r-2,X r-3,3,X r-4],[X r-1,3,X r-4],[1,2,X r-2],1,1⟩
def Wspec (r:Nat) : Spec := ⟨[X r-4,3,7,X r-8,3,X r-4],[X r-1,3,X r-4],[X r-4,3,X r-4],1,3⟩
def Fspec (r:Nat) : Spec := ⟨[X r-11,10,0,X r-11,10,X r-11],[X r-1,10,X r-11],[X r-1,10,X r-11],2,10⟩
def N2 (r:Nat) : Spec := ⟨[X r-2,1,X r-2,X r-3],[3],[X r-4,1,2,X r-2],1,1⟩
def W2 (r:Nat) : Spec := ⟨[X r-4,3,7,X r-8],[3],[X r-4,X r-4,3,X r-4],1,3⟩
def F2 (r:Nat) : Spec := ⟨[X r-11,10,0,X r-11],[10],[X r-11,X r-1,10,X r-11],2,10⟩
def N4 (r:Nat) : Spec := ⟨[X r-2,1,X r-2,X r-3,3,X r-4],[X r-1,3,X r-4],[X r-1,3,X r-4,1,2,X r-2],1,1⟩
def W4 (r:Nat) : Spec := ⟨[X r-4,3,7,X r-8,3,X r-4],[X r-1,3,X r-4],[X r-1,3,X r-4,X r-4,3,X r-4],1,3⟩
def F4 (r:Nat) : Spec := ⟨[X r-11,10,0,X r-11,10,X r-11],[X r-1,10,X r-11],[X r-1,10,X r-11,X r-1,10,X r-11],2,10⟩
theorem rr_n2 (r:Nat) : paddedReverse (sz r) (X r-2)=X r-1-V r*100 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (2-1)=100 by decide +kernel]
theorem rr_s1 (r:Nat) : paddedReverse (sz r) (1)=V r*100 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 1=100 by decide +kernel]
theorem rr_n3 (r:Nat) : paddedReverse (sz r) (X r-3)=X r-1-V r*200 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (3-1)=200 by decide +kernel]
theorem rr_s3 (r:Nat) : paddedReverse (sz r) (3)=V r*300 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 3=300 by decide +kernel]
theorem rr_n4 (r:Nat) : paddedReverse (sz r) (X r-4)=X r-1-V r*300 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (4-1)=300 by decide +kernel]
theorem rr_s2 (r:Nat) : paddedReverse (sz r) (2)=V r*200 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 2=200 by decide +kernel]
theorem rr_s7 (r:Nat) : paddedReverse (sz r) (7)=V r*700 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 7=700 by decide +kernel]
theorem rr_n8 (r:Nat) : paddedReverse (sz r) (X r-8)=X r-1-V r*700 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (8-1)=700 by decide +kernel]
theorem rr_n1 (r:Nat) : paddedReverse (sz r) (X r-1)=X r-1-V r*0 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (1-1)=0 by decide +kernel]
theorem trace_N2_lo (r:Nat) :
    Trace (X r) 10 1 (N2 r).lo (revs r (N2 r).hi) (F2 r).lo 7 := by
  change Trace (X r) 10 1 [X r-2,1,X r-2,X r-3] [paddedReverse (sz r) (X r-2),paddedReverse (sz r) (2),paddedReverse (sz r) (1),paddedReverse (sz r) (X r-4)] [X r-11,10,0,X r-11] 7
  refine Trace.cons (cnext:=9) ?_ (Trace.cons (cnext:=2) ?_ (Trace.cons (cnext:=2) ?_ (Trace.cons (cnext:=7) ?_ (Trace.nil 7))))
  all_goals simp only [rr_n2 r,rr_s2 r,rr_s1 r,rr_n4 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_N2_mid (r:Nat) :
    Trace (X r) 10 7 (N2 r).mid (revs r (N2 r).mid) (F2 r).mid 3 := by
  change Trace (X r) 10 7 [3] [paddedReverse (sz r) (3)] [10] 3
  refine Trace.cons (cnext:=3) ?_ (Trace.nil 3)
  all_goals simp only [rr_s3 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_N2_hi (r:Nat) :
    Trace (X r) 10 3 (N2 r).hi (revs r (N2 r).lo) (F2 r).hi 9 := by
  change Trace (X r) 10 3 [X r-4,1,2,X r-2] [paddedReverse (sz r) (X r-3),paddedReverse (sz r) (X r-2),paddedReverse (sz r) (1),paddedReverse (sz r) (X r-2)] [X r-11,X r-1,10,X r-11] 9
  refine Trace.cons (cnext:=8) ?_ (Trace.cons (cnext:=8) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=9) ?_ (Trace.nil 9))))
  all_goals simp only [rr_n3 r,rr_n2 r,rr_s1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_W2_lo (r:Nat) :
    Trace (X r) 10 3 (W2 r).lo (revs r (W2 r).hi) (F2 r).lo 7 := by
  change Trace (X r) 10 3 [X r-4,3,7,X r-8] [paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-4),paddedReverse (sz r) (X r-4)] [X r-11,10,0,X r-11] 7
  refine Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=7) ?_ (Trace.nil 7))))
  all_goals simp only [rr_n4 r,rr_s3 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_W2_mid (r:Nat) :
    Trace (X r) 10 7 (W2 r).mid (revs r (W2 r).mid) (F2 r).mid 3 := by
  change Trace (X r) 10 7 [3] [paddedReverse (sz r) (3)] [10] 3
  refine Trace.cons (cnext:=3) ?_ (Trace.nil 3)
  all_goals simp only [rr_s3 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_W2_hi (r:Nat) :
    Trace (X r) 10 3 (W2 r).hi (revs r (W2 r).lo) (F2 r).hi 7 := by
  change Trace (X r) 10 3 [X r-4,X r-4,3,X r-4] [paddedReverse (sz r) (X r-8),paddedReverse (sz r) (7),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-4)] [X r-11,X r-1,10,X r-11] 7
  refine Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=7) ?_ (Trace.nil 7))))
  all_goals simp only [rr_n8 r,rr_s7 r,rr_s3 r,rr_n4 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_N4_lo (r:Nat) :
    Trace (X r) 10 1 (N4 r).lo (revs r (N4 r).hi) (F4 r).lo 10 := by
  change Trace (X r) 10 1 [X r-2,1,X r-2,X r-3,3,X r-4] [paddedReverse (sz r) (X r-2),paddedReverse (sz r) (2),paddedReverse (sz r) (1),paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-1)] [X r-11,10,0,X r-11,10,X r-11] 10
  refine Trace.cons (cnext:=9) ?_ (Trace.cons (cnext:=2) ?_ (Trace.cons (cnext:=2) ?_ (Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10))))))
  all_goals simp only [rr_n2 r,rr_s2 r,rr_s1 r,rr_n4 r,rr_s3 r,rr_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_N4_mid (r:Nat) :
    Trace (X r) 10 10 (N4 r).mid (revs r (N4 r).mid) (F4 r).mid 10 := by
  change Trace (X r) 10 10 [X r-1,3,X r-4] [paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-1)] [X r-1,10,X r-11] 10
  refine Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10)))
  all_goals simp only [rr_n4 r,rr_s3 r,rr_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_N4_hi (r:Nat) :
    Trace (X r) 10 10 (N4 r).hi (revs r (N4 r).lo) (F4 r).hi 9 := by
  change Trace (X r) 10 10 [X r-1,3,X r-4,1,2,X r-2] [paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-3),paddedReverse (sz r) (X r-2),paddedReverse (sz r) (1),paddedReverse (sz r) (X r-2)] [X r-1,10,X r-11,X r-1,10,X r-11] 9
  refine Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=8) ?_ (Trace.cons (cnext:=8) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=9) ?_ (Trace.nil 9))))))
  all_goals simp only [rr_n4 r,rr_s3 r,rr_n3 r,rr_n2 r,rr_s1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_W4_lo (r:Nat) :
    Trace (X r) 10 3 (W4 r).lo (revs r (W4 r).hi) (F4 r).lo 10 := by
  change Trace (X r) 10 3 [X r-4,3,7,X r-8,3,X r-4] [paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-4),paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-1)] [X r-11,10,0,X r-11,10,X r-11] 10
  refine Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10))))))
  all_goals simp only [rr_n4 r,rr_s3 r,rr_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_W4_mid (r:Nat) :
    Trace (X r) 10 10 (W4 r).mid (revs r (W4 r).mid) (F4 r).mid 10 := by
  change Trace (X r) 10 10 [X r-1,3,X r-4] [paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-1)] [X r-1,10,X r-11] 10
  refine Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10)))
  all_goals simp only [rr_n4 r,rr_s3 r,rr_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem trace_W4_hi (r:Nat) :
    Trace (X r) 10 10 (W4 r).hi (revs r (W4 r).lo) (F4 r).hi 7 := by
  change Trace (X r) 10 10 [X r-1,3,X r-4,X r-4,3,X r-4] [paddedReverse (sz r) (X r-4),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-8),paddedReverse (sz r) (7),paddedReverse (sz r) (3),paddedReverse (sz r) (X r-4)] [X r-1,10,X r-11,X r-1,10,X r-11] 7
  refine Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=7) ?_ (Trace.cons (cnext:=3) ?_ (Trace.cons (cnext:=7) ?_ (Trace.nil 7))))))
  all_goals simp only [rr_n4 r,rr_s3 r,rr_n8 r,rr_s7 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem cells_N2 (r:Nat) : ∀ a∈(N2 r).lo++((N2 r).mid++(N2 r).hi),a<X r := by
  intro a ha
  simp [N2] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_N2 (r n:Nat) : Bounded (word r (N2 r) n) :=
  word_bound _ _ _ (by change 1<10^1;decide) (cells_N2 r)
theorem full_N2 (r n:Nat) : Full (word r (N2 r) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤1;decide) (by change 1<10^1;decide) (cells_N2 r)
theorem cells_W2 (r:Nat) : ∀ a∈(W2 r).lo++((W2 r).mid++(W2 r).hi),a<X r := by
  intro a ha
  simp [W2] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_W2 (r n:Nat) : Bounded (word r (W2 r) n) :=
  word_bound _ _ _ (by change 3<10^1;decide) (cells_W2 r)
theorem full_W2 (r n:Nat) : Full (word r (W2 r) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤3;decide) (by change 3<10^1;decide) (cells_W2 r)
theorem cells_F2 (r:Nat) : ∀ a∈(F2 r).lo++((F2 r).mid++(F2 r).hi),a<X r := by
  intro a ha
  simp [F2] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_F2 (r n:Nat) : Bounded (word r (F2 r) n) :=
  word_bound _ _ _ (by change 10<10^2;decide) (cells_F2 r)
theorem full_F2 (r n:Nat) : Full (word r (F2 r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤10;decide) (by change 10<10^2;decide) (cells_F2 r)
theorem cells_N4 (r:Nat) : ∀ a∈(N4 r).lo++((N4 r).mid++(N4 r).hi),a<X r := by
  intro a ha
  simp [N4] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_N4 (r n:Nat) : Bounded (word r (N4 r) n) :=
  word_bound _ _ _ (by change 1<10^1;decide) (cells_N4 r)
theorem full_N4 (r n:Nat) : Full (word r (N4 r) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤1;decide) (by change 1<10^1;decide) (cells_N4 r)
theorem cells_W4 (r:Nat) : ∀ a∈(W4 r).lo++((W4 r).mid++(W4 r).hi),a<X r := by
  intro a ha
  simp [W4] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_W4 (r n:Nat) : Bounded (word r (W4 r) n) :=
  word_bound _ _ _ (by change 3<10^1;decide) (cells_W4 r)
theorem full_W4 (r n:Nat) : Full (word r (W4 r) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤3;decide) (by change 3<10^1;decide) (cells_W4 r)
theorem cells_F4 (r:Nat) : ∀ a∈(F4 r).lo++((F4 r).mid++(F4 r).hi),a<X r := by
  intro a ha
  simp [F4] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_F4 (r n:Nat) : Bounded (word r (F4 r) n) :=
  word_bound _ _ _ (by change 10<10^2;decide) (cells_F4 r)
theorem full_F4 (r n:Nat) : Full (word r (F4 r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤10;decide) (by change 10<10^2;decide) (cells_F4 r)
theorem cells_Nspec (r:Nat) : ∀ a∈(Nspec r).lo++((Nspec r).mid++(Nspec r).hi),a<X r := by
  intro a ha
  simp [Nspec] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_Nspec (r n:Nat) : Bounded (word r (Nspec r) n) :=
  word_bound _ _ _ (by change 1<10^1;decide) (cells_Nspec r)
theorem full_Nspec (r n:Nat) : Full (word r (Nspec r) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤1;decide) (by change 1<10^1;decide) (cells_Nspec r)
theorem cells_Wspec (r:Nat) : ∀ a∈(Wspec r).lo++((Wspec r).mid++(Wspec r).hi),a<X r := by
  intro a ha
  simp [Wspec] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_Wspec (r n:Nat) : Bounded (word r (Wspec r) n) :=
  word_bound _ _ _ (by change 3<10^1;decide) (cells_Wspec r)
theorem full_Wspec (r n:Nat) : Full (word r (Wspec r) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤3;decide) (by change 3<10^1;decide) (cells_Wspec r)
theorem cells_Fspec (r:Nat) : ∀ a∈(Fspec r).lo++((Fspec r).mid++(Fspec r).hi),a<X r := by
  intro a ha
  simp [Fspec] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound_Fspec (r n:Nat) : Bounded (word r (Fspec r) n) :=
  word_bound _ _ _ (by change 10<10^2;decide) (cells_Fspec r)
theorem full_Fspec (r n:Nat) : Full (word r (Fspec r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤10;decide) (by change 10<10^2;decide) (cells_Fspec r)
theorem step_N2 (r:Nat)  :
    step (num (word r (N2 r) 1))=num (word r (F2 r) 1) := by
  apply row_step r 1 (N2 r) (F2 r) 9 (by change 1<10^1;decide) (by change 10<10^2;decide)
    (bound_N2 _ _) (full_N2 _ _)
  · change Trace (X r) 10 (paddedReverse 1 1) (vals (N2 r) 1) (revs r (vals (N2 r) 1)) (vals (F2 r) 1) 9
    rw [show paddedReverse 1 1=1 by decide +kernel]
    rw [vals_revs]
    simpa only [vals,reps,List.append_nil] using trace_append (trace_N2_lo r) (trace_append (trace_N2_mid r) (trace_N2_hi r))
  · change 1+9=10
    decide
theorem step_W2 (r:Nat)  :
    step (num (word r (W2 r) 1))=num (word r (F2 r) 1) := by
  apply row_step r 1 (W2 r) (F2 r) 7 (by change 3<10^1;decide) (by change 10<10^2;decide)
    (bound_W2 _ _) (full_W2 _ _)
  · change Trace (X r) 10 (paddedReverse 1 3) (vals (W2 r) 1) (revs r (vals (W2 r) 1)) (vals (F2 r) 1) 7
    rw [show paddedReverse 1 3=3 by decide +kernel]
    rw [vals_revs]
    simpa only [vals,reps,List.append_nil] using trace_append (trace_W2_lo r) (trace_append (trace_W2_mid r) (trace_W2_hi r))
  · change 3+7=10
    decide
theorem step_N4 (r:Nat) (n:Nat) :
    step (num (word r (N4 r) n))=num (word r (F4 r) n) := by
  apply row_step r n (N4 r) (F4 r) 9 (by change 1<10^1;decide) (by change 10<10^2;decide)
    (bound_N4 _ _) (full_N4 _ _)
  · change Trace (X r) 10 (paddedReverse 1 1) (vals (N4 r) n) (revs r (vals (N4 r) n)) (vals (F4 r) n) 9
    rw [show paddedReverse 1 1=1 by decide +kernel]
    exact row_trace r n (N4 r) (F4 r) 1 10 9 (trace_N4_lo r) (trace_N4_mid r) (trace_N4_hi r)
  · change 1+9=10
    decide
theorem step_W4 (r:Nat) (n:Nat) :
    step (num (word r (W4 r) n))=num (word r (F4 r) n) := by
  apply row_step r n (W4 r) (F4 r) 7 (by change 3<10^1;decide) (by change 10<10^2;decide)
    (bound_W4 _ _) (full_W4 _ _)
  · change Trace (X r) 10 (paddedReverse 1 3) (vals (W4 r) n) (revs r (vals (W4 r) n)) (vals (F4 r) n) 7
    rw [show paddedReverse 1 3=3 by decide +kernel]
    exact row_trace r n (W4 r) (F4 r) 3 10 7 (trace_W4_lo r) (trace_W4_mid r) (trace_W4_hi r)
  · change 3+7=10
    decide

theorem small_eq_N (r:Nat) : word r (Nspec r) 0=word r (N2 r) 1 := rfl
theorem big_eq_N (r n:Nat) : word r (Nspec r) (n+1)=word r (N4 r) n := by
  unfold word
  have h:vals (Nspec r) (n+1)=vals (N4 r) n := by
    change (Nspec r).lo++(reps (Nspec r).mid (n+1)++(Nspec r).hi)=_
    rw [reps_add]
    simp only [vals,Nspec,N4,reps,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  rw [h]
  rfl

theorem small_eq_W (r:Nat) : word r (Wspec r) 0=word r (W2 r) 1 := rfl
theorem big_eq_W (r n:Nat) : word r (Wspec r) (n+1)=word r (W4 r) n := by
  unfold word
  have h:vals (Wspec r) (n+1)=vals (W4 r) n := by
    change (Wspec r).lo++(reps (Wspec r).mid (n+1)++(Wspec r).hi)=_
    rw [reps_add]
    simp only [vals,Wspec,W4,reps,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  rw [h]
  rfl

theorem small_eq_F (r:Nat) : word r (Fspec r) 0=word r (F2 r) 1 := rfl
theorem big_eq_F (r n:Nat) : word r (Fspec r) (n+1)=word r (F4 r) n := by
  unfold word
  have h:vals (Fspec r) (n+1)=vals (F4 r) n := by
    change (Fspec r).lo++(reps (Fspec r).mid (n+1)++(Fspec r).hi)=_
    rw [reps_add]
    simp only [vals,Fspec,F4,reps,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  rw [h]
  rfl
theorem step_Nspec (r n:Nat) : step (num (word r (Nspec r) n))=num (word r (Fspec r) n) := by
  cases n with
  | zero=>rw [small_eq_N,small_eq_F,step_N2]
  | succ n=>rw [big_eq_N,big_eq_F,step_N4]
theorem step_Wspec (r n:Nat) : step (num (word r (Wspec r) n))=num (word r (Fspec r) n) := by
  cases n with
  | zero=>rw [small_eq_W,small_eq_F,step_W2]
  | succ n=>rw [big_eq_W,big_eq_F,step_W4]
theorem shared (r n:Nat) : step (num (word r (Nspec r) n))=step (num (word r (Wspec r) n)) := by rw [step_Nspec,step_Wspec]
theorem width_eq (r n:Nat) : width (word r (Nspec r) n)=width (word r (Wspec r) n) := by
  rw [word_width,word_width]
  simp [vals,Nspec,Wspec,reps_len]
theorem mod_N (r n:Nat) : num (word r (Nspec r) n)%100=98 := by
  rw [word_mod100 _ _ _ (X r-2) _ (by rfl),neg_mod100 _ _ (by decide)] <;> decide
theorem mod_W (r n:Nat) : num (word r (Wspec r) n)%100=96 := by
  rw [word_mod100 _ _ _ (X r-4) _ (by rfl),neg_mod100 _ _ (by decide)] <;> decide
theorem mod_F (r n:Nat) : num (word r (Fspec r) n)%100=89 := by
  rw [word_mod100 _ _ _ (X r-11) _ (by rfl),neg_mod100 _ _ (by decide)] <;> decide
theorem safe_N (r n:Nat) : ¬Palindrome (num (word r (Nspec r) n)) := by
  intro hp
  have he:step (num (word r (Nspec r) n))=num (word r (Nspec r) n)+num (word r (Nspec r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_Nspec] at he
  have hh:=congrArg (fun z:Nat=>z%100) he
  change num (word r (Fspec r) n)%100=(num (word r (Nspec r) n)+num (word r (Nspec r) n))%100 at hh
  rw [Nat.add_mod,mod_F,mod_N] at hh
  omega
theorem safe_W (r n:Nat) : ¬Palindrome (num (word r (Wspec r) n)) := by
  intro hp
  have he:step (num (word r (Wspec r) n))=num (word r (Wspec r) n)+num (word r (Wspec r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_Wspec] at he
  have hh:=congrArg (fun z:Nat=>z%100) he
  change num (word r (Fspec r) n)%100=(num (word r (Wspec r) n)+num (word r (Wspec r) n))%100 at hh
  rw [Nat.add_mod,mod_F,mod_W] at hh
  omega
theorem safe_F (r n:Nat) : ¬Palindrome (num (word r (Fspec r) n)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound_Fspec _ _) (full_Fspec _ _)] at hp
  have hh:=congrArg (fun z:Nat=>z%100) hp
  change backwards (word r (Fspec r) n)%100=num (word r (Fspec r) n)%100 at hh
  rw [word_back _ _ _ (by change 10<10^2;decide),mod_F] at hh
  change (paddedReverse 2 10+100*ev (X r) (revs r (vals (Fspec r) n)))%100=89 at hh
  rw [show paddedReverse 2 10=1 by decide +kernel,Nat.add_mod,Nat.mul_mod] at hh
  simp at hh
theorem safe_component (r n:Nat) :
    SafeComponent.Connected step Palindrome (num (word r (Nspec r) n)) (num (word r (Wspec r) n)) := by
  have h:SafeComponent.Connected step Palindrome (num (word r (Nspec r) n)) (num (word r (Nspec r) n)):=.refl
  have h1:=h.forward (safe_N r n)
  rw [shared] at h1
  exact h1.backward (safe_W r n)
#print axioms shared
#print axioms safe_component
#print axioms safe_F

theorem w_num_eval (r n:Nat) :
    num (word r (Wspec r) n)=ev (X r) (vals (Wspec r) n++[3]) := by
  rw [word_num _ _ _ (by change 3<10^1;decide),ev_append]
  simp [Wspec,ev]
theorem even_mid (r:Nat) : evenSum ((Wspec r).mid++(Wspec r).mid)=2*(X r-1) := by
  change (X r-1)+((X r-4)+3)=_
  have hx:=x_large r
  omega
theorem odd_mid (r:Nat) : oddSum ((Wspec r).mid++(Wspec r).mid)=2*(X r-1) := by
  change 3+((X r-1)+(X r-4))=_
  have hx:=x_large r
  omega
theorem m2_factor (r:Nat) : (X r-1)*(X r+1)=M2 r := by
  unfold M2
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.pow_two]
  have hx:=x_pos r
  have hh:=Nat.le_mul_of_pos_left (X r) hx
  omega
theorem mid_pair_cong (r:Nat) :
    Cong (M2 r) (ev (X r) ((Wspec r).mid++(Wspec r).mid)) 0 := by
  have h:=eval_cong r ((Wspec r).mid++(Wspec r).mid)
  rw [even_mid,odd_mid] at h
  have he:2*(X r-1)+X r*(2*(X r-1))=2*M2 r := by
    calc
      _=(2*(X r-1))*(X r+1) := by rw [Nat.mul_add,Nat.mul_one];ac_rfl
      _=2*M2 r := by rw [Nat.mul_assoc,m2_factor]
  rw [he] at h
  exact cg_trans h ⟨0,2,by simp⟩
theorem mids_cong (r u:Nat) :
    Cong (M2 r) (ev (X r) (reps (Wspec r).mid (2*u))) 0 := by
  induction u with
  | zero=>exact cg_refl _ _
  | succ u ih=>
    rw [show 2*(u+1)=2+2*u by omega,reps_add]
    have h:=cg_eval_append r (reps (Wspec r).mid 2) (reps (Wspec r).mid (2*u)) 3 rfl
    have he:reps (Wspec r).mid 2=(Wspec r).mid++(Wspec r).mid := by simp [reps]
    rw [he] at h
    exact cg_trans h (by simpa using cg_add (mid_pair_cong r) ih)

theorem lo_cong (r:Nat) : Cong (M2 r) (ev (X r) (Wspec r).lo) (X r+6+X r*(2*X r-9)) := by
  have h:=eval_cong r (Wspec r).lo
  have he:evenSum (Wspec r).lo=X r+6 := by
    change (X r-4)+(7+3)=_
    have hx:=x_large r
    omega
  have ho:oddSum (Wspec r).lo=2*X r-9 := by
    change 3+((X r-8)+(X r-4))=_
    have hx:=x_large r
    omega
  rw [he,ho] at h
  exact h
theorem hi_cong (r:Nat) : Cong (M2 r) (ev (X r) ((Wspec r).hi++[3])) (2*X r-8+X r*6) := by
  have h:=eval_cong r ((Wspec r).hi++[3])
  have he:evenSum ((Wspec r).hi++[3])=2*X r-8 := by
    change (X r-4)+(X r-4)=_
    have hx:=x_large r
    omega
  have ho:oddSum ((Wspec r).hi++[3])=6 := rfl
  rw [he,ho] at h
  exact h
theorem rank_divides (r u:Nat) : M2 r∣num (word r (Wspec r) (2*u)) := by
  rw [w_num_eval]
  have he:vals (Wspec r) (2*u)++[3]=(Wspec r).lo++(reps (Wspec r).mid (2*u)++((Wspec r).hi++[3])) := by
    simp only [vals,List.append_assoc]
  rw [he]
  have h1:=cg_eval_append r (Wspec r).lo (reps (Wspec r).mid (2*u)++((Wspec r).hi++[3])) 3 rfl
  have hlen:(reps (Wspec r).mid (2*u)).length=2*(3*u) := by simp [reps_len,Wspec];omega
  have h2:=cg_eval_append r (reps (Wspec r).mid (2*u)) ((Wspec r).hi++[3]) (3*u) hlen
  have h3:=cg_trans h2 (cg_add (mids_cong r u) (hi_cong r))
  have h4:=cg_trans h1 (cg_add (lo_cong r) h3)
  have he':X r+6+X r*(2*X r-9)+(0+(2*X r-8+X r*6))=2*M2 r := by
    have hx:=x_large r
    unfold M2
    rw [Nat.mul_sub,Nat.mul_sub,Nat.pow_two]
    have hmul:X r*(2*X r)=2*(X r*X r) := by ac_rfl
    rw [hmul,Nat.mul_comm (X r) 9,Nat.mul_comm (X r) 6]
    have hh:=Nat.mul_le_mul_left (X r) (show 9≤2*X r by omega)
    rw [hmul,Nat.mul_comm (X r) 9] at hh
    omega
  rw [he'] at h4
  exact cg_dvd (cg_trans h4 ⟨0,2,by simp⟩)
#print axioms rank_divides


def CGeom (y:Int) : Nat→Int
| 0=>0
| n+1=>1+y*CGeom y n

theorem CGeom_add (y:Int) (n:Nat): CGeom y (n+1)=CGeom y n+y^n := by
  induction n with
  | zero=>simp [CGeom]
  | succ n ih=>
    change 1+y*CGeom y (n+1)=CGeom y n.succ+y^(n+1)
    calc
      _=1+y*(CGeom y n+y^n) := by rw [ih]
      _=(1+y*CGeom y n)+y^(n+1) := by rw [Int.mul_add,Int.pow_succ]; ac_rfl
      _=_ := rfl

theorem ev_reps_geom (x:Nat) (xs:List Nat) (n:Nat) :
    (ev x (reps xs n):Int)=(ev x xs:Int)*CGeom ((x:Int)^xs.length) n := by
  induction n with
  | zero=>simp [reps,ev,CGeom]
  | succ n ih=>
    rw [reps,ev_append,Int.ofNat_add,Int.ofNat_mul,Int.natCast_pow,ih,CGeom]
    rw [Int.mul_add,Int.mul_one]
    ac_rfl

theorem cast_parts (r n:Nat) (p:Spec) (ha:p.a<10^p.d) :
    (num (word r p n):Int) = (ev (X r) p.lo:Int)+(X r:Int)^p.lo.length*
      ((ev (X r) p.mid:Int)*CGeom ((X r:Int)^p.mid.length) n+
        ((X r:Int)^p.mid.length)^n*((ev (X r) p.hi:Int)+(X r:Int)^p.hi.length*p.a)) := by
  rw [word_num _ _ _ ha,Int.ofNat_add,Int.ofNat_mul]
  unfold vals
  rw [ev_append,ev_append]
  simp only [List.length_append,reps_len,Nat.pow_add,Nat.pow_mul,Int.ofNat_add,Int.ofNat_mul,Int.natCast_pow,ev_reps_geom,Int.mul_add]
  ac_rfl

theorem CGeom_debt (y:Int) (n:Nat): (y-1)*CGeom y n=y^n-1 := by
  induction n with
  | zero=>simp [CGeom]
  | succ n ih=>
    rw [CGeom,Int.mul_add,Int.mul_one]
    have h:(y-1)*(y*CGeom y n)=y*((y-1)*CGeom y n) := by ac_rfl
    rw [h,ih,Int.mul_sub,Int.mul_one,Int.pow_succ,Int.mul_comm y (y^n)]
    omega

def zScale (a:Int) (xs:List Int) := xs.map (fun b=>a*b)
def zProduct : List Int→List Int→List Int
| [],_=>[]
| a::xs,ys=>zAdd (zScale a ys) (0::zProduct xs ys)
theorem zEval_scale (x a:Int) (xs:List Int) : zEval x (zScale a xs)=a*zEval x xs := by
  induction xs with
  | nil=>simp [zEval,zScale]
  | cons b xs ih=>
    change a*b+x*zEval x (zScale a xs)=a*(b+x*zEval x xs)
    rw [ih,Int.mul_add]
    ac_rfl
theorem zEval_product (x:Int) (xs ys:List Int) :
    zEval x (zProduct xs ys)=zEval x xs*zEval x ys := by
  induction xs with
  | nil=>simp [zProduct,zEval]
  | cons a xs ih=>
    rw [zProduct,zEval_add,zEval_scale,zEval_shift,ih]
    change a*zEval x ys+x*(zEval x xs*zEval x ys)=(a+x*zEval x xs)*zEval x ys
    rw [Int.add_mul]
    ac_rfl

def affPol (cs:List (Int×Int)) : List Int :=
  zAdd (cs.map Prod.snd) (0::cs.map Prod.fst)
inductive AffOK (x:Nat) : List Nat→List (Int×Int)→Prop
| nil : AffOK x [] []
| cons {d:Nat} {c:Int×Int} {ds:List Nat} {cs:List (Int×Int)} :
    (d:Int)=(x:Int)*c.1+c.2→AffOK x ds cs→AffOK x (d::ds) (c::cs)
theorem ev_aff (x:Nat) (ds:List Nat) (cs:List (Int×Int))
    (h:AffOK x ds cs):
    (ev x ds:Int)=zEval (x:Int) (affPol cs) := by
  induction h with
  | nil=>simp [ev,affPol,zEval,zAdd]
  | @cons d c ds cs hd hs ih=>
    have hq:zEval (x:Int) (affPol (c::cs))=
        (x:Int)*c.1+c.2+(x:Int)*zEval (x:Int) (affPol cs) := by
      simp only [affPol,List.map_cons,zEval_add,zEval_shift,zEval,Int.mul_add]
      ac_rfl
    rw [hq]
    change ((d+x*ev x ds:Nat):Int)=_
    rw [Int.ofNat_add,Int.ofNat_mul,hd,ih]

theorem cast_normalized (x h:Int) (n:Nat) (P M S:Int) :
    P+h*(M*CGeom x n+x^n*S) =
    (P+h*S)+h*((M+(x-1)*S)*CGeom x n) := by
  have he:=CGeom_debt x n
  have he':x^n=1+(x-1)*CGeom x n := by omega
  rw [he',Int.add_mul,Int.one_mul,Int.add_mul]
  simp only [Int.mul_add]
  ac_rfl

def zTrim : List Int→List Int
| []=>[]
| a::xs=>let p:=zTrim xs; if p=[] ∧ a=0 then [] else a::p

theorem zEval_trim (x:Int) (xs:List Int) : zEval x (zTrim xs)=zEval x xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change zEval x (if zTrim xs=[] ∧ a=0 then [] else a::zTrim xs)=_
    split
    · rename_i he
      obtain ⟨h1,h2⟩:=he
      rw [h1] at ih
      simp [zEval,h2,←ih]
    · simp only [zEval,ih]

def zSix : List Int := [0,0,0,0,0,0,1]
def zYminus : List Int := [-1,0,0,1]
theorem zEval_six (x:Int):zEval x zSix=x^6 := by simp [zSix,zEval,Int.pow_succ];ac_rfl
theorem zEval_Yminus (x:Int):zEval x zYminus=x^3-1 := by simp [zYminus,zEval,Int.pow_succ,Int.mul_assoc];omega
def polyBase (P S:List Int):List Int:=zAdd P (zProduct zSix S)
def polyFlux (M S:List Int):List Int:=zAdd M (zProduct zYminus S)
theorem eval_base (x:Int) (P S:List Int):zEval x (polyBase P S)=zEval x P+x^6*zEval x S := by
  rw [polyBase,zEval_add,zEval_product,zEval_six]
theorem eval_flux (x:Int) (M S:List Int):zEval x (polyFlux M S)=zEval x M+(x^3-1)*zEval x S := by
  rw [polyFlux,zEval_add,zEval_product,zEval_Yminus]
theorem zEval_trim_eq (x:Int) (P Q:List Int) (h:zTrim P=zTrim Q):zEval x P=zEval x Q := by
  rw [←zEval_trim x P,←zEval_trim x Q,h]

def pNP:List (Int×Int):=[(1,-2),(0,1),(1,-2),(1,-3),(0,3),(1,-4)]
theorem NP_cast (r:Nat) : (ev (X r) ((Nspec r).lo):Int)=zEval (X r) (affPol pNP) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Nspec,pNP,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

def pNM:List (Int×Int):=[(1,-1),(0,3),(1,-4)]
theorem NM_cast (r:Nat) : (ev (X r) ((Nspec r).mid):Int)=zEval (X r) (affPol pNM) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Nspec,pNM,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

def pNS:List (Int×Int):=[(0,1),(0,2),(1,-2),(0,1)]
theorem NS_cast (r:Nat) : (ev (X r) ((Nspec r).hi++[(Nspec r).a]):Int)=zEval (X r) (affPol pNS) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Nspec,pNS,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

theorem N_closed_coeff (r n:Nat) :
  (num (word r (Nspec r) n):Int)=
  zEval (X r) (polyBase (affPol pNP) (affPol pNS))+
    (X r:Int)^6*(zEval (X r) (polyFlux (affPol pNM) (affPol pNS))*CGeom ((X r:Int)^3) n) := by
  rw [cast_parts _ _ _ (by change 1<10^1;decide)]
  have hs: (ev (X r) ((Nspec r).hi++[(Nspec r).a]):Int) =
      (ev (X r) (Nspec r).hi:Int)+(X r:Int)^(Nspec r).hi.length*(Nspec r).a := by
    rw [ev_append,Int.ofNat_add,Int.ofNat_mul,Int.natCast_pow]
    simp [ev]
  rw [←hs,NP_cast,NM_cast,NS_cast]
  change _=_
  rw [eval_base,eval_flux]
  exact cast_normalized _ _ _ _ _ _

def pWP:List (Int×Int):=[(1,-4),(0,3),(0,7),(1,-8),(0,3),(1,-4)]
theorem WP_cast (r:Nat) : (ev (X r) ((Wspec r).lo):Int)=zEval (X r) (affPol pWP) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Wspec,pWP,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

def pWM:List (Int×Int):=[(1,-1),(0,3),(1,-4)]
theorem WM_cast (r:Nat) : (ev (X r) ((Wspec r).mid):Int)=zEval (X r) (affPol pWM) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Wspec,pWM,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

def pWS:List (Int×Int):=[(1,-4),(0,3),(1,-4),(0,3)]
theorem WS_cast (r:Nat) : (ev (X r) ((Wspec r).hi++[(Wspec r).a]):Int)=zEval (X r) (affPol pWS) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Wspec,pWS,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

theorem W_closed_coeff (r n:Nat) :
  (num (word r (Wspec r) n):Int)=
  zEval (X r) (polyBase (affPol pWP) (affPol pWS))+
    (X r:Int)^6*(zEval (X r) (polyFlux (affPol pWM) (affPol pWS))*CGeom ((X r:Int)^3) n) := by
  rw [cast_parts _ _ _ (by change 3<10^1;decide)]
  have hs: (ev (X r) ((Wspec r).hi++[(Wspec r).a]):Int) =
      (ev (X r) (Wspec r).hi:Int)+(X r:Int)^(Wspec r).hi.length*(Wspec r).a := by
    rw [ev_append,Int.ofNat_add,Int.ofNat_mul,Int.natCast_pow]
    simp [ev]
  rw [←hs,WP_cast,WM_cast,WS_cast]
  change _=_
  rw [eval_base,eval_flux]
  exact cast_normalized _ _ _ _ _ _

def pFP:List (Int×Int):=[(1,-11),(0,10),(0,0),(1,-11),(0,10),(1,-11)]
theorem FP_cast (r:Nat) : (ev (X r) ((Fspec r).lo):Int)=zEval (X r) (affPol pFP) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Fspec,pFP,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

def pFM:List (Int×Int):=[(1,-1),(0,10),(1,-11)]
theorem FM_cast (r:Nat) : (ev (X r) ((Fspec r).mid):Int)=zEval (X r) (affPol pFM) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Fspec,pFM,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

def pFS:List (Int×Int):=[(1,-1),(0,10),(1,-11),(0,10)]
theorem FS_cast (r:Nat) : (ev (X r) ((Fspec r).hi++[(Fspec r).a]):Int)=zEval (X r) (affPol pFS) := by
  apply ev_aff
  have hx:=x_large r
  repeat' first | apply AffOK.cons | exact AffOK.nil
  all_goals simp only [Fspec,pFS,List.append_cons,List.append_nil]
  all_goals try rw [Int.ofNat_sub (by omega)]
  all_goals simp
  all_goals omega

theorem F_closed_coeff (r n:Nat) :
  (num (word r (Fspec r) n):Int)=
  zEval (X r) (polyBase (affPol pFP) (affPol pFS))+
    (X r:Int)^6*(zEval (X r) (polyFlux (affPol pFM) (affPol pFS))*CGeom ((X r:Int)^3) n) := by
  rw [cast_parts _ _ _ (by change 10<10^2;decide)]
  have hs: (ev (X r) ((Fspec r).hi++[(Fspec r).a]):Int) =
      (ev (X r) (Fspec r).hi:Int)+(X r:Int)^(Fspec r).hi.length*(Fspec r).a := by
    rw [ev_append,Int.ofNat_add,Int.ofNat_mul,Int.natCast_pow]
    simp [ev]
  rw [←hs,FP_cast,FM_cast,FS_cast]
  change _=_
  rw [eval_base,eval_flux]
  exact cast_normalized _ _ _ _ _ _

def zC2 : List Int := [1,0,1]
def zCm : List Int := [-1,1]
def zY : List Int := [0,0,0,1]
def zY2 : List Int := [0,0,0,0,0,0,1]
def zYp : List Int := [1,0,0,1]
def zYgeom3 : List Int := [1,0,0,1,0,0,1]
def zXs : List Int := [0,0,1]
theorem eval_C2 (x:Int):zEval x zC2=x^2+1 := by simp [zC2,zEval,Int.pow_succ];ac_rfl
theorem eval_Cm (x:Int):zEval x zCm=x-1 := by simp [zCm,zEval];omega
theorem eval_Y (x:Int):zEval x zY=x^3 := by simp [zY,zEval,Int.pow_succ];ac_rfl
theorem eval_Y2 (x:Int):zEval x zY2=(x^3)^2 := by simp [zY2,zEval,Int.pow_succ];ac_rfl
theorem eval_Yp (x:Int):zEval x zYp=1+x^3 := by simp [zYp,zEval,Int.pow_succ];ac_rfl
theorem eval_Ygeom3 (x:Int):zEval x zYgeom3=1+x^3+(x^3)^2 := by simp [zYgeom3,zEval,Int.pow_succ,Int.mul_add];ac_rfl
theorem eval_Xs (x:Int):zEval x zXs=x^2 := by simp [zXs,zEval,Int.pow_succ]
def HN : List Int := zProduct (zProduct (zScale 2 zCm) zC2) zYp
def HW : List Int := zProduct (zScale 4 zCm) zC2
def HF : List Int := zScale 11 zCm
theorem eval_HN (x:Int):zEval x HN=2*(x-1)*(x^2+1)*(1+x^3) := by rw [HN,zEval_product,zEval_product,zEval_scale,eval_Cm,eval_C2,eval_Yp]
theorem eval_HW (x:Int):zEval x HW=4*(x-1)*(x^2+1) := by rw [HW,zEval_product,zEval_scale,eval_Cm,eval_C2]
theorem eval_HF (x:Int):zEval x HF=11*(x-1) := by rw [HF,zEval_scale,eval_Cm]

theorem N_base_poly (x:Int):zEval x (polyBase (affPol pNP) (affPol pNS))=zEval x (zProduct HN zYp) := by
  apply zEval_trim_eq
  decide +kernel

theorem N_flux_poly (x:Int):zEval x (polyFlux (affPol pNM) (affPol pNS))=zEval x (HN) := by
  apply zEval_trim_eq
  decide +kernel

theorem W_base_poly (x:Int):zEval x (polyBase (affPol pWP) (affPol pWS))=zEval x (zAdd (zAdd (zAdd (zProduct HW zYgeom3) (zScale 11 zXs)) (zScale (-8) zY)) (zScale (-3) zY2)) := by
  apply zEval_trim_eq
  decide +kernel

theorem W_flux_poly (x:Int):zEval x (polyFlux (affPol pWM) (affPol pWS))=zEval x (zAdd (zProduct HW zY) (zScale (-3) zYminus)) := by
  apply zEval_trim_eq
  decide +kernel

theorem F_base_poly (x:Int):zEval x (polyBase (affPol pFP) (affPol pFS))=zEval x (zProduct HF (zAdd (zProduct zC2 zYgeom3) (zNeg zXs))) := by
  apply zEval_trim_eq
  decide +kernel

theorem F_flux_poly (x:Int):zEval x (polyFlux (affPol pFM) (affPol pFS))=zEval x (zProduct (zProduct HF zC2) zY) := by
  apply zEval_trim_eq
  decide +kernel

theorem numeric_N (r n:Nat) :
  let x:Int:=X r
  let y:=x^3
  (num (word r (Nspec r) n):Int)=2*(x-1)*(x^2+1)*(1+y)*CGeom y (n+2) := by
  dsimp only
  rw [N_closed_coeff,N_base_poly,N_flux_poly,zEval_product,eval_HN,eval_Yp]
  rw [show ((X r:Int)^6)=((X r:Int)^3)^2 by simp [Int.pow_succ];ac_rfl]
  rw [show n+2=(n+1)+1 by omega,CGeom,CGeom]
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_one,Int.mul_add]
  ac_rfl
theorem numeric_W (r n:Nat) :
  let x:Int:=X r
  let y:=x^3
  (num (word r (Wspec r) n):Int)=4*(x-1)*(x^2+1)*CGeom y (n+3)+11*x^2-8*y-3*y^(n+2) := by
  dsimp only
  rw [W_closed_coeff,W_base_poly,W_flux_poly]
  simp only [zEval_add,zEval_product,zEval_scale,eval_HW,eval_Ygeom3,eval_Xs,eval_Y,eval_Y2,zEval_Yminus]
  rw [show ((X r:Int)^6)=((X r:Int)^3)^2 by simp [Int.pow_succ];ac_rfl]
  rw [show n+3=((n+1)+1)+1 by omega,CGeom,CGeom,CGeom]
  have hd:=CGeom_debt ((X r:Int)^3) n
  have hp:((X r:Int)^3)^n=1+(((X r:Int)^3)-1)*CGeom ((X r:Int)^3) n := by omega
  have hp2:((X r:Int)^3)^(n+2)=((X r:Int)^3)^n*((X r:Int)^3)*((X r:Int)^3) := by rw [show n+2=(n+1)+1 by omega];rfl
  rw [hp2,hp]
  simp only [Int.pow_succ,Int.pow_zero,Int.sub_eq_add_neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_one,Int.one_mul,Int.neg_neg]
  ac_nf
  omega
theorem numeric_F (r n:Nat) :
  let x:Int:=X r
  let y:=x^3
  (num (word r (Fspec r) n):Int)=11*(x-1)*((x^2+1)*CGeom y (n+3)-x^2) := by
  dsimp only
  rw [F_closed_coeff,F_base_poly,F_flux_poly]
  simp only [zEval_add,zEval_product,zEval_neg,eval_HF,eval_C2,eval_Ygeom3,eval_Xs,eval_Y]
  rw [show ((X r:Int)^6)=((X r:Int)^3)^2 by simp [Int.pow_succ];ac_rfl]
  rw [show n+3=((n+1)+1)+1 by omega,CGeom,CGeom,CGeom]
  simp only [Int.pow_succ,Int.pow_zero,Int.sub_eq_add_neg,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
  ac_rfl
#print axioms numeric_N
#print axioms numeric_W
#print axioms numeric_F


theorem widths (r n:Nat) :
  width (word r (Nspec r) n)=sz r*(9+3*n)+1 ∧
  width (word r (Wspec r) n)=sz r*(9+3*n)+1 ∧
  width (word r (Fspec r) n)=sz r*(9+3*n)+2 := by
  simp only [word_width,vals,List.length_append,reps_len]
  change sz r*(6+(3*n+3))+1=sz r*(9+3*n)+1 ∧
    sz r*(6+(3*n+3))+1=sz r*(9+3*n)+1 ∧
    sz r*(6+(3*n+3))+2=sz r*(9+3*n)+2
  rw [show 6+(3*n+3)=9+3*n by omega]
  exact ⟨rfl,rfl,rfl⟩
#print axioms widths

end Fusion196.CorridorRankRepick.CyclotomicCountRepair
