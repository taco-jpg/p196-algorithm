import CorridorRankRepick
namespace Fusion196.CorridorRankRepick.Elastic
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def p0 (r:Nat) : Spec := ⟨[0,X r-1],[X r-1,X r-1,0,0,X r-1],[X r-1,X r-1],0,0⟩
def p1 (r:Nat) : Spec := ⟨[X r-1,X r-2],[X r-1,0,1,X r-1,X r-2],[X r-1,0],1,1⟩
def p2 (r:Nat) : Spec := ⟨[0,X r-11],[X r-1,X r-1,10,0,X r-11],[X r-1,X r-1],2,10⟩
def p3 (r:Nat) : Spec := ⟨[X r-99,X r-12],[X r-1,98,11,X r-99,X r-12],[X r-1,98],2,11⟩
def p4 (r:Nat) : Spec := ⟨[X r-88,X r-23],[X r-1,87,22,X r-88,X r-23],[X r-1,87],2,22⟩
def p5 (r:Nat) : Spec := ⟨[X r-66,X r-45],[X r-1,65,44,X r-66,X r-45],[X r-1,65],2,44⟩
def p6 (r:Nat) : Spec := ⟨[X r-22,X r-89],[X r-1,21,88,X r-22,X r-89],[X r-1,21],2,88⟩
def p7 (r:Nat) : Spec := ⟨[66,X r-176],[X r-1,X r-67,175,66,X r-176],[X r-1,X r-67],3,175⟩
theorem rev_s0 (r:Nat) : paddedReverse (sz r) (0)=V r*0 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 0=0 by decide +kernel]
theorem rev_n1 (r:Nat) : paddedReverse (sz r) (X r-1)=X r-1-V r*0 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (1-1)=0 by decide +kernel]
theorem rev_n2 (r:Nat) : paddedReverse (sz r) (X r-2)=X r-1-V r*100 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (2-1)=100 by decide +kernel]
theorem rev_s1 (r:Nat) : paddedReverse (sz r) (1)=V r*100 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 1=100 by decide +kernel]
theorem rev_n11 (r:Nat) : paddedReverse (sz r) (X r-11)=X r-1-V r*10 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (11-1)=10 by decide +kernel]
theorem rev_s10 (r:Nat) : paddedReverse (sz r) (10)=V r*10 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 10=10 by decide +kernel]
theorem rev_n99 (r:Nat) : paddedReverse (sz r) (X r-99)=X r-1-V r*890 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (99-1)=890 by decide +kernel]
theorem rev_n12 (r:Nat) : paddedReverse (sz r) (X r-12)=X r-1-V r*110 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (12-1)=110 by decide +kernel]
theorem rev_s98 (r:Nat) : paddedReverse (sz r) (98)=V r*890 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 98=890 by decide +kernel]
theorem rev_s11 (r:Nat) : paddedReverse (sz r) (11)=V r*110 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 11=110 by decide +kernel]
theorem rev_n88 (r:Nat) : paddedReverse (sz r) (X r-88)=X r-1-V r*780 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (88-1)=780 by decide +kernel]
theorem rev_n23 (r:Nat) : paddedReverse (sz r) (X r-23)=X r-1-V r*220 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (23-1)=220 by decide +kernel]
theorem rev_s87 (r:Nat) : paddedReverse (sz r) (87)=V r*780 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 87=780 by decide +kernel]
theorem rev_s22 (r:Nat) : paddedReverse (sz r) (22)=V r*220 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 22=220 by decide +kernel]
theorem rev_n66 (r:Nat) : paddedReverse (sz r) (X r-66)=X r-1-V r*560 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (66-1)=560 by decide +kernel]
theorem rev_n45 (r:Nat) : paddedReverse (sz r) (X r-45)=X r-1-V r*440 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (45-1)=440 by decide +kernel]
theorem rev_s65 (r:Nat) : paddedReverse (sz r) (65)=V r*560 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 65=560 by decide +kernel]
theorem rev_s44 (r:Nat) : paddedReverse (sz r) (44)=V r*440 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 44=440 by decide +kernel]
theorem rev_n22 (r:Nat) : paddedReverse (sz r) (X r-22)=X r-1-V r*120 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (22-1)=120 by decide +kernel]
theorem rev_n89 (r:Nat) : paddedReverse (sz r) (X r-89)=X r-1-V r*880 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (89-1)=880 by decide +kernel]
theorem rev_s21 (r:Nat) : paddedReverse (sz r) (21)=V r*120 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 21=120 by decide +kernel]
theorem rev_s88 (r:Nat) : paddedReverse (sz r) (88)=V r*880 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 88=880 by decide +kernel]
theorem tr0_lo (r:Nat) :
    Trace (X r) 1 0 (p0 r).lo (revs r (p0 r).hi) (p1 r).lo 1 := by
  change Trace (X r) 1 0 [0,X r-1] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (X r-1)] [X r-1,X r-2] 1
  refine Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))
  all_goals simp only [rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr0_mid (r:Nat) :
    Trace (X r) 1 1 (p0 r).mid (revs r (p0 r).mid) (p1 r).mid 1 := by
  change Trace (X r) 1 1 [X r-1,X r-1,0,0,X r-1] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (0),paddedReverse (sz r) (0),paddedReverse (sz r) (X r-1),paddedReverse (sz r) (X r-1)] [X r-1,0,1,X r-1,X r-2] 1
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1)))))
  all_goals simp only [rev_n1 r,rev_s0 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr0_hi (r:Nat) :
    Trace (X r) 1 1 (p0 r).hi (revs r (p0 r).lo) (p1 r).hi 1 := by
  change Trace (X r) 1 1 [X r-1,X r-1] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (0)] [X r-1,0] 1
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))
  all_goals simp only [rev_n1 r,rev_s0 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr1_lo (r:Nat) :
    Trace (X r) 10 1 (p1 r).lo (revs r (p1 r).hi) (p2 r).lo 10 := by
  change Trace (X r) 10 1 [X r-1,X r-2] [paddedReverse (sz r) (0),paddedReverse (sz r) (X r-1)] [0,X r-11] 10
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10))
  all_goals simp only [rev_s0 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr1_mid (r:Nat) :
    Trace (X r) 10 10 (p1 r).mid (revs r (p1 r).mid) (p2 r).mid 10 := by
  change Trace (X r) 10 10 [X r-1,0,1,X r-1,X r-2] [paddedReverse (sz r) (X r-2),paddedReverse (sz r) (X r-1),paddedReverse (sz r) (1),paddedReverse (sz r) (0),paddedReverse (sz r) (X r-1)] [X r-1,X r-1,10,0,X r-11] 10
  refine Trace.cons (cnext:=9) ?_ (Trace.cons (cnext:=9) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10)))))
  all_goals simp only [rev_n2 r,rev_n1 r,rev_s1 r,rev_s0 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr1_hi (r:Nat) :
    Trace (X r) 10 10 (p1 r).hi (revs r (p1 r).lo) (p2 r).hi 9 := by
  change Trace (X r) 10 10 [X r-1,0] [paddedReverse (sz r) (X r-2),paddedReverse (sz r) (X r-1)] [X r-1,X r-1] 9
  refine Trace.cons (cnext:=9) ?_ (Trace.cons (cnext:=9) ?_ (Trace.nil 9))
  all_goals simp only [rev_n2 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr2_lo (r:Nat) :
    Trace (X r) 100 1 (p2 r).lo (revs r (p2 r).hi) (p3 r).lo 100 := by
  change Trace (X r) 100 1 [0,X r-11] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (X r-1)] [X r-99,X r-12] 100
  refine Trace.cons (cnext:=99) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr2_mid (r:Nat) :
    Trace (X r) 100 100 (p2 r).mid (revs r (p2 r).mid) (p3 r).mid 100 := by
  change Trace (X r) 100 100 [X r-1,X r-1,10,0,X r-11] [paddedReverse (sz r) (X r-11),paddedReverse (sz r) (0),paddedReverse (sz r) (10),paddedReverse (sz r) (X r-1),paddedReverse (sz r) (X r-1)] [X r-1,98,11,X r-99,X r-12] 100
  refine Trace.cons (cnext:=99) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=99) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100)))))
  all_goals simp only [rev_n11 r,rev_s0 r,rev_s10 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr2_hi (r:Nat) :
    Trace (X r) 100 100 (p2 r).hi (revs r (p2 r).lo) (p3 r).hi 1 := by
  change Trace (X r) 100 100 [X r-1,X r-1] [paddedReverse (sz r) (X r-11),paddedReverse (sz r) (0)] [X r-1,98] 1
  refine Trace.cons (cnext:=99) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))
  all_goals simp only [rev_n11 r,rev_s0 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr3_lo (r:Nat) :
    Trace (X r) 100 11 (p3 r).lo (revs r (p3 r).hi) (p4 r).lo 100 := by
  change Trace (X r) 100 11 [X r-99,X r-12] [paddedReverse (sz r) (98),paddedReverse (sz r) (X r-1)] [X r-88,X r-23] 100
  refine Trace.cons (cnext:=89) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rev_s98 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr3_mid (r:Nat) :
    Trace (X r) 100 100 (p3 r).mid (revs r (p3 r).mid) (p4 r).mid 100 := by
  change Trace (X r) 100 100 [X r-1,98,11,X r-99,X r-12] [paddedReverse (sz r) (X r-12),paddedReverse (sz r) (X r-99),paddedReverse (sz r) (11),paddedReverse (sz r) (98),paddedReverse (sz r) (X r-1)] [X r-1,87,22,X r-88,X r-23] 100
  refine Trace.cons (cnext:=89) ?_ (Trace.cons (cnext:=11) ?_ (Trace.cons (cnext:=11) ?_ (Trace.cons (cnext:=89) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100)))))
  all_goals simp only [rev_n12 r,rev_n99 r,rev_s11 r,rev_s98 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr3_hi (r:Nat) :
    Trace (X r) 100 100 (p3 r).hi (revs r (p3 r).lo) (p4 r).hi 11 := by
  change Trace (X r) 100 100 [X r-1,98] [paddedReverse (sz r) (X r-12),paddedReverse (sz r) (X r-99)] [X r-1,87] 11
  refine Trace.cons (cnext:=89) ?_ (Trace.cons (cnext:=11) ?_ (Trace.nil 11))
  all_goals simp only [rev_n12 r,rev_n99 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr4_lo (r:Nat) :
    Trace (X r) 100 22 (p4 r).lo (revs r (p4 r).hi) (p5 r).lo 100 := by
  change Trace (X r) 100 22 [X r-88,X r-23] [paddedReverse (sz r) (87),paddedReverse (sz r) (X r-1)] [X r-66,X r-45] 100
  refine Trace.cons (cnext:=78) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rev_s87 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr4_mid (r:Nat) :
    Trace (X r) 100 100 (p4 r).mid (revs r (p4 r).mid) (p5 r).mid 100 := by
  change Trace (X r) 100 100 [X r-1,87,22,X r-88,X r-23] [paddedReverse (sz r) (X r-23),paddedReverse (sz r) (X r-88),paddedReverse (sz r) (22),paddedReverse (sz r) (87),paddedReverse (sz r) (X r-1)] [X r-1,65,44,X r-66,X r-45] 100
  refine Trace.cons (cnext:=78) ?_ (Trace.cons (cnext:=22) ?_ (Trace.cons (cnext:=22) ?_ (Trace.cons (cnext:=78) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100)))))
  all_goals simp only [rev_n23 r,rev_n88 r,rev_s22 r,rev_s87 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr4_hi (r:Nat) :
    Trace (X r) 100 100 (p4 r).hi (revs r (p4 r).lo) (p5 r).hi 22 := by
  change Trace (X r) 100 100 [X r-1,87] [paddedReverse (sz r) (X r-23),paddedReverse (sz r) (X r-88)] [X r-1,65] 22
  refine Trace.cons (cnext:=78) ?_ (Trace.cons (cnext:=22) ?_ (Trace.nil 22))
  all_goals simp only [rev_n23 r,rev_n88 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr5_lo (r:Nat) :
    Trace (X r) 100 44 (p5 r).lo (revs r (p5 r).hi) (p6 r).lo 100 := by
  change Trace (X r) 100 44 [X r-66,X r-45] [paddedReverse (sz r) (65),paddedReverse (sz r) (X r-1)] [X r-22,X r-89] 100
  refine Trace.cons (cnext:=56) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rev_s65 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr5_mid (r:Nat) :
    Trace (X r) 100 100 (p5 r).mid (revs r (p5 r).mid) (p6 r).mid 100 := by
  change Trace (X r) 100 100 [X r-1,65,44,X r-66,X r-45] [paddedReverse (sz r) (X r-45),paddedReverse (sz r) (X r-66),paddedReverse (sz r) (44),paddedReverse (sz r) (65),paddedReverse (sz r) (X r-1)] [X r-1,21,88,X r-22,X r-89] 100
  refine Trace.cons (cnext:=56) ?_ (Trace.cons (cnext:=44) ?_ (Trace.cons (cnext:=44) ?_ (Trace.cons (cnext:=56) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100)))))
  all_goals simp only [rev_n45 r,rev_n66 r,rev_s44 r,rev_s65 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr5_hi (r:Nat) :
    Trace (X r) 100 100 (p5 r).hi (revs r (p5 r).lo) (p6 r).hi 44 := by
  change Trace (X r) 100 100 [X r-1,65] [paddedReverse (sz r) (X r-45),paddedReverse (sz r) (X r-66)] [X r-1,21] 44
  refine Trace.cons (cnext:=56) ?_ (Trace.cons (cnext:=44) ?_ (Trace.nil 44))
  all_goals simp only [rev_n45 r,rev_n66 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr6_lo (r:Nat) :
    Trace (X r) 100 88 (p6 r).lo (revs r (p6 r).hi) (p7 r).lo 100 := by
  change Trace (X r) 100 88 [X r-22,X r-89] [paddedReverse (sz r) (21),paddedReverse (sz r) (X r-1)] [66,X r-176] 100
  refine Trace.cons (cnext:=13) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rev_s21 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr6_mid (r:Nat) :
    Trace (X r) 100 100 (p6 r).mid (revs r (p6 r).mid) (p7 r).mid 100 := by
  change Trace (X r) 100 100 [X r-1,21,88,X r-22,X r-89] [paddedReverse (sz r) (X r-89),paddedReverse (sz r) (X r-22),paddedReverse (sz r) (88),paddedReverse (sz r) (21),paddedReverse (sz r) (X r-1)] [X r-1,X r-67,175,66,X r-176] 100
  refine Trace.cons (cnext:=12) ?_ (Trace.cons (cnext:=87) ?_ (Trace.cons (cnext:=88) ?_ (Trace.cons (cnext:=13) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100)))))
  all_goals simp only [rev_n89 r,rev_n22 r,rev_s88 r,rev_s21 r,rev_n1 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem tr6_hi (r:Nat) :
    Trace (X r) 100 100 (p6 r).hi (revs r (p6 r).lo) (p7 r).hi 87 := by
  change Trace (X r) 100 100 [X r-1,21] [paddedReverse (sz r) (X r-89),paddedReverse (sz r) (X r-22)] [X r-1,X r-67] 87
  refine Trace.cons (cnext:=12) ?_ (Trace.cons (cnext:=87) ?_ (Trace.nil 87))
  all_goals simp only [rev_n89 r,rev_n22 r]
  all_goals have hx:=x_eq r
  all_goals have hv:=v_pos r
  all_goals omega
theorem cells0 (r:Nat) : ∀ a∈(p0 r).lo++((p0 r).mid++(p0 r).hi),a<X r := by
  intro a ha
  simp [p0] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound0 (r n:Nat) : Bounded (word r (p0 r) n) :=
  word_bound _ _ _ (by change 0<10^0;decide) (cells0 r)
theorem cells1 (r:Nat) : ∀ a∈(p1 r).lo++((p1 r).mid++(p1 r).hi),a<X r := by
  intro a ha
  simp [p1] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound1 (r n:Nat) : Bounded (word r (p1 r) n) :=
  word_bound _ _ _ (by change 1<10^1;decide) (cells1 r)
theorem full1 (r n:Nat) : Full (word r (p1 r) n) :=
  word_full_cap _ _ _ (by change 0<1;decide) (by change 10^(1-1)≤1;decide) (by change 1<10^1;decide) (cells1 r)
theorem cells2 (r:Nat) : ∀ a∈(p2 r).lo++((p2 r).mid++(p2 r).hi),a<X r := by
  intro a ha
  simp [p2] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound2 (r n:Nat) : Bounded (word r (p2 r) n) :=
  word_bound _ _ _ (by change 10<10^2;decide) (cells2 r)
theorem full2 (r n:Nat) : Full (word r (p2 r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤10;decide) (by change 10<10^2;decide) (cells2 r)
theorem cells3 (r:Nat) : ∀ a∈(p3 r).lo++((p3 r).mid++(p3 r).hi),a<X r := by
  intro a ha
  simp [p3] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound3 (r n:Nat) : Bounded (word r (p3 r) n) :=
  word_bound _ _ _ (by change 11<10^2;decide) (cells3 r)
theorem full3 (r n:Nat) : Full (word r (p3 r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤11;decide) (by change 11<10^2;decide) (cells3 r)
theorem cells4 (r:Nat) : ∀ a∈(p4 r).lo++((p4 r).mid++(p4 r).hi),a<X r := by
  intro a ha
  simp [p4] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound4 (r n:Nat) : Bounded (word r (p4 r) n) :=
  word_bound _ _ _ (by change 22<10^2;decide) (cells4 r)
theorem full4 (r n:Nat) : Full (word r (p4 r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤22;decide) (by change 22<10^2;decide) (cells4 r)
theorem cells5 (r:Nat) : ∀ a∈(p5 r).lo++((p5 r).mid++(p5 r).hi),a<X r := by
  intro a ha
  simp [p5] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound5 (r n:Nat) : Bounded (word r (p5 r) n) :=
  word_bound _ _ _ (by change 44<10^2;decide) (cells5 r)
theorem full5 (r n:Nat) : Full (word r (p5 r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤44;decide) (by change 44<10^2;decide) (cells5 r)
theorem cells6 (r:Nat) : ∀ a∈(p6 r).lo++((p6 r).mid++(p6 r).hi),a<X r := by
  intro a ha
  simp [p6] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound6 (r n:Nat) : Bounded (word r (p6 r) n) :=
  word_bound _ _ _ (by change 88<10^2;decide) (cells6 r)
theorem full6 (r n:Nat) : Full (word r (p6 r) n) :=
  word_full_cap _ _ _ (by change 0<2;decide) (by change 10^(2-1)≤88;decide) (by change 88<10^2;decide) (cells6 r)
theorem cells7 (r:Nat) : ∀ a∈(p7 r).lo++((p7 r).mid++(p7 r).hi),a<X r := by
  intro a ha
  simp [p7] at ha
  have hx:=x_eq r
  have hv:=v_pos r
  omega
theorem bound7 (r n:Nat) : Bounded (word r (p7 r) n) :=
  word_bound _ _ _ (by change 175<10^3;decide) (cells7 r)
theorem full7 (r n:Nat) : Full (word r (p7 r) n) :=
  word_full_cap _ _ _ (by change 0<3;decide) (by change 10^(3-1)≤175;decide) (by change 175<10^3;decide) (cells7 r)
theorem full0 (r n : Nat) : Full (word r (p0 r) n) := by
  have hb:=vals_bound r n (p0 r) (cells0 r)
  let xs:List Nat:=(p0 r).lo++(reps (p0 r).mid n++[X r-1])
  have hvals : vals (p0 r) n=xs++[X r-1] := by
    simp [vals,xs,p0,List.append_assoc]
  have hxs : ∀ a∈xs,a<X r := by
    intro a ha
    apply hb
    rw [hvals]
    simp [ha]
  unfold word
  rw [hvals]
  change Full (uniform r (xs++[X r-1])++[])
  simp only [List.append_nil]
  apply uniform_full_append _ _ _ hxs
  · have hx:=x_pos r
    omega
  · have hx:=x_eq r
    have hj:=j_eq r
    have hv:=v_pos r
    omega


theorem step0 (r n:Nat) : step (num (word r (p0 r) n))=num (word r (p1 r) n) := by
  apply row_step r n (p0 r) (p1 r) 1 (by change 0<10^0;decide) (by change 1<10^1;decide) (bound0 _ _) (full0 _ _)
  · change Trace (X r) 1 (paddedReverse 0 0) (vals (p0 r) n) (revs r (vals (p0 r) n)) (vals (p1 r) n) 1
    rw [show paddedReverse 0 0=0 by decide +kernel]
    exact row_trace r n (p0 r) (p1 r) 0 1 1 (tr0_lo r) (tr0_mid r) (tr0_hi r)
  · change 0+1=1
    decide

theorem step1 (r n:Nat) : step (num (word r (p1 r) n))=num (word r (p2 r) n) := by
  apply row_step r n (p1 r) (p2 r) 9 (by change 1<10^1;decide) (by change 10<10^2;decide) (bound1 _ _) (full1 _ _)
  · change Trace (X r) 10 (paddedReverse 1 1) (vals (p1 r) n) (revs r (vals (p1 r) n)) (vals (p2 r) n) 9
    rw [show paddedReverse 1 1=1 by decide +kernel]
    exact row_trace r n (p1 r) (p2 r) 1 10 9 (tr1_lo r) (tr1_mid r) (tr1_hi r)
  · change 1+9=10
    decide

theorem step2 (r n:Nat) : step (num (word r (p2 r) n))=num (word r (p3 r) n) := by
  apply row_step r n (p2 r) (p3 r) 1 (by change 10<10^2;decide) (by change 11<10^2;decide) (bound2 _ _) (full2 _ _)
  · change Trace (X r) 100 (paddedReverse 2 10) (vals (p2 r) n) (revs r (vals (p2 r) n)) (vals (p3 r) n) 1
    rw [show paddedReverse 2 10=1 by decide +kernel]
    exact row_trace r n (p2 r) (p3 r) 1 100 1 (tr2_lo r) (tr2_mid r) (tr2_hi r)
  · change 10+1=11
    decide

theorem step3 (r n:Nat) : step (num (word r (p3 r) n))=num (word r (p4 r) n) := by
  apply row_step r n (p3 r) (p4 r) 11 (by change 11<10^2;decide) (by change 22<10^2;decide) (bound3 _ _) (full3 _ _)
  · change Trace (X r) 100 (paddedReverse 2 11) (vals (p3 r) n) (revs r (vals (p3 r) n)) (vals (p4 r) n) 11
    rw [show paddedReverse 2 11=11 by decide +kernel]
    exact row_trace r n (p3 r) (p4 r) 11 100 11 (tr3_lo r) (tr3_mid r) (tr3_hi r)
  · change 11+11=22
    decide

theorem step4 (r n:Nat) : step (num (word r (p4 r) n))=num (word r (p5 r) n) := by
  apply row_step r n (p4 r) (p5 r) 22 (by change 22<10^2;decide) (by change 44<10^2;decide) (bound4 _ _) (full4 _ _)
  · change Trace (X r) 100 (paddedReverse 2 22) (vals (p4 r) n) (revs r (vals (p4 r) n)) (vals (p5 r) n) 22
    rw [show paddedReverse 2 22=22 by decide +kernel]
    exact row_trace r n (p4 r) (p5 r) 22 100 22 (tr4_lo r) (tr4_mid r) (tr4_hi r)
  · change 22+22=44
    decide

theorem step5 (r n:Nat) : step (num (word r (p5 r) n))=num (word r (p6 r) n) := by
  apply row_step r n (p5 r) (p6 r) 44 (by change 44<10^2;decide) (by change 88<10^2;decide) (bound5 _ _) (full5 _ _)
  · change Trace (X r) 100 (paddedReverse 2 44) (vals (p5 r) n) (revs r (vals (p5 r) n)) (vals (p6 r) n) 44
    rw [show paddedReverse 2 44=44 by decide +kernel]
    exact row_trace r n (p5 r) (p6 r) 44 100 44 (tr5_lo r) (tr5_mid r) (tr5_hi r)
  · change 44+44=88
    decide

theorem step6 (r n:Nat) : step (num (word r (p6 r) n))=num (word r (p7 r) n) := by
  apply row_step r n (p6 r) (p7 r) 87 (by change 88<10^2;decide) (by change 175<10^3;decide) (bound6 _ _) (full6 _ _)
  · change Trace (X r) 100 (paddedReverse 2 88) (vals (p6 r) n) (revs r (vals (p6 r) n)) (vals (p7 r) n) 87
    rw [show paddedReverse 2 88=88 by decide +kernel]
    exact row_trace r n (p6 r) (p7 r) 88 100 87 (tr6_lo r) (tr6_mid r) (tr6_hi r)
  · change 88+87=175
    decide
theorem mod0 (r n : Nat) : num (word r (p0 r) n)%100=0 := by
  rw [word_mod100 _ _ _ (0) _ (by rfl)]
theorem mod1 (r n : Nat) : num (word r (p1 r) n)%100=99 := by
  rw [word_mod100 _ _ _ (X r-1) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide
theorem mod2 (r n : Nat) : num (word r (p2 r) n)%100=0 := by
  rw [word_mod100 _ _ _ (0) _ (by rfl)]
theorem mod3 (r n : Nat) : num (word r (p3 r) n)%100=1 := by
  rw [word_mod100 _ _ _ (X r-99) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide
theorem mod4 (r n : Nat) : num (word r (p4 r) n)%100=12 := by
  rw [word_mod100 _ _ _ (X r-88) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide
theorem mod5 (r n : Nat) : num (word r (p5 r) n)%100=34 := by
  rw [word_mod100 _ _ _ (X r-66) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide
theorem mod6 (r n : Nat) : num (word r (p6 r) n)%100=78 := by
  rw [word_mod100 _ _ _ (X r-22) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide
theorem mod7 (r n : Nat) : num (word r (p7 r) n)%100=66 := by
  rw [word_mod100 _ _ _ (66) _ (by rfl)]
theorem safe0 (r n:Nat) : ¬Palindrome (num (word r (p0 r) n)) := by
  intro hp
  have he : step (num (word r (p0 r) n))=
      num (word r (p0 r) n)+num (word r (p0 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step0] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (p1 r) n)%100=(num (word r (p0 r) n)+num (word r (p0 r) n))%100 at hm
  rw [Nat.add_mod,mod0,mod1] at hm
  omega
theorem safe1 (r n:Nat) : ¬Palindrome (num (word r (p1 r) n)) := by
  intro hp
  have he : step (num (word r (p1 r) n))=
      num (word r (p1 r) n)+num (word r (p1 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step1] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (p2 r) n)%100=(num (word r (p1 r) n)+num (word r (p1 r) n))%100 at hm
  rw [Nat.add_mod,mod1,mod2] at hm
  omega
theorem safe2 (r n:Nat) : ¬Palindrome (num (word r (p2 r) n)) := by
  intro hp
  have he : step (num (word r (p2 r) n))=
      num (word r (p2 r) n)+num (word r (p2 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step2] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (p3 r) n)%100=(num (word r (p2 r) n)+num (word r (p2 r) n))%100 at hm
  rw [Nat.add_mod,mod2,mod3] at hm
  omega
theorem safe3 (r n:Nat) : ¬Palindrome (num (word r (p3 r) n)) := by
  intro hp
  have he : step (num (word r (p3 r) n))=
      num (word r (p3 r) n)+num (word r (p3 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step3] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (p4 r) n)%100=(num (word r (p3 r) n)+num (word r (p3 r) n))%100 at hm
  rw [Nat.add_mod,mod3,mod4] at hm
  omega
theorem safe4 (r n:Nat) : ¬Palindrome (num (word r (p4 r) n)) := by
  intro hp
  have he : step (num (word r (p4 r) n))=
      num (word r (p4 r) n)+num (word r (p4 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step4] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (p5 r) n)%100=(num (word r (p4 r) n)+num (word r (p4 r) n))%100 at hm
  rw [Nat.add_mod,mod4,mod5] at hm
  omega
theorem safe5 (r n:Nat) : ¬Palindrome (num (word r (p5 r) n)) := by
  intro hp
  have he : step (num (word r (p5 r) n))=
      num (word r (p5 r) n)+num (word r (p5 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step5] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (p6 r) n)%100=(num (word r (p5 r) n)+num (word r (p5 r) n))%100 at hm
  rw [Nat.add_mod,mod5,mod6] at hm
  omega
theorem safe6 (r n:Nat) : ¬Palindrome (num (word r (p6 r) n)) := by
  intro hp
  have he : step (num (word r (p6 r) n))=
      num (word r (p6 r) n)+num (word r (p6 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step6] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (p7 r) n)%100=(num (word r (p6 r) n)+num (word r (p6 r) n))%100 at hm
  rw [Nat.add_mod,mod6,mod7] at hm
  omega
theorem safe7 (r n : Nat) : ¬Palindrome (num (word r (p7 r) n)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound7 r n) (full7 r n)] at hp
  have h:=congrArg (fun z:Nat=>z%100) hp
  change backwards (word r (p7 r) n)%100=num (word r (p7 r) n)%100 at h
  rw [mod7,word_back _ _ _ (by change 175<10^3;decide)] at h
  change (paddedReverse 3 175+1000*ev (X r) (revs r (vals (p7 r) n)))%100=66 at h
  rw [show paddedReverse 3 175=571 by decide +kernel,Nat.add_mod,Nat.mul_mod] at h
  simp at h


#print axioms step6
#print axioms safe7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def stockVal (r:Nat) (b:Bool) : Nat := if b then V r-1 else 0
abbrev Slice := Bool×Nat
def pack (r:Nat) (xs:List Slice) : List Nat :=
  xs.map fun (b,c)=>1000*stockVal r b+c
def splitSlices (r:Nat) : List Slice → List Block
  | []=>[]
  | (b,c)::xs=>(3,c)::(r,stockVal r b)::splitSlices r xs
def oldSlices : List Slice := [(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933)]
def newSlices : List Slice := [(false,66),(true,829),(true,999),(false,939),(false,370),(false,66),(true,824),(true,999),(true,932),(false,175),(true,60),(true,829),(true,999),(false,939),(false,170),(false,66),(true,824),(true,999),(true,932),(false,175),(true,60),(true,829),(true,999),(true,939),(false,170),(false,66),(true,824),(true,999),(true,932),(false,175),(false,60),(true,829),(true,999),(true,433),(false,775),(false,66),(true,924),(true,999),(true,933),(false,175),(false,566),(true,224),(true,999),(false,433),(false,775),(false,66),(true,924),(true,999),(true,933),(false,175),(true,566),(true,224),(true,999),(false,433),(false,775),(false,66),(true,924),(true,999),(true,933),(false,175),(true,564),(true,224),(true,999),(true,433)]
def oldSplit (r:Nat) := splitSlices r oldSlices++[(3,175)]
def newSplit (r:Nat) := splitSlices r newSlices++[(3,175)]
def newWord (r:Nat) := uniform r (pack r newSlices)++cap 3 175

theorem stock_bound (r:Nat) (b:Bool) : stockVal r b<10^r := by
  have h:=v_pos r
  cases b <;> simp [stockVal,V] at * <;> omega
theorem stock_rev (r:Nat) (b:Bool) : paddedReverse r (stockVal r b)=stockVal r b := by
  cases b with
  | false => simp [stockVal,reverse_zero]
  | true =>
    have h:=reverse_complement r 0 (Nat.pow_pos (by decide))
    change paddedReverse r (10^r-1-0)+paddedReverse r 0+1=10^r at h
    rw [Nat.sub_zero,reverse_zero] at h
    change paddedReverse r (10^r-1)=10^r-1
    have hv:=Nat.pow_pos (n:=r) (show 0<10 by decide)
    omega

theorem split_width (r:Nat) (xs:List Slice) :
    width (splitSlices r xs)=width (uniform r (pack r xs)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    obtain ⟨b,c⟩:=x
    change 3+(r+width (splitSlices r xs))=sz r+width (uniform r (pack r xs))
    rw [ih]
    unfold sz
    omega

theorem split_num (r:Nat) (xs:List Slice) :
    num (splitSlices r xs)=num (uniform r (pack r xs)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    obtain ⟨b,c⟩:=x
    change c+10^3*(stockVal r b+10^r*num (splitSlices r xs))=
      (1000*stockVal r b+c)+X r*num (uniform r (pack r xs))
    rw [ih,x_eq]
    change c+1000*(stockVal r b+V r*num (uniform r (pack r xs)))=_
    simp only [Nat.mul_add]
    ac_rfl

theorem split_num_cap (r:Nat) (xs:List Slice) :
    num (splitSlices r xs++[(3,175)])=num (uniform r (pack r xs)++cap 3 175) := by
  rw [num_append,num_append,split_num,scale_eq,scale_eq,split_width]
  rfl
theorem split_width_cap (r:Nat) (xs:List Slice) :
    width (splitSlices r xs++[(3,175)])=width (uniform r (pack r xs)++cap 3 175) := by
  rw [width_append,width_append,split_width]
  rfl

theorem stock_shell_pair (r:Nat) (a b a' b':Bool) (xs ys:List Block)
    (h:stockVal r a+stockVal r b=stockVal r a'+stockVal r b') (hs:Same xs ys) :
    Same (shell r (stockVal r a) (stockVal r b) xs)
         (shell r (stockVal r a') (stockVal r b') ys) := by
  apply shell_same _ _ _ _ _ _ _ (stock_bound r a) (stock_bound r b) (stock_bound r a') (stock_bound r b')
  · simpa only [stock_rev] using h
  · simpa only [stock_rev,Nat.add_comm] using h
  · exact hs

theorem pack_true (r c:Nat) (hc:c<1000) : 1000*stockVal r true+c=X r-(1000-c) := by
  have hx:=x_eq r
  have hv:=v_pos r
  change 1000*(V r-1)+c=_
  rw [Nat.mul_sub,Nat.mul_one]
  omega
theorem pack_false (r c:Nat) : 1000*stockVal r false+c=c := by simp [stockVal]

theorem pack_old (r:Nat) : pack r oldSlices=vals (p7 r) 12 := by
  change [1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933] = [66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67,175,66,X r-176,X r-1,X r-67]
  simp only [pack_false,pack_true _ _ (by decide : 999<1000),
    pack_true _ _ (by decide : 933<1000),pack_true _ _ (by decide : 824<1000)]
theorem split_same (r:Nat) : Same (oldSplit r) (newSplit r) := by
  have h0:Same [(3,999)] [(3,999)] := same_single 3 999 (by decide)
  have h1:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h0
  have h2:=shell_same 3 824 933 829 433 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h1
  have h3:=stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h2
  have h4:=shell_same 3 66 175 60 775 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h3
  have h5:=stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h4
  have h6:=shell_same 3 175 66 175 66 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h5
  have h7:=stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h6
  have h8:Same [(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824)] [(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924)] := shell_same 3 933 824 932 924 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h7
  have h9:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h8
  have h10:=shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h9
  have h11:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h10
  have h12:=shell_same 3 824 933 824 933 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h11
  have h13:=stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h12
  have h14:=shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h13
  have h15:=stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h14
  have h16:Same [(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66)] [(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566)] := shell_same 3 175 66 170 566 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h15
  have h17:=stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h16
  have h18:=shell_same 3 933 824 939 224 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h17
  have h19:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h18
  have h20:=shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h19
  have h21:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h20
  have h22:=shell_same 3 824 933 829 433 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h21
  have h23:=stock_shell_pair r false true true false _ _ (by simp [stockVal,Nat.add_comm]) h22
  have h24:Same [(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175)] [(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r true),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r false),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775)] := shell_same 3 66 175 60 775 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h23
  have h25:=stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h24
  have h26:=shell_same 3 175 66 175 66 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h25
  have h27:=stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h26
  have h28:=shell_same 3 933 824 932 924 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h27
  have h29:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h28
  have h30:=shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h29
  have h31:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h30
  have h32:Same [(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933)] [(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r true),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r false),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933)] := shell_same 3 824 933 824 933 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h31
  have h33:=stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h32
  have h34:=shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h33
  have h35:=stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h34
  have h36:=shell_same 3 175 66 170 566 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h35
  have h37:=stock_shell_pair r true false false true _ _ (by simp [stockVal,Nat.add_comm]) h36
  have h38:=shell_same 3 933 824 939 224 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h37
  have h39:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h38
  have h40:Same [(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999)] [(3,999),(r,stockVal r true),(3,939),(r,stockVal r false),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r true),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r false),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r true),(3,224),(r,stockVal r true),(3,999)] := shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h39
  have h41:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h40
  have h42:=shell_same 3 824 933 829 433 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h41
  have h43:=stock_shell_pair r false true true false _ _ (by simp [stockVal,Nat.add_comm]) h42
  have h44:=shell_same 3 66 175 60 775 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h43
  have h45:=stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h44
  have h46:=shell_same 3 175 66 175 66 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h45
  have h47:=stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h46
  have h48:Same [(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824)] [(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r false),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r true),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r false),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r true),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924)] := shell_same 3 933 824 932 924 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h47
  have h49:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h48
  have h50:=shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h49
  have h51:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h50
  have h52:=shell_same 3 824 933 824 933 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h51
  have h53:=stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h52
  have h54:=shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h53
  have h55:=stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h54
  have h56:Same [(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66)] [(3,370),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r false),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r true),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r false),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r true),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,564)] := shell_same 3 175 66 370 564 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h55
  have h57:=stock_shell_pair r true false false true _ _ (by simp [stockVal,Nat.add_comm]) h56
  have h58:=shell_same 3 933 824 939 224 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h57
  have h59:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h58
  have h60:=shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h59
  have h61:=stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h60
  have h62:=shell_same 3 824 933 829 433 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h61
  have h63:=stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h62
  have h64:Same [(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175)] [(3,66),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r false),(3,370),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r false),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r true),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r false),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r true),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,564),(r,stockVal r true),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,175)] := shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h63
  change Same [(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175)] [(3,66),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r false),(3,370),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r false),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,939),(r,stockVal r true),(3,170),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,60),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r false),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,566),(r,stockVal r true),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,775),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,564),(r,stockVal r true),(3,224),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,175)]
  exact h64
set_option maxHeartbeats 500000

theorem old_num (r:Nat) : num (oldSplit r)=num (word r (p7 r) 12) := by
  unfold oldSplit
  rw [split_num_cap,pack_old]
  rfl
theorem old_width (r:Nat) : width (oldSplit r)=width (word r (p7 r) 12) := by
  unfold oldSplit
  rw [split_width_cap,pack_old]
  rfl

theorem old_full (r:Nat) : Full (oldSplit r) := by
  unfold Full
  rw [old_num,old_width]
  exact full7 r 12

theorem new_num (r:Nat) : num (newSplit r)=num (newWord r) := split_num_cap _ _
theorem new_width (r:Nat) : width (newSplit r)=width (newWord r) := split_width_cap _ _

theorem pack_bound (r:Nat) (xs:List Slice) (h:∀ z∈xs,z.2<1000) :
    ∀ x∈pack r xs,x<X r := by
  intro x hx
  simp only [pack,List.mem_map] at hx
  obtain ⟨⟨b,c⟩,hm,he⟩:=hx
  subst x
  have hc:=h (b,c) hm
  have hv:=v_pos r
  have hm:=x_eq r
  cases b
  · change 1000*stockVal r false+c<X r
    rw [pack_false]
    omega
  · change 1000*stockVal r true+c<X r
    rw [pack_true _ _ hc]
    omega

theorem new_caps : ∀ z∈newSlices,z.2<1000 := by
  have h:newSlices.all (fun z=>decide (z.2<1000))=true := by decide +kernel
  intro z hz
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)

theorem newWord_full (r:Nat) : Full (newWord r) :=
  full_append _ _ (uniform_bound _ _ (pack_bound r newSlices new_caps))
     (full_single 3 175 (by decide) (by decide) (by decide))
theorem newWord_bound (r:Nat) : Bounded (newWord r) :=
  bound_append _ _ (uniform_bound _ _ (pack_bound r newSlices new_caps)) (cap_bound 3 175 (by decide))
theorem new_full (r:Nat) : Full (newSplit r) := by
  unfold Full
  rw [new_num,new_width]
  exact newWord_full r

theorem shared_step (r:Nat) :
    step (num (newWord r))=step (num (word r (p7 r) 12)) := by
  rw [←new_num,←old_num,step,step,actual_reverse _ (split_same r).rightBound (new_full _),
    actual_reverse _ (split_same r).leftBound (old_full _)]
  exact (split_same r).sum_eq.symm

theorem nonpal_by_mod (w:List Block) (hb:Bounded w) (hf:Full w)
    (hm:num w%100=66) (hr:backwards w%100=71) : ¬Palindrome (num w) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ hb hf] at hp
  have hh:=congrArg (fun z:Nat=>z%100) hp
  change backwards w%100=num w%100 at hh
  rw [hr,hm] at hh
  contradiction

theorem safe_new (r:Nat) : ¬Palindrome (num (newWord r)) := by
  have hm:num (newWord r)%100=66 := by
    have h:newWord r=(sz r,66)::(uniform r (pack r newSlices.tail)++cap 3 175) := rfl
    rw [h,num_mod100_cons]
  have hr:backwards (newWord r)%100=71 := by
    unfold newWord
    rw [back_append,cap_back _ _ (by decide : 175<10^3),cap_scale]
    rw [show paddedReverse 3 175=571 by decide +kernel,Nat.add_mod,Nat.mul_mod]
    simp
  exact nonpal_by_mod (newWord r) (newWord_bound r) (newWord_full r) hm hr

def evenSum : List Nat → Nat
  | []=>0
  | [a]=>a
  | a::_::xs=>a+evenSum xs
def oddSum : List Nat → Nat
  | []=>0
  | [_]=>0
  | _::b::xs=>b+oddSum xs

theorem eval_cong (r:Nat) (xs:List Nat) :
    Cong (M2 r) (ev (X r) xs) (evenSum xs+X r*oddSum xs) := by
  match xs with
  | []=>exact cg_refl _ _
  | [a]=>simp [ev,evenSum,oddSum];exact cg_refl _ _
  | a::b::xs=>
    have ih:=eval_cong r xs
    have hc:=cg_mul (cg_x2 r) ih
    have h:=cg_add (cg_refl (M2 r) (a+X r*b)) hc
    have he:ev (X r) (a::b::xs)=(a+X r*b)+X r^2*ev (X r) xs := by
      simp only [ev,Nat.mul_add,Nat.pow_two]
      ac_rfl
    rw [←he,Nat.one_mul] at h
    change Cong (M2 r) _ ((a+evenSum xs)+X r*(b+oddSum xs))
    have he':a+X r*b+(evenSum xs+X r*oddSum xs)=(a+evenSum xs)+X r*(b+oddSum xs) := by
      simp only [Nat.mul_add]
      ac_rfl
    rwa [he'] at h
termination_by xs.length

theorem newWord_eval (r:Nat) : num (newWord r)=ev (X r) (pack r newSlices++[175]) := by
  rw [newWord,num_append,uniform_num,uniform_scale,cap_num _ _ (by decide),ev_append]
  simp [ev]

theorem even_sum (r:Nat) : evenSum (pack r newSlices++[175])=23*X r-16 := by
  have hx:=x_eq r
  have hv:=v_pos r
  have he:1000*stockVal r true=X r-1000 := by
    change 1000*(V r-1)=_
    rw [Nat.mul_sub,Nat.mul_one,hx]
  simp only [pack,newSlices,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    pack_false,he,evenSum]
  omega

theorem odd_sum (r:Nat) : oddSum (pack r newSlices++[175])=16*X r-23 := by
  have hx:=x_eq r
  have hv:=v_pos r
  have he:1000*stockVal r true=X r-1000 := by
    change 1000*(V r-1)=_
    rw [Nat.mul_sub,Nat.mul_one,hx]
  simp only [pack,newSlices,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    pack_false,he,oddSum]
  omega

theorem rank_divides (r:Nat) : M2 r∣num (newWord r) := by
  rw [newWord_eval]
  have h:=eval_cong r (pack r newSlices++[175])
  rw [even_sum,odd_sum] at h
  have he:23*X r-16+X r*(16*X r-23)=16*M2 r := by
    unfold M2
    rw [Nat.mul_sub,Nat.mul_sub,Nat.pow_two]
    have hx:=x_large r
    have hm: X r*(16*X r)=16*(X r*X r) := by ac_rfl
    rw [hm,Nat.mul_comm (X r) 23]
    have hp:=Nat.mul_le_mul_left (16*X r) (show 1≤X r by omega)
    have hq:=Nat.mul_le_mul_left (X r) (show 23≤16*X r by omega)
    rw [Nat.mul_one] at hp
    have hh: 16*X r*X r=16*(X r*X r) := by ac_rfl
    rw [hh] at hp
    have hh':X r*(16*X r)=16*(X r*X r) := by ac_rfl
    rw [hh',Nat.mul_comm (X r) 23] at hq
    omega
  rw [he] at h
  exact cg_dvd (cg_trans h ⟨0,16,by simp⟩)

theorem width_gain_elastic (r:Nat) :
    width (newWord r)=width (word r (p0 r) 12)+3 := by
  rw [←new_width,←(split_same r).width_eq,old_width,word_width,word_width]
  simp [vals,reps_len,p0,p7]

theorem rooted_component_elastic (r:Nat) :
    SafeComponent.Connected step Palindrome (num (word r (p0 r) 12)) (num (newWord r)) := by
  have h0:SafeComponent.Connected step Palindrome
      (num (word r (p0 r) 12)) (num (word r (p0 r) 12)):=.refl
  have h1:=h0.forward (safe0 r 12)
  rw [step0] at h1
  have h2:=h1.forward (safe1 r 12)
  rw [step1] at h2
  have h3:=h2.forward (safe2 r 12)
  rw [step2] at h3
  have h4:=h3.forward (safe3 r 12)
  rw [step3] at h4
  have h5:=h4.forward (safe4 r 12)
  rw [step4] at h5
  have h6:=h5.forward (safe5 r 12)
  rw [step5] at h6
  have h7:=h6.forward (safe6 r 12)
  rw [step6] at h7
  have h8:=h7.forward (safe7 r 12)
  rw [←shared_step] at h8
  exact h8.backward (safe_new r)

#print axioms shared_step
#print axioms rank_divides
#print axioms width_gain_elastic
#print axioms rooted_component_elastic

end Fusion196.CorridorRankRepick.Elastic