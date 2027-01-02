import DerivativeAmplitudeReset
import P196.Foundations.SafeComponent

namespace Fusion196.CorridorRankRepick
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Decimal block size is r+3. All actual words use this fixed width,
except for the explicitly specified leading cap. -/
def sz (r : Nat) := r+3
def V (r : Nat) := 10^r
def X (r : Nat) := 10^(sz r)
def J (r : Nat) := 10^(r+2)

theorem x_eq (r : Nat) : X r=1000*V r := by
  simp [X,sz,V,Nat.pow_add,Nat.mul_comm]
theorem j_eq (r : Nat) : J r=100*V r := by
  simp [J,V,Nat.pow_add,Nat.mul_comm]
theorem v_pos (r : Nat) : 0<V r := Nat.pow_pos (by decide)
theorem x_pos (r : Nat) : 0<X r := Nat.pow_pos (by decide)
theorem x_large (r : Nat) : 1000≤X r := by
  have h:=v_pos r
  rw [x_eq]
  omega

def ev (x : Nat) : List Nat → Nat
  | [] => 0
  | a::as => a+x*ev x as
def reps (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => xs++reps xs n
def uniform (r : Nat) (xs : List Nat) : List Block :=
  xs.map fun a => (sz r,a)
def revs (r : Nat) (xs : List Nat) : List Nat :=
  xs.reverse.map (paddedReverse (sz r))

theorem ev_append (x : Nat) (xs ys : List Nat) :
    ev x (xs++ys)=ev x xs+x^xs.length*ev x ys := by
  induction xs with
  | nil => simp [ev]
  | cons a xs ih =>
    simp only [List.cons_append,ev,ih,List.length_cons,Nat.pow_succ,Nat.mul_add]
    ac_rfl

theorem reps_comm (xs : List Nat) (n : Nat) :
    reps xs n++xs=xs++reps xs n := by
  induction n with
  | zero => simp [reps]
  | succ n ih => simp [reps,List.append_assoc,ih]

theorem reps_len (xs : List Nat) (n : Nat) :
    (reps xs n).length=xs.length*n := by
  induction n with
  | zero => simp [reps]
  | succ n ih => simp [reps,ih,Nat.mul_succ,Nat.add_comm]

theorem reps_add (xs : List Nat) (m n : Nat) :
    reps xs (m+n)=reps xs m++reps xs n := by
  induction m with
  | zero => simp [reps]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp [reps,ih,List.append_assoc]

theorem revs_append (r : Nat) (xs ys : List Nat) :
    revs r (xs++ys)=revs r ys++revs r xs := by
  simp [revs,List.reverse_append,List.map_append]

theorem revs_reps (r : Nat) (xs : List Nat) (n : Nat) :
    revs r (reps xs n)=reps (revs r xs) n := by
  induction n with
  | zero => simp [revs,reps]
  | succ n ih =>
    rw [reps,revs_append,ih,reps,reps_comm]

theorem revs_len (r : Nat) (xs : List Nat) : (revs r xs).length=xs.length := by
  simp [revs]

theorem uniform_width (r : Nat) (xs : List Nat) :
    width (uniform r xs)=sz r*xs.length := by
  induction xs with
  | nil => simp [uniform,width]
  | cons a xs ih =>
    change sz r+width (uniform r xs)=sz r*(xs.length+1)
    rw [ih,Nat.mul_add,Nat.mul_one]
    omega

theorem uniform_scale (r : Nat) (xs : List Nat) :
    scale (uniform r xs)=X r^xs.length := by
  rw [scale_eq,uniform_width,Nat.pow_mul]
  rfl

theorem uniform_num (r : Nat) (xs : List Nat) :
    num (uniform r xs)=ev (X r) xs := by
  induction xs with
  | nil => simp [uniform,num,ev]
  | cons a xs ih =>
    change a+X r*num (uniform r xs)=a+X r*ev (X r) xs
    rw [ih]

theorem uniform_back (r : Nat) (xs : List Nat) :
    backwards (uniform r xs)=ev (X r) (revs r xs) := by
  induction xs with
  | nil => simp [uniform,backwards,ev,revs]
  | cons a xs ih =>
    change backwards (uniform r xs)+scale (uniform r xs)*paddedReverse (sz r) a=_
    rw [ih,uniform_scale]
    simp [revs,List.reverse_cons,List.map_append,ev_append,ev]

theorem uniform_bound (r : Nat) (xs : List Nat)
    (h:∀ a∈xs,a<X r) : Bounded (uniform r xs) := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    exact ⟨h a (by simp),ih (fun x hx=>h x (by simp [hx]))⟩

theorem uniform_full_append (r : Nat) (xs : List Nat) (a : Nat)
    (h:∀ x∈xs,x<X r) (ha:a<X r) (ht:J r≤a) :
    Full (uniform r (xs++[a])) := by
  unfold uniform
  rw [List.map_append]
  exact full_append _ _ (uniform_bound r xs h)
    (full_single (sz r) a (by unfold sz;omega)
      (by change 10^(sz r-1)≤a;simpa [sz,J] using ht) ha)

theorem rev_small (r a : Nat) (ha:a<1000) :
    paddedReverse (sz r) a=V r*paddedReverse 3 a := by
  rw [sz,show r+3=3+r by omega,reverse_high_zeros 3 r a ha]
  rfl

theorem rev_neg (r a : Nat) (ha:0<a) (hb:a≤1000) :
    paddedReverse (sz r) (X r-a)=X r-1-V r*paddedReverse 3 (a-1) := by
  have hx:=x_large r
  have h:=reverse_complement (sz r) (a-1) (by change a-1<X r;omega)
  change paddedReverse (sz r) (X r-1-(a-1))+paddedReverse (sz r) (a-1)+1=X r at h
  rw [show X r-1-(a-1)=X r-a by omega,rev_small r (a-1) (by omega)] at h
  omega

theorem rev_high (r a : Nat) (ha:a<10) :
    paddedReverse (sz r) (a*J r)=paddedReverse 1 a := by
  have h:=reverse_blocks (r+2) 1 0 a (Nat.pow_pos (by decide)) ha
  simpa [sz,J,Nat.add_assoc,Nat.mul_comm,reverse_zero] using h

/-- Carry certificate on low-first, equal-width blocks. The second list
is the reversed digit values, already aligned by the leading cap. -/
inductive Trace (x t : Nat) : Nat → List Nat → List Nat → List Nat → Nat → Prop where
  | nil (c : Nat) : Trace x t c [] [] [] c
  | cons {a b z cin cnext cout : Nat} {xs ys zs : List Nat} :
      a+t*b+cin=z+x*cnext → Trace x t cnext xs ys zs cout →
      Trace x t cin (a::xs) (b::ys) (z::zs) cout

theorem trace_append {x t cin cm co : Nat} {xs ys zs xs' ys' zs' : List Nat}
    (h : Trace x t cin xs ys zs cm) (h' : Trace x t cm xs' ys' zs' co) :
    Trace x t cin (xs++xs') (ys++ys') (zs++zs') co := by
  induction h with
  | nil => exact h'
  | cons he hh ih => exact .cons he (ih h')

theorem trace_reps {x t c : Nat} {xs ys zs : List Nat}
    (h : Trace x t c xs ys zs c) (n : Nat) :
    Trace x t c (reps xs n) (reps ys n) (reps zs n) c := by
  induction n with
  | zero => exact .nil c
  | succ n ih => exact trace_append h ih

theorem trace_len {x t ci co : Nat} {xs ys zs : List Nat}
    (h:Trace x t ci xs ys zs co) : xs.length=zs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem trace_ev {x t ci co : Nat} {xs ys zs : List Nat}
    (h:Trace x t ci xs ys zs co) :
    ev x xs+t*ev x ys+ci=ev x zs+x^xs.length*co := by
  induction h with
  | nil => simp [ev]
  | @cons a b z cin cnext cout xs ys zs he ht ih =>
    calc
      ev x (a::xs)+t*ev x (b::ys)+cin=
          (a+t*b+cin)+x*(ev x xs+t*ev x ys) := by
        simp only [ev,Nat.mul_add]
        ac_rfl
      _=z+x*(ev x xs+t*ev x ys+cnext) := by
        rw [he]
        simp only [Nat.mul_add]
        ac_rfl
      _=ev x (z::zs)+x^(a::xs).length*cout := by
        rw [ih]
        simp only [ev,List.length_cons,Nat.pow_succ,Nat.mul_add]
        ac_rfl

structure Spec where
  lo : List Nat
  mid : List Nat
  hi : List Nat
  d : Nat
  a : Nat

def vals (p : Spec) (n : Nat) := p.lo++(reps p.mid n++p.hi)
def cap (d a : Nat) : List Block := if d=0 then [] else [(d,a)]
def word (r : Nat) (p : Spec) (n : Nat) :=
  uniform r (vals p n)++cap p.d p.a

theorem cap_num (d a : Nat) (h:a<10^d) : num (cap d a)=a := by
  cases d with
  | zero =>
    have ha : a=0 := by simpa using h
    subst a
    rfl
  | succ d => simp [cap,num]
theorem cap_back (d a : Nat) (h:a<10^d) :
    backwards (cap d a)=paddedReverse d a := by
  cases d with
  | zero =>
    have ha : a=0 := by simpa using h
    subst a
    decide +kernel
  | succ d => simp [cap,backwards,scale]
theorem cap_scale (d a : Nat) : scale (cap d a)=10^d := by
  cases d <;> simp [cap,scale]

theorem vals_revs (r : Nat) (p : Spec) (n : Nat) :
    revs r (vals p n)=revs r p.hi++(reps (revs r p.mid) n++revs r p.lo) := by
  simp [vals,revs_append,revs_reps,List.append_assoc]

theorem row_trace (r n : Nat) (p p' : Spec) (ci cm co : Nat)
    (hp:Trace (X r) (10^p.d) ci p.lo (revs r p.hi) p'.lo cm)
    (hm:Trace (X r) (10^p.d) cm p.mid (revs r p.mid) p'.mid cm)
    (hh:Trace (X r) (10^p.d) cm p.hi (revs r p.lo) p'.hi co) :
    Trace (X r) (10^p.d) ci (vals p n) (revs r (vals p n)) (vals p' n) co := by
  rw [vals_revs]
  exact trace_append hp (trace_append (trace_reps hm n) hh)

theorem word_num (r n : Nat) (p : Spec) (ha:p.a<10^p.d) :
    num (word r p n)=ev (X r) (vals p n)+(X r)^(vals p n).length*p.a := by
  simp [word,num_append,uniform_num,uniform_scale,cap_num _ _ ha]

theorem word_back (r n : Nat) (p : Spec) (ha:p.a<10^p.d) :
    backwards (word r p n)=paddedReverse p.d p.a+10^p.d*ev (X r) (revs r (vals p n)) := by
  simp [word,back_append,uniform_back,cap_back _ _ ha,cap_scale]

theorem row_step (r n : Nat) (p p' : Spec) (co : Nat)
    (ha:p.a<10^p.d) (ha':p'.a<10^p'.d)
    (hb:Bounded (word r p n)) (hf:Full (word r p n))
    (ht:Trace (X r) (10^p.d) (paddedReverse p.d p.a)
      (vals p n) (revs r (vals p n)) (vals p' n) co)
    (hc:p.a+co=p'.a) : step (num (word r p n))=num (word r p' n) := by
  rw [step,actual_reverse _ hb hf,word_num _ _ _ ha,word_back _ _ _ ha,
    word_num _ _ _ ha']
  have he:=trace_ev ht
  have hl:=trace_len ht
  rw [←hl,←hc,Nat.mul_add]
  omega


theorem rs0 (r : Nat) : paddedReverse (sz r) 0=V r*0 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 0=0 by decide +kernel]

theorem rn1 (r : Nat) : paddedReverse (sz r) (X r-1)=X r-1-V r*0 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (1-1)=0 by decide +kernel]

theorem rn2 (r : Nat) : paddedReverse (sz r) (X r-2)=X r-1-V r*100 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (2-1)=100 by decide +kernel]

theorem rn11 (r : Nat) : paddedReverse (sz r) (X r-11)=X r-1-V r*10 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (11-1)=10 by decide +kernel]

theorem rs10 (r : Nat) : paddedReverse (sz r) 10=V r*10 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 10=10 by decide +kernel]

theorem rn99 (r : Nat) : paddedReverse (sz r) (X r-99)=X r-1-V r*890 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (99-1)=890 by decide +kernel]

theorem rn12 (r : Nat) : paddedReverse (sz r) (X r-12)=X r-1-V r*110 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (12-1)=110 by decide +kernel]

theorem rs109 (r : Nat) : paddedReverse (sz r) 109=V r*901 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 109=901 by decide +kernel]

theorem rn110 (r : Nat) : paddedReverse (sz r) (X r-110)=X r-1-V r*901 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (110-1)=901 by decide +kernel]

theorem rs98 (r : Nat) : paddedReverse (sz r) 98=V r*890 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 98=890 by decide +kernel]

theorem rn88 (r : Nat) : paddedReverse (sz r) (X r-88)=X r-1-V r*780 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (88-1)=780 by decide +kernel]

theorem rn23 (r : Nat) : paddedReverse (sz r) (X r-23)=X r-1-V r*220 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (23-1)=220 by decide +kernel]

theorem rhm9 (r : Nat) : paddedReverse (sz r) (9*J r-1)=X r-2 := by
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  have h:=reverse_complement (sz r) (1*J r) (by change 1*J r<X r;omega)
  change paddedReverse (sz r) (X r-1-1*J r)+paddedReverse (sz r) (1*J r)+1=X r at h
  rw [show X r-1-1*J r=9*J r-1 by omega,
    rev_high _ _ (by decide),show paddedReverse 1 1=1 by decide +kernel] at h
  omega

theorem rs119 (r : Nat) : paddedReverse (sz r) 119=V r*911 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 119=911 by decide +kernel]

theorem rh1 (r : Nat) : paddedReverse (sz r) (J r)=1 := by
  simpa [show paddedReverse 1 1=1 by decide +kernel] using (rev_high r 1 (by decide))

theorem rn120 (r : Nat) : paddedReverse (sz r) (X r-120)=X r-1-V r*911 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (120-1)=911 by decide +kernel]

theorem rs87 (r : Nat) : paddedReverse (sz r) 87=V r*780 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 87=780 by decide +kernel]

theorem rn66 (r : Nat) : paddedReverse (sz r) (X r-66)=X r-1-V r*560 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (66-1)=560 by decide +kernel]

theorem rn45 (r : Nat) : paddedReverse (sz r) (X r-45)=X r-1-V r*440 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (45-1)=440 by decide +kernel]

theorem rhm8 (r : Nat) : paddedReverse (sz r) (8*J r-1)=X r-3 := by
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  have h:=reverse_complement (sz r) (2*J r) (by change 2*J r<X r;omega)
  change paddedReverse (sz r) (X r-1-2*J r)+paddedReverse (sz r) (2*J r)+1=X r at h
  rw [show X r-1-2*J r=8*J r-1 by omega,
    rev_high _ _ (by decide),show paddedReverse 1 2=2 by decide +kernel] at h
  omega

theorem rs228 (r : Nat) : paddedReverse (sz r) 228=V r*822 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 228=822 by decide +kernel]

theorem rh2 (r : Nat) : paddedReverse (sz r) (2*J r)=2 := by
  change paddedReverse (sz r) (2*J r)=2
  rw [rev_high _ _ (by decide),show paddedReverse 1 2=2 by decide +kernel]

theorem rn229 (r : Nat) : paddedReverse (sz r) (X r-229)=X r-1-V r*822 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (229-1)=822 by decide +kernel]

theorem rs65 (r : Nat) : paddedReverse (sz r) 65=V r*560 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 65=560 by decide +kernel]

theorem rn22 (r : Nat) : paddedReverse (sz r) (X r-22)=X r-1-V r*120 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (22-1)=120 by decide +kernel]

theorem rn89 (r : Nat) : paddedReverse (sz r) (X r-89)=X r-1-V r*880 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (89-1)=880 by decide +kernel]

theorem rhm6 (r : Nat) : paddedReverse (sz r) (6*J r-1)=X r-5 := by
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  have h:=reverse_complement (sz r) (4*J r) (by change 4*J r<X r;omega)
  change paddedReverse (sz r) (X r-1-4*J r)+paddedReverse (sz r) (4*J r)+1=X r at h
  rw [show X r-1-4*J r=6*J r-1 by omega,
    rev_high _ _ (by decide),show paddedReverse 1 4=4 by decide +kernel] at h
  omega

theorem rs446 (r : Nat) : paddedReverse (sz r) 446=V r*644 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 446=644 by decide +kernel]

theorem rh4 (r : Nat) : paddedReverse (sz r) (4*J r)=4 := by
  change paddedReverse (sz r) (4*J r)=4
  rw [rev_high _ _ (by decide),show paddedReverse 1 4=4 by decide +kernel]

theorem rn447 (r : Nat) : paddedReverse (sz r) (X r-447)=X r-1-V r*644 := by
  rw [rev_neg _ _ (by decide) (by decide),show paddedReverse 3 (447-1)=644 by decide +kernel]

theorem rs21 (r : Nat) : paddedReverse (sz r) 21=V r*120 := by
  rw [rev_small _ _ (by decide),show paddedReverse 3 21=120 by decide +kernel]

def sp (r : Nat) : Spec := ⟨[0,X r-1],[X r-1,X r-1,0,X r-1],[X r-1,X r-1],0,0⟩

def sf (r : Nat) : Spec := ⟨[X r-1,X r-2],[X r-1,0,0,X r-1],[X r-1,0],1,1⟩

def s0 (r : Nat) : Spec := ⟨[0,X r-11],[X r-1,10,0,X r-11],[X r-1,X r-1],2,10⟩

def s1 (r : Nat) : Spec := ⟨[X r-99,X r-12],[X r-1,109,0,X r-110],[X r-1,98],2,11⟩

def s2 (r : Nat) : Spec := ⟨[X r-88,X r-23],[9*J r-1,119,J r,X r-120],[X r-1,87],2,22⟩

def s3 (r : Nat) : Spec := ⟨[X r-66,X r-45],[8*J r-1,228,2*J r,X r-229],[X r-1,65],2,44⟩

def s4 (r : Nat) : Spec := ⟨[X r-22,X r-89],[6*J r-1,446,4*J r,X r-447],[X r-1,21],2,88⟩

def s5 (r : Nat) : Spec := ⟨[66,X r-176],[2*J r-1,882,8*J r,X r-883],[X r-1,X r-67],3,175⟩

theorem t0_lo (r : Nat) :
    Trace (X r) 1 0 (sp r).lo (revs r (sp r).hi) (sf r).lo 1 := by
  change Trace (X r) 1 0 [0,X r-1] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (X r-1)] [X r-1,X r-2] 1
  refine Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))
  all_goals simp only [rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t0_mid (r : Nat) :
    Trace (X r) 1 1 (sp r).mid (revs r (sp r).mid) (sf r).mid 1 := by
  change Trace (X r) 1 1 [X r-1,X r-1,0,X r-1] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (0),paddedReverse (sz r) (X r-1),paddedReverse (sz r) (X r-1)] [X r-1,0,0,X r-1] 1
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))))
  all_goals simp only [rn1 r,rs0 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t0_hi (r : Nat) :
    Trace (X r) 1 1 (sp r).hi (revs r (sp r).lo) (sf r).hi 1 := by
  change Trace (X r) 1 1 [X r-1,X r-1] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (0)] [X r-1,0] 1
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))
  all_goals simp only [rn1 r,rs0 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t1_lo (r : Nat) :
    Trace (X r) 10 1 (sf r).lo (revs r (sf r).hi) (s0 r).lo 10 := by
  change Trace (X r) 10 1 [X r-1,X r-2] [paddedReverse (sz r) (0),paddedReverse (sz r) (X r-1)] [0,X r-11] 10
  refine Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10))
  all_goals simp only [rs0 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t1_mid (r : Nat) :
    Trace (X r) 10 10 (sf r).mid (revs r (sf r).mid) (s0 r).mid 10 := by
  change Trace (X r) 10 10 [X r-1,0,0,X r-1] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (0),paddedReverse (sz r) (0),paddedReverse (sz r) (X r-1)] [X r-1,10,0,X r-11] 10
  refine Trace.cons (cnext:=10) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=10) ?_ (Trace.nil 10))))
  all_goals simp only [rn1 r,rs0 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t1_hi (r : Nat) :
    Trace (X r) 10 10 (sf r).hi (revs r (sf r).lo) (s0 r).hi 9 := by
  change Trace (X r) 10 10 [X r-1,0] [paddedReverse (sz r) (X r-2),paddedReverse (sz r) (X r-1)] [X r-1,X r-1] 9
  refine Trace.cons (cnext:=9) ?_ (Trace.cons (cnext:=9) ?_ (Trace.nil 9))
  all_goals simp only [rn2 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t2_lo (r : Nat) :
    Trace (X r) 100 1 (s0 r).lo (revs r (s0 r).hi) (s1 r).lo 100 := by
  change Trace (X r) 100 1 [0,X r-11] [paddedReverse (sz r) (X r-1),paddedReverse (sz r) (X r-1)] [X r-99,X r-12] 100
  refine Trace.cons (cnext:=99) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t2_mid (r : Nat) :
    Trace (X r) 100 100 (s0 r).mid (revs r (s0 r).mid) (s1 r).mid 100 := by
  change Trace (X r) 100 100 [X r-1,10,0,X r-11] [paddedReverse (sz r) (X r-11),paddedReverse (sz r) (0),paddedReverse (sz r) (10),paddedReverse (sz r) (X r-1)] [X r-1,109,0,X r-110] 100
  refine Trace.cons (cnext:=99) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=1) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))))
  all_goals simp only [rn11 r,rs0 r,rs10 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t2_hi (r : Nat) :
    Trace (X r) 100 100 (s0 r).hi (revs r (s0 r).lo) (s1 r).hi 1 := by
  change Trace (X r) 100 100 [X r-1,X r-1] [paddedReverse (sz r) (X r-11),paddedReverse (sz r) (0)] [X r-1,98] 1
  refine Trace.cons (cnext:=99) ?_ (Trace.cons (cnext:=1) ?_ (Trace.nil 1))
  all_goals simp only [rn11 r,rs0 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t3_lo (r : Nat) :
    Trace (X r) 100 11 (s1 r).lo (revs r (s1 r).hi) (s2 r).lo 100 := by
  change Trace (X r) 100 11 [X r-99,X r-12] [paddedReverse (sz r) (98),paddedReverse (sz r) (X r-1)] [X r-88,X r-23] 100
  refine Trace.cons (cnext:=89) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rs98 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t3_mid (r : Nat) :
    Trace (X r) 100 100 (s1 r).mid (revs r (s1 r).mid) (s2 r).mid 100 := by
  change Trace (X r) 100 100 [X r-1,109,0,X r-110] [paddedReverse (sz r) (X r-110),paddedReverse (sz r) (0),paddedReverse (sz r) (109),paddedReverse (sz r) (X r-1)] [9*J r-1,119,J r,X r-120] 100
  refine Trace.cons (cnext:=10) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=90) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))))
  all_goals simp only [rn110 r,rs0 r,rs109 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t3_hi (r : Nat) :
    Trace (X r) 100 100 (s1 r).hi (revs r (s1 r).lo) (s2 r).hi 11 := by
  change Trace (X r) 100 100 [X r-1,98] [paddedReverse (sz r) (X r-12),paddedReverse (sz r) (X r-99)] [X r-1,87] 11
  refine Trace.cons (cnext:=89) ?_ (Trace.cons (cnext:=11) ?_ (Trace.nil 11))
  all_goals simp only [rn12 r,rn99 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t4_lo (r : Nat) :
    Trace (X r) 100 22 (s2 r).lo (revs r (s2 r).hi) (s3 r).lo 100 := by
  change Trace (X r) 100 22 [X r-88,X r-23] [paddedReverse (sz r) (87),paddedReverse (sz r) (X r-1)] [X r-66,X r-45] 100
  refine Trace.cons (cnext:=78) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rs87 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t4_mid (r : Nat) :
    Trace (X r) 100 100 (s2 r).mid (revs r (s2 r).mid) (s3 r).mid 100 := by
  change Trace (X r) 100 100 [9*J r-1,119,J r,X r-120] [paddedReverse (sz r) (X r-120),paddedReverse (sz r) (J r),paddedReverse (sz r) (119),paddedReverse (sz r) (9*J r-1)] [8*J r-1,228,2*J r,X r-229] 100
  refine Trace.cons (cnext:=9) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=91) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))))
  all_goals simp only [rn120 r,rh1 r,rs119 r,rhm9 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t4_hi (r : Nat) :
    Trace (X r) 100 100 (s2 r).hi (revs r (s2 r).lo) (s3 r).hi 22 := by
  change Trace (X r) 100 100 [X r-1,87] [paddedReverse (sz r) (X r-23),paddedReverse (sz r) (X r-88)] [X r-1,65] 22
  refine Trace.cons (cnext:=78) ?_ (Trace.cons (cnext:=22) ?_ (Trace.nil 22))
  all_goals simp only [rn23 r,rn88 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t5_lo (r : Nat) :
    Trace (X r) 100 44 (s3 r).lo (revs r (s3 r).hi) (s4 r).lo 100 := by
  change Trace (X r) 100 44 [X r-66,X r-45] [paddedReverse (sz r) (65),paddedReverse (sz r) (X r-1)] [X r-22,X r-89] 100
  refine Trace.cons (cnext:=56) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rs65 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t5_mid (r : Nat) :
    Trace (X r) 100 100 (s3 r).mid (revs r (s3 r).mid) (s4 r).mid 100 := by
  change Trace (X r) 100 100 [8*J r-1,228,2*J r,X r-229] [paddedReverse (sz r) (X r-229),paddedReverse (sz r) (2*J r),paddedReverse (sz r) (228),paddedReverse (sz r) (8*J r-1)] [6*J r-1,446,4*J r,X r-447] 100
  refine Trace.cons (cnext:=18) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=82) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))))
  all_goals simp only [rn229 r,rh2 r,rs228 r,rhm8 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t5_hi (r : Nat) :
    Trace (X r) 100 100 (s3 r).hi (revs r (s3 r).lo) (s4 r).hi 44 := by
  change Trace (X r) 100 100 [X r-1,65] [paddedReverse (sz r) (X r-45),paddedReverse (sz r) (X r-66)] [X r-1,21] 44
  refine Trace.cons (cnext:=56) ?_ (Trace.cons (cnext:=44) ?_ (Trace.nil 44))
  all_goals simp only [rn45 r,rn66 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t6_lo (r : Nat) :
    Trace (X r) 100 88 (s4 r).lo (revs r (s4 r).hi) (s5 r).lo 100 := by
  change Trace (X r) 100 88 [X r-22,X r-89] [paddedReverse (sz r) (21),paddedReverse (sz r) (X r-1)] [66,X r-176] 100
  refine Trace.cons (cnext:=13) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))
  all_goals simp only [rs21 r,rn1 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t6_mid (r : Nat) :
    Trace (X r) 100 100 (s4 r).mid (revs r (s4 r).mid) (s5 r).mid 100 := by
  change Trace (X r) 100 100 [6*J r-1,446,4*J r,X r-447] [paddedReverse (sz r) (X r-447),paddedReverse (sz r) (4*J r),paddedReverse (sz r) (446),paddedReverse (sz r) (6*J r-1)] [2*J r-1,882,8*J r,X r-883] 100
  refine Trace.cons (cnext:=36) ?_ (Trace.cons (cnext:=0) ?_ (Trace.cons (cnext:=64) ?_ (Trace.cons (cnext:=100) ?_ (Trace.nil 100))))
  all_goals simp only [rn447 r,rh4 r,rs446 r,rhm6 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem t6_hi (r : Nat) :
    Trace (X r) 100 100 (s4 r).hi (revs r (s4 r).lo) (s5 r).hi 87 := by
  change Trace (X r) 100 100 [X r-1,21] [paddedReverse (sz r) (X r-89),paddedReverse (sz r) (X r-22)] [X r-1,X r-67] 87
  refine Trace.cons (cnext:=12) ?_ (Trace.cons (cnext:=87) ?_ (Trace.nil 87))
  all_goals simp only [rn89 r,rn22 r]
  all_goals have hx:=x_eq r
  all_goals have hj:=j_eq r
  all_goals have hv:=v_pos r
  all_goals omega

theorem mem_reps {a : Nat} {xs : List Nat} {n : Nat}
    (ha:a∈reps xs n) : a∈xs := by
  induction n with
  | zero => simp [reps] at ha
  | succ n ih =>
    simp only [reps,List.mem_append] at ha
    exact ha.elim id ih

theorem vals_bound (r n : Nat) (p : Spec)
    (h:∀ a∈p.lo++(p.mid++p.hi),a<X r) :
    ∀ a∈vals p n,a<X r := by
  intro a ha
  simp only [vals,List.mem_append] at ha
  apply h
  simp only [List.mem_append]
  rcases ha with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (mem_reps h))
  · exact Or.inr (Or.inr h)

theorem cap_bound (d a : Nat) (ha:a<10^d) : Bounded (cap d a) := by
  cases d with
  | zero => exact True.intro
  | succ d =>
    unfold cap
    simp only [Nat.succ_ne_zero,if_false]
    exact ⟨ha,True.intro⟩

theorem word_bound (r n : Nat) (p : Spec) (ha:p.a<10^p.d)
    (hb:∀ a∈p.lo++(p.mid++p.hi),a<X r) : Bounded (word r p n) :=
  bound_append _ _ (uniform_bound _ _ (vals_bound _ _ _ hb)) (cap_bound _ _ ha)

theorem word_full_cap (r n : Nat) (p : Spec) (hd:0<p.d)
    (ht:10^(p.d-1)≤p.a) (ha:p.a<10^p.d)
    (hb:∀ a∈p.lo++(p.mid++p.hi),a<X r) : Full (word r p n) := by
  unfold word cap
  rw [if_neg (Nat.ne_of_gt hd)]
  exact full_append _ _ (uniform_bound _ _ (vals_bound _ _ _ hb))
    (full_single _ _ hd ht ha)


theorem cells_sp (r : Nat) : ∀ a∈(sp r).lo++((sp r).mid++(sp r).hi),a<X r := by
  intro a ha
  simp [sp] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_sp (r t : Nat) : Bounded (word r (sp r) t) :=
  word_bound _ _ _ (by change 0<10^0; decide) (cells_sp r)

theorem cells_sf (r : Nat) : ∀ a∈(sf r).lo++((sf r).mid++(sf r).hi),a<X r := by
  intro a ha
  simp [sf] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_sf (r t : Nat) : Bounded (word r (sf r) t) :=
  word_bound _ _ _ (by change 1<10^1; decide) (cells_sf r)
theorem full_sf (r t : Nat) : Full (word r (sf r) t) :=
  word_full_cap _ _ _ (by change 0<1; decide) (by change 10^(1-1)≤1; decide) (by change 1<10^1; decide) (cells_sf r)

theorem cells_s0 (r : Nat) : ∀ a∈(s0 r).lo++((s0 r).mid++(s0 r).hi),a<X r := by
  intro a ha
  simp [s0] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_s0 (r t : Nat) : Bounded (word r (s0 r) t) :=
  word_bound _ _ _ (by change 10<10^2; decide) (cells_s0 r)
theorem full_s0 (r t : Nat) : Full (word r (s0 r) t) :=
  word_full_cap _ _ _ (by change 0<2; decide) (by change 10^(2-1)≤10; decide) (by change 10<10^2; decide) (cells_s0 r)

theorem cells_s1 (r : Nat) : ∀ a∈(s1 r).lo++((s1 r).mid++(s1 r).hi),a<X r := by
  intro a ha
  simp [s1] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_s1 (r t : Nat) : Bounded (word r (s1 r) t) :=
  word_bound _ _ _ (by change 11<10^2; decide) (cells_s1 r)
theorem full_s1 (r t : Nat) : Full (word r (s1 r) t) :=
  word_full_cap _ _ _ (by change 0<2; decide) (by change 10^(2-1)≤11; decide) (by change 11<10^2; decide) (cells_s1 r)

theorem cells_s2 (r : Nat) : ∀ a∈(s2 r).lo++((s2 r).mid++(s2 r).hi),a<X r := by
  intro a ha
  simp [s2] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_s2 (r t : Nat) : Bounded (word r (s2 r) t) :=
  word_bound _ _ _ (by change 22<10^2; decide) (cells_s2 r)
theorem full_s2 (r t : Nat) : Full (word r (s2 r) t) :=
  word_full_cap _ _ _ (by change 0<2; decide) (by change 10^(2-1)≤22; decide) (by change 22<10^2; decide) (cells_s2 r)

theorem cells_s3 (r : Nat) : ∀ a∈(s3 r).lo++((s3 r).mid++(s3 r).hi),a<X r := by
  intro a ha
  simp [s3] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_s3 (r t : Nat) : Bounded (word r (s3 r) t) :=
  word_bound _ _ _ (by change 44<10^2; decide) (cells_s3 r)
theorem full_s3 (r t : Nat) : Full (word r (s3 r) t) :=
  word_full_cap _ _ _ (by change 0<2; decide) (by change 10^(2-1)≤44; decide) (by change 44<10^2; decide) (cells_s3 r)

theorem cells_s4 (r : Nat) : ∀ a∈(s4 r).lo++((s4 r).mid++(s4 r).hi),a<X r := by
  intro a ha
  simp [s4] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_s4 (r t : Nat) : Bounded (word r (s4 r) t) :=
  word_bound _ _ _ (by change 88<10^2; decide) (cells_s4 r)
theorem full_s4 (r t : Nat) : Full (word r (s4 r) t) :=
  word_full_cap _ _ _ (by change 0<2; decide) (by change 10^(2-1)≤88; decide) (by change 88<10^2; decide) (cells_s4 r)

theorem cells_s5 (r : Nat) : ∀ a∈(s5 r).lo++((s5 r).mid++(s5 r).hi),a<X r := by
  intro a ha
  simp [s5] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem bound_s5 (r t : Nat) : Bounded (word r (s5 r) t) :=
  word_bound _ _ _ (by change 175<10^3; decide) (cells_s5 r)
theorem full_s5 (r t : Nat) : Full (word r (s5 r) t) :=
  word_full_cap _ _ _ (by change 0<3; decide) (by change 10^(3-1)≤175; decide) (by change 175<10^3; decide) (cells_s5 r)

theorem full_sp (r n : Nat) : Full (word r (sp r) n) := by
  have hb:=vals_bound r n (sp r) (cells_sp r)
  let xs:List Nat:=(sp r).lo++(reps (sp r).mid n++[X r-1])
  have hvals : vals (sp r) n=xs++[X r-1] := by
    simp [vals,xs,sp,List.append_assoc]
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


theorem step_0 (r n : Nat) : step (num (word r (sp r) n))=num (word r (sf r) n) := by
  apply row_step r n (sp r) (sf r) 1 (by change 0<10^0; decide) (by change 1<10^1; decide) (bound_sp _ _) (full_sp _ _)
  · change Trace (X r) 1 (paddedReverse 0 0) (vals (sp r) n) (revs r (vals (sp r) n)) (vals (sf r) n) 1
    rw [show paddedReverse 0 0=0 by decide +kernel]
    exact row_trace r n (sp r) (sf r) 0 1 1 (t0_lo r) (t0_mid r) (t0_hi r)
  · change 0+1=1
    decide

theorem step_1 (r n : Nat) : step (num (word r (sf r) n))=num (word r (s0 r) n) := by
  apply row_step r n (sf r) (s0 r) 9 (by change 1<10^1; decide) (by change 10<10^2; decide) (bound_sf _ _) (full_sf _ _)
  · change Trace (X r) 10 (paddedReverse 1 1) (vals (sf r) n) (revs r (vals (sf r) n)) (vals (s0 r) n) 9
    rw [show paddedReverse 1 1=1 by decide +kernel]
    exact row_trace r n (sf r) (s0 r) 1 10 9 (t1_lo r) (t1_mid r) (t1_hi r)
  · change 1+9=10
    decide

theorem step_2 (r n : Nat) : step (num (word r (s0 r) n))=num (word r (s1 r) n) := by
  apply row_step r n (s0 r) (s1 r) 1 (by change 10<10^2; decide) (by change 11<10^2; decide) (bound_s0 _ _) (full_s0 _ _)
  · change Trace (X r) 100 (paddedReverse 2 10) (vals (s0 r) n) (revs r (vals (s0 r) n)) (vals (s1 r) n) 1
    rw [show paddedReverse 2 10=1 by decide +kernel]
    exact row_trace r n (s0 r) (s1 r) 1 100 1 (t2_lo r) (t2_mid r) (t2_hi r)
  · change 10+1=11
    decide

theorem step_3 (r n : Nat) : step (num (word r (s1 r) n))=num (word r (s2 r) n) := by
  apply row_step r n (s1 r) (s2 r) 11 (by change 11<10^2; decide) (by change 22<10^2; decide) (bound_s1 _ _) (full_s1 _ _)
  · change Trace (X r) 100 (paddedReverse 2 11) (vals (s1 r) n) (revs r (vals (s1 r) n)) (vals (s2 r) n) 11
    rw [show paddedReverse 2 11=11 by decide +kernel]
    exact row_trace r n (s1 r) (s2 r) 11 100 11 (t3_lo r) (t3_mid r) (t3_hi r)
  · change 11+11=22
    decide

theorem step_4 (r n : Nat) : step (num (word r (s2 r) n))=num (word r (s3 r) n) := by
  apply row_step r n (s2 r) (s3 r) 22 (by change 22<10^2; decide) (by change 44<10^2; decide) (bound_s2 _ _) (full_s2 _ _)
  · change Trace (X r) 100 (paddedReverse 2 22) (vals (s2 r) n) (revs r (vals (s2 r) n)) (vals (s3 r) n) 22
    rw [show paddedReverse 2 22=22 by decide +kernel]
    exact row_trace r n (s2 r) (s3 r) 22 100 22 (t4_lo r) (t4_mid r) (t4_hi r)
  · change 22+22=44
    decide

theorem step_5 (r n : Nat) : step (num (word r (s3 r) n))=num (word r (s4 r) n) := by
  apply row_step r n (s3 r) (s4 r) 44 (by change 44<10^2; decide) (by change 88<10^2; decide) (bound_s3 _ _) (full_s3 _ _)
  · change Trace (X r) 100 (paddedReverse 2 44) (vals (s3 r) n) (revs r (vals (s3 r) n)) (vals (s4 r) n) 44
    rw [show paddedReverse 2 44=44 by decide +kernel]
    exact row_trace r n (s3 r) (s4 r) 44 100 44 (t5_lo r) (t5_mid r) (t5_hi r)
  · change 44+44=88
    decide

theorem step_6 (r n : Nat) : step (num (word r (s4 r) n))=num (word r (s5 r) n) := by
  apply row_step r n (s4 r) (s5 r) 87 (by change 88<10^2; decide) (by change 175<10^3; decide) (bound_s4 _ _) (full_s4 _ _)
  · change Trace (X r) 100 (paddedReverse 2 88) (vals (s4 r) n) (revs r (vals (s4 r) n)) (vals (s5 r) n) 87
    rw [show paddedReverse 2 88=88 by decide +kernel]
    exact row_trace r n (s4 r) (s5 r) 88 100 87 (t6_lo r) (t6_mid r) (t6_hi r)
  · change 88+87=175
    decide

theorem x_mod100 (r : Nat) : X r%100=0 := by
  rw [x_eq,Nat.mul_mod]
  simp

theorem num_mod100_cons (r a : Nat) (xs : List Block) :
    num ((sz r,a)::xs)%100=a%100 := by
  change (a+X r*num xs)%100=a%100
  rw [Nat.add_mod,Nat.mul_mod,x_mod100]
  simp

theorem word_mod100 (r n : Nat) (p : Spec) (a : Nat) (xs : List Nat)
    (h:p.lo=a::xs) : num (word r p n)%100=a%100 := by
  unfold word vals
  rw [h]
  change num ((sz r,a)::_)%100=a%100
  exact num_mod100_cons _ _ _

theorem neg_mod100 (r c : Nat) (hc:c≤100) :
    (X r-c)%100=(100-c)%100 := by
  have hx:=x_eq r
  have hv:=v_pos r
  have he:X r-c=100*(10*V r-1)+(100-c) := by omega
  rw [he,Nat.add_mod,Nat.mul_mod]
  simp


theorem mod_sp (r n : Nat) : num (word r (sp r) n)%100=0 := by
  rw [word_mod100 _ _ _ (0) _ (by rfl)]

theorem mod_sf (r n : Nat) : num (word r (sf r) n)%100=99 := by
  rw [word_mod100 _ _ _ (X r-1) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide

theorem mod_s0 (r n : Nat) : num (word r (s0 r) n)%100=0 := by
  rw [word_mod100 _ _ _ (0) _ (by rfl)]

theorem mod_s1 (r n : Nat) : num (word r (s1 r) n)%100=1 := by
  rw [word_mod100 _ _ _ (X r-99) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide

theorem mod_s2 (r n : Nat) : num (word r (s2 r) n)%100=12 := by
  rw [word_mod100 _ _ _ (X r-88) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide

theorem mod_s3 (r n : Nat) : num (word r (s3 r) n)%100=34 := by
  rw [word_mod100 _ _ _ (X r-66) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide

theorem mod_s4 (r n : Nat) : num (word r (s4 r) n)%100=78 := by
  rw [word_mod100 _ _ _ (X r-22) _ (by rfl)]
  rw [neg_mod100 _ _ (by decide)] <;> decide

theorem mod_s5 (r n : Nat) : num (word r (s5 r) n)%100=66 := by
  rw [word_mod100 _ _ _ (66) _ (by rfl)]

theorem safe_sp (r n : Nat) : ¬Palindrome (num (word r (sp r) n)) := by
  intro hp
  have he : step (num (word r (sp r) n))=
      num (word r (sp r) n)+num (word r (sp r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_0] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (sf r) n)%100=(num (word r (sp r) n)+num (word r (sp r) n))%100 at hm
  rw [Nat.add_mod,mod_sp,mod_sf] at hm
  omega

theorem safe_sf (r n : Nat) : ¬Palindrome (num (word r (sf r) n)) := by
  intro hp
  have he : step (num (word r (sf r) n))=
      num (word r (sf r) n)+num (word r (sf r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_1] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (s0 r) n)%100=(num (word r (sf r) n)+num (word r (sf r) n))%100 at hm
  rw [Nat.add_mod,mod_sf,mod_s0] at hm
  omega

theorem safe_s0 (r n : Nat) : ¬Palindrome (num (word r (s0 r) n)) := by
  intro hp
  have he : step (num (word r (s0 r) n))=
      num (word r (s0 r) n)+num (word r (s0 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_2] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (s1 r) n)%100=(num (word r (s0 r) n)+num (word r (s0 r) n))%100 at hm
  rw [Nat.add_mod,mod_s0,mod_s1] at hm
  omega

theorem safe_s1 (r n : Nat) : ¬Palindrome (num (word r (s1 r) n)) := by
  intro hp
  have he : step (num (word r (s1 r) n))=
      num (word r (s1 r) n)+num (word r (s1 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_3] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (s2 r) n)%100=(num (word r (s1 r) n)+num (word r (s1 r) n))%100 at hm
  rw [Nat.add_mod,mod_s1,mod_s2] at hm
  omega

theorem safe_s2 (r n : Nat) : ¬Palindrome (num (word r (s2 r) n)) := by
  intro hp
  have he : step (num (word r (s2 r) n))=
      num (word r (s2 r) n)+num (word r (s2 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_4] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (s3 r) n)%100=(num (word r (s2 r) n)+num (word r (s2 r) n))%100 at hm
  rw [Nat.add_mod,mod_s2,mod_s3] at hm
  omega

theorem safe_s3 (r n : Nat) : ¬Palindrome (num (word r (s3 r) n)) := by
  intro hp
  have he : step (num (word r (s3 r) n))=
      num (word r (s3 r) n)+num (word r (s3 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_5] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (s4 r) n)%100=(num (word r (s3 r) n)+num (word r (s3 r) n))%100 at hm
  rw [Nat.add_mod,mod_s3,mod_s4] at hm
  omega

theorem safe_s4 (r n : Nat) : ¬Palindrome (num (word r (s4 r) n)) := by
  intro hp
  have he : step (num (word r (s4 r) n))=
      num (word r (s4 r) n)+num (word r (s4 r) n) := by
    unfold step
    unfold Palindrome at hp
    rw [hp]
  rw [step_6] at he
  have hm:=congrArg (fun z:Nat=>z%100) he
  change num (word r (s5 r) n)%100=(num (word r (s4 r) n)+num (word r (s4 r) n))%100 at hm
  rw [Nat.add_mod,mod_s4,mod_s5] at hm
  omega

theorem safe_s5 (r n : Nat) : ¬Palindrome (num (word r (s5 r) n)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound_s5 r n) (full_s5 r n)] at hp
  have h:=congrArg (fun z:Nat=>z%100) hp
  change backwards (word r (s5 r) n)%100=num (word r (s5 r) n)%100 at h
  rw [mod_s5,word_back _ _ _ (by change 175<10^3;decide)] at h
  change (paddedReverse 3 175+1000*ev (X r) (revs r (vals (s5 r) n)))%100=66 at h
  rw [show paddedReverse 3 175=571 by decide +kernel,Nat.add_mod,Nat.mul_mod] at h
  simp at h

theorem cap_width (d a : Nat) : width (cap d a)=d := by
  cases d <;> simp [cap,width]
theorem word_width (r n : Nat) (p : Spec) :
    width (word r p n)=sz r*(vals p n).length+p.d := by
  simp [word,width_append,uniform_width,cap_width]

/-- Every finite word in this diagram is the original literal decimal number.
The full proof guards the actual most significant digit. -/
theorem exact_paths (r n : Nat) :
    step (num (word r (sp r) n))=num (word r (sf r) n) ∧
    step (num (word r (sf r) n))=num (word r (s0 r) n) ∧
    step (num (word r (s0 r) n))=num (word r (s1 r) n) ∧
    step (num (word r (s1 r) n))=num (word r (s2 r) n) ∧
    step (num (word r (s2 r) n))=num (word r (s3 r) n) ∧
    step (num (word r (s3 r) n))=num (word r (s4 r) n) ∧
    step (num (word r (s4 r) n))=num (word r (s5 r) n) :=
  ⟨step_0 r n,step_1 r n,step_2 r n,step_3 r n,step_4 r n,step_5 r n,step_6 r n⟩

#print axioms exact_paths
#print axioms safe_s5
set_option maxHeartbeats 300000

def cl (r : Nat) : List Nat := [2*J r-1,883,8*J r,X r-883]
def ch (r : Nat) : List Nat := [2*J r-1,882,8*J r,X r-983]
def c (r : Nat) := (s5 r).mid
def repvals (r n : Nat) :=
  (s5 r).lo++(reps (cl r) n++(reps (ch r) n++(s5 r).hi))
def repword (r n : Nat) := uniform r (repvals r n)++cap 3 175

theorem cl_bound (r : Nat) : ∀ a∈cl r,a<X r := by
  intro a ha
  simp [cl] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega
theorem ch_bound (r : Nat) : ∀ a∈ch r,a<X r := by
  intro a ha
  simp [ch] at ha
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  omega

theorem repvals_bound (r n : Nat) : ∀ a∈repvals r n,a<X r := by
  intro a ha
  have hh:=cells_s5 r
  simp only [repvals,List.mem_append] at ha
  rcases ha with ha|ha|ha|ha
  · exact hh a (by simp [ha])
  · exact cl_bound r a (mem_reps ha)
  · exact ch_bound r a (mem_reps ha)
  · exact hh a (by simp [ha])

theorem rep_bound (r n : Nat) : Bounded (repword r n) := by
  unfold repword
  exact bound_append _ _ (uniform_bound _ _ (repvals_bound _ _)) (by change 175<10^3 ∧ True; decide)

theorem rep_full (r n : Nat) : Full (repword r n) := by
  unfold repword
  exact full_append _ _ (uniform_bound _ _ (repvals_bound _ _)) (full_single 3 175 (by decide) (by decide) (by decide))

theorem rep_len (r n : Nat) : (repvals r n).length=(vals (s5 r) (n+n)).length := by
  simp [repvals,vals,reps_len,cl,ch,s5]
  omega

theorem rep_num (r n : Nat) :
    num (repword r n)=ev (X r) (repvals r n)+X r^(repvals r n).length*175 := by
  simp [repword,num_append,uniform_num,uniform_scale,cap_num _ _ (by decide : 175<10^3)]

theorem rep_back (r n : Nat) :
    backwards (repword r n)=571+1000*ev (X r) (revs r (repvals r n)) := by
  simp [repword,back_append,uniform_back,cap_back _ _ (by decide : 175<10^3),cap_scale,
    show paddedReverse 3 175=571 by decide +kernel]

theorem cl_ev (r : Nat) : ev (X r) (cl r)=ev (X r) (c r)+X r := by
  simp only [cl,c,s5,ev,Nat.mul_zero,Nat.add_zero]
  change 2*J r-1+X r*(883+X r*(8*J r+X r*(X r-883))) =
    2*J r-1+X r*(882+X r*(8*J r+X r*(X r-883)))+X r
  have he:883+X r*(8*J r+X r*(X r-883))=
    (882+X r*(8*J r+X r*(X r-883)))+1 := by omega
  rw [he,Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem ch_ev (r : Nat) : ev (X r) (ch r)+100*X r^3=ev (X r) (c r) := by
  have hx:=x_large r
  have he:X r-883=(X r-983)+100 := by omega
  simp only [ch,c,s5,ev,Nat.mul_zero,Nat.add_zero]
  rw [he]
  simp only [Nat.mul_add]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem rl_ev (r : Nat) :
    ev (X r) (revs r (cl r))=ev (X r) (revs r (c r))+100*V r*X r^2 := by
  have h1 : paddedReverse (sz r) 883=paddedReverse (sz r) 882+100*V r := by
    rw [rev_small _ _ (by decide),rev_small _ _ (by decide),
      show paddedReverse 3 883=388 by decide +kernel,
      show paddedReverse 3 882=288 by decide +kernel]
    omega
  simp only [revs,cl,c,s5,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.map_cons,List.map_nil,ev,Nat.mul_zero,Nat.add_zero]
  rw [h1]
  simp only [Nat.mul_add,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem rh_ev (r : Nat) :
    ev (X r) (revs r (ch r))+V r=ev (X r) (revs r (c r)) := by
  have hx:=x_eq r
  have hv:=v_pos r
  have h1 : paddedReverse (sz r) (X r-983)+V r=paddedReverse (sz r) (X r-883) := by
    rw [rev_neg _ _ (by decide) (by decide),rev_neg _ _ (by decide) (by decide),
      show paddedReverse 3 (983-1)=289 by decide +kernel,
      show paddedReverse 3 (883-1)=288 by decide +kernel]
    omega
  simp only [revs,ch,c,s5,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.map_cons,List.map_nil,ev,Nat.mul_zero,Nat.add_zero]
  rw [←h1]
  ac_rfl

theorem pair_cl (r : Nat) :
    ev (X r) (cl r)+1000*ev (X r) (revs r (ch r))=
    ev (X r) (c r)+1000*ev (X r) (revs r (c r)) := by
  rw [cl_ev,←rh_ev]
  simp only [Nat.mul_add]
  have hh:=x_eq r
  rw [←hh]
  ac_rfl

theorem pair_ch (r : Nat) :
    ev (X r) (ch r)+1000*ev (X r) (revs r (cl r))=
    ev (X r) (c r)+1000*ev (X r) (revs r (c r)) := by
  rw [←ch_ev,rl_ev]
  simp only [Nat.mul_add]
  have he:1000*(100*V r*X r^2)=100*X r^3 := by
    calc
      1000*(100*V r*X r^2)=100*(1000*V r)*X r^2 := by ac_rfl
      _=100*X r^3 := by rw [←x_eq r, show X r^3=X r^2*X r by rfl];ac_rfl
  rw [he]
  ac_rfl

structure Pair (r : Nat) (xs ys zs ws : List Nat) : Prop where
  len1 : xs.length=zs.length
  len2 : ys.length=ws.length
  len3 : xs.length=ys.length
  balance : ev (X r) xs+1000*ev (X r) ys=ev (X r) zs+1000*ev (X r) ws

theorem pair_append (r : Nat) {a b c d e f g h : List Nat}
    (p:Pair r a b c d) (q:Pair r e f g h) :
    Pair r (a++e) (b++f) (c++g) (d++h) := by
  obtain ⟨p1,p2,p3,p4⟩:=p
  obtain ⟨q1,q2,q3,q4⟩:=q
  refine ⟨by simp [p1,q1],by simp [p2,q2],by simp [p3,q3],?_⟩
  simp only [ev_append,←p1,←p2,←p3]
  calc
    _=(ev (X r) a+1000*ev (X r) b)+X r^a.length*(ev (X r) e+1000*ev (X r) f) := by
      simp only [Nat.mul_add]
      ac_rfl
    _=(ev (X r) c+1000*ev (X r) d)+X r^a.length*(ev (X r) g+1000*ev (X r) h) := by rw [p4,q4]
    _=_ := by
      simp only [Nat.mul_add]
      ac_rfl

theorem pair_reps (r n : Nat) {a b c d : List Nat} (h:Pair r a b c d) :
    Pair r (reps a n) (reps b n) (reps c n) (reps d n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih => exact pair_append _ h ih

theorem pair_same (r : Nat) (xs : List Nat) : Pair r xs (revs r xs) xs (revs r xs) := by
  exact ⟨rfl,rfl,(revs_len r xs).symm,rfl⟩

theorem rep_pair (r n : Nat) :
    Pair r (repvals r n) (revs r (repvals r n))
      (vals (s5 r) (n+n)) (revs r (vals (s5 r) (n+n))) := by
  have hp : Pair r (s5 r).lo (revs r (s5 r).hi) (s5 r).lo (revs r (s5 r).hi) := by
    exact ⟨rfl,rfl,by simp only [revs_len,s5,List.length_cons,List.length_nil],rfl⟩
  have hs : Pair r (s5 r).hi (revs r (s5 r).lo) (s5 r).hi (revs r (s5 r).lo) := by
    exact ⟨rfl,rfl,by simp only [revs_len,s5,List.length_cons,List.length_nil],rfl⟩
  have pL : Pair r (cl r) (revs r (ch r)) (c r) (revs r (c r)) :=
    ⟨by change 4=4; rfl,by simp only [revs_len,cl,ch,c,s5,List.length_cons,List.length_nil],by simp only [revs_len,cl,ch,c,s5,List.length_cons,List.length_nil],pair_cl r⟩
  have pH : Pair r (ch r) (revs r (cl r)) (c r) (revs r (c r)) :=
    ⟨by change 4=4; rfl,by simp only [revs_len,cl,ch,c,s5,List.length_cons,List.length_nil],by simp only [revs_len,cl,ch,c,s5,List.length_cons,List.length_nil],pair_ch r⟩
  have ht:=pair_append r hp (pair_append r (pair_reps r n pL) (pair_append r (pair_reps r n pH) hs))
  have h1:revs r (repvals r n)=
      revs r (s5 r).hi++(reps (revs r (ch r)) n++(reps (revs r (cl r)) n++revs r (s5 r).lo)) := by
    simp only [repvals,revs_append,revs_reps,List.append_assoc]
  have h2:revs r (vals (s5 r) (n+n))=
      revs r (s5 r).hi++(reps (revs r (c r)) n++(reps (revs r (c r)) n++revs r (s5 r).lo)) := by
    rw [vals_revs]
    simp only [reps_add,List.append_assoc,c]
  have h3:vals (s5 r) (n+n)=(s5 r).lo++(reps (c r) n++(reps (c r) n++(s5 r).hi)) := by
    simp only [vals,c,reps_add,List.append_assoc]
  rw [h1,h2,h3]
  change Pair r ((s5 r).lo++(reps (cl r) n++(reps (ch r) n++(s5 r).hi))) _ _ _
  exact ht

theorem rep_same_step (r n : Nat) :
    step (num (repword r n))=step (num (word r (s5 r) (n+n))) := by
  rw [step,actual_reverse _ (rep_bound _ _) (rep_full _ _),rep_num,rep_back]
  rw [step,actual_reverse _ (bound_s5 _ _) (full_s5 _ _),word_num _ _ _ (by change 175<10^3;decide),
    word_back _ _ _ (by change 175<10^3;decide),rep_len]
  have h:=(rep_pair r n).balance
  have hcap:(s5 r).a=175:=rfl
  have hcapd:(s5 r).d=3:=rfl
  rw [hcap,hcapd,show paddedReverse 3 175=571 by decide +kernel,show 10^3=1000 by decide]
  omega

theorem rep_width (r n : Nat) : width (repword r n)=width (word r (s5 r) (n+n)) := by
  simp [repword,width_append,uniform_width,cap_width,word_width,rep_len,s5]

theorem rep_safe (r n : Nat) : ¬Palindrome (num (repword r n)) := by
  have hmod : num (repword r n)%100=66 := by
    change num ((sz r,66)::_)%100=66
    rw [num_mod100_cons]
  have hrmod : backwards (repword r n)%100=71 := by
    rw [rep_back,Nat.add_mod,Nat.mul_mod]
    simp
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (rep_bound _ _) (rep_full _ _)] at hp
  have h:=congrArg (fun a : Nat=>a%100) hp
  change backwards (repword r n)%100=num (repword r n)%100 at h
  rw [hrmod,hmod] at h
  contradiction

#print axioms rep_same_step
#print axioms rep_safe

/-- Exact integer congruence without quotient or signed normalisation assumptions. -/
def Cong (m a b : Nat) := ∃ u v : Nat,a+u*m=b+v*m

theorem cg_refl (m a : Nat) : Cong m a a := ⟨0,0,rfl⟩
theorem cg_symm {m a b : Nat} : Cong m a b → Cong m b a := by
  rintro ⟨u,v,h⟩
  exact ⟨v,u,h.symm⟩
theorem cg_trans {m a b c : Nat} (h:Cong m a b) (j:Cong m b c) : Cong m a c := by
  obtain ⟨u,v,h⟩:=h
  obtain ⟨u',v',j⟩:=j
  refine ⟨u+u',v+v',?_⟩
  simp only [Nat.add_mul]
  omega
theorem cg_add {m a b c d : Nat} (h:Cong m a b) (j:Cong m c d) : Cong m (a+c) (b+d) := by
  obtain ⟨u,v,h⟩:=h
  obtain ⟨u',v',j⟩:=j
  refine ⟨u+u',v+v',?_⟩
  simp only [Nat.add_mul]
  omega
theorem cg_cancel {m a b c : Nat} (h:Cong m (a+c) (b+c)) : Cong m a b := by
  obtain ⟨u,v,h⟩:=h
  exact ⟨u,v,by omega⟩
theorem cg_mul_const {m a b : Nat} (t:Nat) (h:Cong m a b) : Cong m (t*a) (t*b) := by
  obtain ⟨u,v,h⟩:=h
  refine ⟨t*u,t*v,?_⟩
  have hh:=congrArg (fun z:Nat=>t*z) h
  change t*(a+u*m)=t*(b+v*m) at hh
  simpa only [Nat.mul_add,Nat.mul_assoc] using hh
theorem cg_mul {m a b c d : Nat} (h:Cong m a b) (j:Cong m c d) : Cong m (a*c) (b*d) := by
  have hh:=cg_mul_const c h
  have hj:=cg_mul_const b j
  rw [Nat.mul_comm c a,Nat.mul_comm c b] at hh
  exact cg_trans hh hj
theorem cg_pow {m a b : Nat} (h:Cong m a b) (n:Nat) : Cong m (a^n) (b^n) := by
  induction n with
  | zero => exact cg_refl _ _
  | succ n ih => simpa only [Nat.pow_succ] using cg_mul ih h
theorem cg_dvd {m a : Nat} (h:Cong m a 0) : m∣a := by
  obtain ⟨u,v,h⟩:=h
  have hh:=congrArg (fun z:Nat=>z%m) h
  change (a+u*m)%m=(0+v*m)%m at hh
  rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mul_mod_left,Nat.add_zero,Nat.mod_mod] at hh
  exact Nat.dvd_iff_mod_eq_zero.mpr hh

def M2 (r:Nat) := X r^2-1
theorem x_sq_pos (r:Nat) : 0<X r^2 := Nat.pow_pos (x_pos r)
theorem cg_x2 (r:Nat) : Cong (M2 r) (X r^2) 1 := by
  refine ⟨0,1,?_⟩
  have hp:=x_sq_pos r
  unfold M2
  omega
theorem cg_even (r k:Nat) : Cong (M2 r) (X r^(2*k)) 1 := by
  rw [Nat.pow_mul]
  simpa using cg_pow (cg_x2 r) k
theorem cg_eval_append (r : Nat) (xs ys : List Nat) (k : Nat) (h:xs.length=2*k) :
    Cong (M2 r) (ev (X r) (xs++ys)) (ev (X r) xs+ev (X r) ys) := by
  rw [ev_append,h]
  have hh:=cg_mul (cg_even r k) (cg_refl (M2 r) (ev (X r) ys))
  rw [Nat.one_mul] at hh
  exact cg_add (cg_refl _ _) hh
theorem cg_reps4 (r n : Nat) (xs : List Nat) (h:xs.length=4) :
    Cong (M2 r) (ev (X r) (reps xs n)) (n*ev (X r) xs) := by
  induction n with
  | zero => simp only [reps,ev,Nat.zero_mul]; exact cg_refl _ _
  | succ n ih =>
    have hh:=cg_eval_append r xs (reps xs n) 2 h
    have hj:=cg_add (cg_refl (M2 r) (ev (X r) xs)) ih
    have ht:=cg_trans hh hj
    simpa only [reps,Nat.succ_mul,Nat.add_comm] using ht

theorem c_cong (r : Nat) : Cong (M2 r) (ev (X r) (c r)) 0 := by
  let x:=X r
  let m:=M2 r
  have hp:=x_large r
  have hx:=x_eq r
  have hj:=j_eq r
  have hv:=v_pos r
  have he:ev x (c r)=(2*J r-1)+x*882+x^2*(8*J r)+x^3*(x-883) := by
    simp only [c,s5,ev,Nat.mul_zero,Nat.add_zero,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add]
    ac_rfl
  have hc3:Cong m (x^3) x := by
    change Cong (M2 r) (X r^3) (X r)
    rw [show (3:Nat)=2+1 by decide,Nat.pow_add,Nat.pow_one]
    simpa using cg_mul (cg_x2 r) (cg_refl m x)
  have h1:=cg_mul (cg_x2 r) (cg_refl m (8*J r))
  have h2:=cg_mul hc3 (cg_refl m (x-883))
  have h3:=cg_add (cg_add (cg_refl m (2*J r-1+x*882)) h1) h2
  change Cong m ((2*J r-1+x*882)+x^2*(8*J r)+x^3*(x-883)) _ at h3
  rw [←he] at h3
  have h4:(2*J r-1+x*882)+1*(8*J r)+x*(x-883)=m := by
    change _=X r^2-1
    dsimp [x]
    rw [Nat.mul_sub,Nat.pow_succ,Nat.pow_one]
    have hX:=Nat.mul_le_mul_left (X r) (show 883≤X r by omega)
    omega
  rw [h4] at h3
  exact cg_trans h3 ⟨0,1,by simp [m]⟩

theorem cl_cong (r:Nat) : Cong (M2 r) (ev (X r) (cl r)) (X r) := by
  rw [cl_ev]
  simpa using cg_add (c_cong r) (cg_refl (M2 r) (X r))
theorem ch_cong (r:Nat) : Cong (M2 r) (ev (X r) (ch r)+100*X r) 0 := by
  have h3:Cong (M2 r) (X r^3) (X r) := by
    rw [show (3:Nat)=2+1 by decide,Nat.pow_add,Nat.pow_one]
    simpa using cg_mul (cg_x2 r) (cg_refl (M2 r) (X r))
  have h:=cg_symm (cg_mul_const 100 h3)
  have hj:=cg_add (cg_refl (M2 r) (ev (X r) (ch r))) h
  rw [ch_ev] at hj
  exact cg_trans hj (c_cong r)

theorem rep_cong_low (r n : Nat) :
    Cong (M2 r) (ev (X r) (reps (cl r) n)) (n*X r) :=
  cg_trans (cg_reps4 r n (cl r) rfl) (cg_mul_const n (cl_cong r))

theorem rep_cong_high (r n : Nat) :
    Cong (M2 r) (ev (X r) (reps (ch r) n)+100*(n*X r)) 0 := by
  have h:=cg_mul_const n (ch_cong r)
  rw [Nat.mul_add,Nat.mul_zero] at h
  have he:n*(100*X r)=100*(n*X r) := by ac_rfl
  rw [he] at h
  exact cg_trans (cg_add (cg_reps4 r n (ch r) rfl) (cg_refl _ _)) h

theorem prefix_cong (r:Nat) :
    Cong (M2 r) (ev (X r) (s5 r).lo+176*X r) 67 := by
  have hx:=x_large r
  have he:ev (X r) (s5 r).lo+176*X r=66+X r^2 := by
    simp only [s5,ev,Nat.mul_zero,Nat.add_zero,Nat.mul_sub,Nat.pow_two]
    have hh:=Nat.mul_le_mul_left (X r) (show 176≤X r by omega)
    rw [Nat.mul_comm 176]
    omega
  rw [he]
  exact cg_add (cg_refl _ 66) (cg_x2 r)

theorem suffix_cong (r:Nat) :
    Cong (M2 r) (ev (X r) (s5 r).hi+175+66*X r) 175 := by
  have hx:=x_large r
  have he:ev (X r) (s5 r).hi+175+66*X r=X r^2+174 := by
    simp only [s5,ev,Nat.mul_zero,Nat.add_zero,Nat.mul_sub,Nat.pow_two]
    have hh:=Nat.mul_le_mul_left (X r) (show 67≤X r by omega)
    rw [Nat.mul_comm 66]
    have h: X r*67=67*X r := Nat.mul_comm _ _
    rw [h] at *
    omega
  rw [he]
  exact cg_add (cg_x2 r) (cg_refl _ 174)

theorem rep_eval_cong (r n : Nat) :
    Cong (M2 r) (num (repword r n))
      (ev (X r) (s5 r).lo+ev (X r) (reps (cl r) n)+
       ev (X r) (reps (ch r) n)+(ev (X r) (s5 r).hi+175)) := by
  have hp:=cg_eval_append r (s5 r).lo (reps (cl r) n++(reps (ch r) n++(s5 r).hi)) 1 rfl
  have hl:=cg_eval_append r (reps (cl r) n) (reps (ch r) n++(s5 r).hi) (2*n) (by simp [reps_len,cl];omega)
  have hh:=cg_eval_append r (reps (ch r) n) (s5 r).hi (2*n) (by simp [reps_len,ch];omega)
  have hm:=cg_trans hp (cg_add (cg_refl _ _) (cg_trans hl (cg_add (cg_refl _ _) hh)))
  have hcap:Cong (M2 r) (X r^(repvals r n).length*175) 175 := by
    have he:(repvals r n).length=2*(4*n+2) := by simp [repvals,reps_len,cl,ch,s5];omega
    rw [he]
    simpa using cg_mul (cg_even r (4*n+2)) (cg_refl (M2 r) 175)
  rw [rep_num]
  have h:=cg_add hm hcap
  unfold repvals
  have he:ev (X r) (s5 r).lo+(ev (X r) (reps (cl r) n)+(ev (X r) (reps (ch r) n)+ev (X r) (s5 r).hi))+175=
    ev (X r) (s5 r).lo+ev (X r) (reps (cl r) n)+ev (X r) (reps (ch r) n)+(ev (X r) (s5 r).hi+175) := by ac_rfl
  rw [he] at h
  exact h

def U : Nat → Nat
  | 0=>0
  | n+1=>10*U n+1
theorem U_eq (n:Nat) : 9*U n+1=10^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,U]
    omega
def count (r:Nat) :=22*U (sz r)
theorem count_eq (r:Nat) : 99*count r=242*(X r-1) := by
  have h:=U_eq (sz r)
  unfold count X
  omega

theorem rep_dvd (r:Nat) : M2 r ∣ num (repword r (count r)) := by
  let n:=count r
  have hp:=prefix_cong r
  have hs:=suffix_cong r
  have hl:=rep_cong_low r n
  have hh:=rep_cong_high r n
  have h:=cg_trans (cg_add (rep_eval_cong r n) (cg_refl (M2 r) (242*X r+100*(n*X r)))) (by
    have hj:=cg_add (cg_add hp hl) (cg_add hh hs)
    have he:(ev (X r) (s5 r).lo+ev (X r) (reps (cl r) n)+ev (X r) (reps (ch r) n)+(ev (X r) (s5 r).hi+175))+
      (242*X r+100*(n*X r))=(ev (X r) (s5 r).lo+176*X r+ev (X r) (reps (cl r) n))+
      ((ev (X r) (reps (ch r) n)+100*(n*X r))+(ev (X r) (s5 r).hi+175+66*X r)) := by omega
    rw [he]
    exact hj)
  have he: (67+n*X r)+(0+175)=242+n*X r := by omega
  rw [he] at h
  have h1:242*X r+100*(n*X r)=(242*X r+99*(n*X r))+n*X r := by omega
  rw [h1,←Nat.add_assoc] at h
  have h2:=cg_cancel h
  have h3:242*X r+99*(n*X r)=242*X r^2 := by
    have hc:=count_eq r
    change 99*n=242*(X r-1) at hc
    have e:=congrArg (fun z:Nat=>z*X r) hc
    change (99*n)*X r=(242*(X r-1))*X r at e
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.sub_mul,Nat.one_mul,←Nat.pow_two,Nat.mul_sub] at e
    have hh:=Nat.mul_le_mul_left 242 (show X r≤X r^2 by
      rw [Nat.pow_two]
      have hx:=x_pos r
      exact Nat.le_mul_of_pos_left _ hx)
    omega
  rw [h3] at h2
  have h4:=cg_trans (cg_symm (cg_add (cg_refl (M2 r) (num (repword r n))) (cg_mul_const 242 (cg_x2 r)))) h2
  have h5:Cong (M2 r) (num (repword r n)+242) (0+242) := by simpa using h4
  exact cg_dvd (cg_cancel h5)

#print axioms rep_dvd

theorem rooted_component (r : Nat) :
    SafeComponent.Connected step Palindrome
       (num (word r (sp r) (count r+count r)))
       (num (repword r (count r))) := by
  let n:=count r+count r
  have h0:SafeComponent.Connected step Palindrome
      (num (word r (sp r) n)) (num (word r (sp r) n)) := .refl
  have h1:=h0.forward (safe_sp r n)
  rw [step_0] at h1
  have h2:=h1.forward (safe_sf r n)
  rw [step_1] at h2
  have h3:=h2.forward (safe_s0 r n)
  rw [step_2] at h3
  have h4:=h3.forward (safe_s1 r n)
  rw [step_3] at h4
  have h5:=h4.forward (safe_s2 r n)
  rw [step_4] at h5
  have h6:=h5.forward (safe_s3 r n)
  rw [step_5] at h6
  have h7:=h6.forward (safe_s4 r n)
  rw [step_6] at h7
  have h8:=h7.forward (safe_s5 r n)
  change SafeComponent.Connected step Palindrome (num (word r (sp r) n))
     (step (num (word r (s5 r) (count r+count r)))) at h8
  rw [←rep_same_step] at h8
  exact h8.backward (rep_safe r (count r))

theorem width_gain (r:Nat) :
    width (repword r (count r))=
      width (word r (sp r) (count r+count r))+3 := by
  rw [rep_width,word_width,word_width]
  simp [vals,reps_len,s5,sp]

theorem rooted_rank_gain (r:Nat) :
    SafeComponent.Connected step Palindrome
       (num (word r (sp r) (count r+count r))) (num (repword r (count r))) ∧
    (10^(2*sz r)-1)∣num (repword r (count r)) ∧
    Full (word r (sp r) (count r+count r)) ∧
    Full (repword r (count r)) ∧
    ¬Palindrome (num (word r (sp r) (count r+count r))) ∧
    ¬Palindrome (num (repword r (count r))) := by
  refine ⟨rooted_component r,?_,full_sp _ _,rep_full _ _,safe_sp _ _,rep_safe _ _⟩
  have h:=rep_dvd r
  unfold M2 X at h
  rw [←Nat.pow_mul, Nat.mul_comm (sz r) 2] at h
  exact h
#print axioms rooted_component
#print axioms rooted_rank_gain
#print axioms width_gain

end Fusion196.CorridorRankRepick
