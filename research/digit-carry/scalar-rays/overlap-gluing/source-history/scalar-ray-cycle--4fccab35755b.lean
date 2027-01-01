import ScalarRayDigits
namespace Fusion196.ScalarRayCycle
open DecimalDigits ScalarRayDigits

structure Frame where
  a : Nat → Nat
  b : Nat → Nat
  k : Nat
  p : Nat
  r : Nat
  hk : 0 < k
  ha : ∀ i, i < k → a i ≤ 9
  hb : ∀ i, i < p → b i ≤ 9
  hr : r ≤ 9
  hlead : 0 < a (k-1)

def X (f : Frame) : Nat := 9*value f.a f.k+f.r
def Y (f : Frame) : Nat := 9*value (reflected f.b f.p) f.p+f.r
def D (f : Frame) : Nat := value f.b f.p
def V (f : Frame) : Nat := value (reflected f.a f.k) f.k
def num (f : Frame) (L : Nat) : Nat := value (glue f.a f.b f.p (L-(f.p+f.k)) f.r) L

theorem num_affine (f : Frame) (L : Nat) (hf:f.p+f.k≤L) :
    9*num f L+f.r*10^f.p=X f*10^(L-f.k)+9*D f := by
  have h:=affine_value f.a f.b f.k f.p (L-(f.p+f.k)) f.r
  have e1:f.p+(L-(f.p+f.k))+f.k=L:=by omega
  have e2:f.p+(L-(f.p+f.k))=L-f.k:=by omega
  rw[e1,e2] at h
  exact h

theorem rev_affine (f : Frame) (L : Nat) (hf:f.p+f.k≤L) :
    9*Lychrel196.reverse10 (num f L)+f.r*10^f.k=Y f*10^(L-f.p)+9*V f := by
  have h:=glue_reverse f.a f.b f.k f.p (L-(f.p+f.k)) f.r f.hk f.ha f.hb f.hr f.hlead
  have e1:f.p+(L-(f.p+f.k))+f.k=L:=by omega
  have e2:f.k+(L-(f.p+f.k))+f.p=L:=by omega
  have e3:f.k+(L-(f.p+f.k))=L-f.p:=by omega
  rw[e1,e2] at h
  change Lychrel196.reverse10 (num f L) = _ at h
  rw[h]
  have ha:=affine_value (reflected f.b f.p) (reflected f.a f.k) f.p f.k (L-(f.p+f.k)) f.r
  rw[e2,e3] at ha
  exact ha

def StepSpec (f f' : Frame) (g : Nat) : Prop :=
  g ≤ 1 ∧ X f' *10^(g+f.k+f.p)=(X f*10^f.p+Y f*10^f.k)*10^f'.k ∧
  9*D f'+f.r*10^f.p+f.r*10^f.k=9*D f+9*V f+f'.r*10^f'.p

theorem lead_add (f f' : Frame) (g L : Nat)
    (hs:StepSpec f f' g) (hf:f.k+f.p+f'.k≤L) :
    X f'*10^(L+g-f'.k)=X f*10^(L-f.k)+Y f*10^(L-f.p) := by
  let d:=L-(f.k+f.p+f'.k)
  have e1:g+f.k+f.p+d=L+g-f'.k:=by dsimp[d];omega
  have e2:f.p+f'.k+d=L-f.k:=by dsimp[d];omega
  have e3:f.k+f'.k+d=L-f.p:=by dsimp[d];omega
  calc
    _ = (X f'*10^(g+f.k+f.p))*10^d := by rw[←e1,Nat.pow_add,Nat.mul_assoc]
    _ = ((X f*10^f.p+Y f*10^f.k)*10^f'.k)*10^d := by rw[hs.2.1]
    _ = X f*10^(f.p+f'.k+d)+Y f*10^(f.k+f'.k+d) := by
      simp [Nat.pow_add,Nat.add_mul,Nat.mul_assoc]
    _ = _ := by rw[e2,e3]

theorem true_step (f f' : Frame) (g L : Nat)
    (hs:StepSpec f f' g) (hf:f.k+f.p+f'.k≤L) (hf':f'.p+f'.k≤L) :
    Lychrel196.step (num f L)=num f' (L+g) := by
  have hA:=num_affine f L (by omega)
  have hB:=rev_affine f L (by omega)
  have hC:=num_affine f' (L+g) (by omega)
  have hD:=lead_add f f' g L hs hf
  have hE:=hs.2.2
  unfold Lychrel196.step
  omega

def Diff (f : Frame) : Prop := X f*10^f.p≠Y f*10^f.k
def Small (f : Frame) (L : Nat) : Prop :=
    9*D f+9*V f+f.r*10^f.p+f.r*10^f.k<10^(L-f.k-f.p)

theorem not_pal (f : Frame) (L : Nat) (hf:f.k+f.p≤L)
    (hd:Diff f) (hs:Small f L) : ¬ Lychrel196.Palindrome (num f L) := by
  intro h
  unfold Lychrel196.Palindrome at h
  have hA:=num_affine f L (by omega)
  have hB:=rev_affine f L (by omega)
  rw[h] at hB
  let T:=10^(L-f.k-f.p)
  have e1:f.p+(L-f.k-f.p)=L-f.k:=by omega
  have e2:f.k+(L-f.k-f.p)=L-f.p:=by omega
  have hC:X f*10^(L-f.k)=(X f*10^f.p)*T:=by
    dsimp[T]
    calc
      _ = X f*10^(f.p+(L-f.k-f.p)) := by rw[e1]
      _ = _ := by rw[Nat.pow_add,Nat.mul_assoc]
  have hD:Y f*10^(L-f.p)=(Y f*10^f.k)*T:=by
    dsimp[T]
    calc
      _ = Y f*10^(f.k+(L-f.k-f.p)) := by rw[e2]
      _ = _ := by rw[Nat.pow_add,Nat.mul_assoc]
  rw[hC] at hA
  rw[hD] at hB
  unfold Diff at hd
  change 9*D f+9*V f+f.r*10^f.p+f.r*10^f.k<T at hs
  rcases Nat.lt_or_ge (X f*10^f.p) (Y f*10^f.k) with hlt|hge
  · have hle:=Nat.mul_le_mul_right T (show X f*10^f.p+1≤Y f*10^f.k by omega)
    rw[Nat.add_mul,Nat.one_mul] at hle
    omega
  · have hle:=Nat.mul_le_mul_right T (show Y f*10^f.k+1≤X f*10^f.p by omega)
    rw[Nat.add_mul,Nat.one_mul] at hle
    omega

def widths (L0 : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => L0
  | t+1 => widths L0 g t+g t

theorem widths_ge (L0 : Nat) (g : Nat → Nat) (t : Nat) : L0≤widths L0 g t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => simp only [widths]; omega

theorem lychrel_from_ray (f : Nat → Frame) (g : Nat → Nat) (L0 : Nat)
    (hh:∀t, StepSpec (f t) (f (t+1)) (g t))
    (hf:∀t,(f t).k+(f t).p+(f (t+1)).k≤L0)
    (hf':∀t,(f t).p+(f t).k≤L0)
    (hd:∀t,Diff (f t))
    (hs:∀t L,L0≤L→Small (f t) L) :
    Lychrel196.DecimalLychrelExistence := by
  refine ⟨num (f 0) L0, ?_⟩
  have E : ∀t,Lychrel196.orbit (num (f 0) L0) t = num (f t) (widths L0 g t) := by
    intro t
    induction t with
    | zero=>rfl
    | succ t ih =>
      change Lychrel196.step (Lychrel196.orbit (num (f 0) L0) t)=num (f (t+1)) (widths L0 g t+g t)
      rw[ih]
      exact true_step _ _ _ _ (hh t) (Nat.le_trans (hf t) (widths_ge L0 g t)) (Nat.le_trans (hf' (t+1)) (widths_ge L0 g t))
  intro t
  rw[E t]
  exact not_pal _ _ (by have h:=hf' t; have hW:=widths_ge L0 g t;omega) (hd t) (hs t _ (widths_ge L0 g t))
end Fusion196.ScalarRayCycle
