import P196.RenewalSourceObstructions.SourceRigidity.Padded

namespace Fusion196.WholeGGFFF
open Lychrel196 X07GuardBridge PaperX07Rigidity
set_option autoImplicit false
set_option warningAsError true

local notation "R" => paddedReverse

def C (m a x b : Nat) : Nat := b + 10 * (x + 10^m*a)
def cap (m a x b : Nat) : Nat := b + 100 * (x + 10^m*a)
def whole (m h : Nat) : Nat := C (m+4) 1 (cap m 4 h 4) 0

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

theorem reverse_cap (m a x b : Nat) (ha:a<100)
    (hx:x<10^m) (hb:b<100) :
    R (m+4) (cap m a x b)=cap m (R 2 b) (R m x) (R 2 a) := by
  have hu:=Nat.mul_le_mul_left (10^m) (show a≤99 by omega)
  have hxb : x+10^m*a<10^(m+2) := by
    rw [Nat.pow_add]
    simp only [show (10:Nat)^2=100 by decide]
    omega
  have q:=reverse_blocks 2 (m+2) b (x+10^m*a)
    (by simpa using hb) hxb
  rw [reverse_blocks m 2 x a hx (by simpa using ha)] at q
  rw [show 2+(m+2)=m+4 by omega,Nat.pow_add] at q
  simpa [cap,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using q

theorem cap_lt (m a x b : Nat) (ha:a<100)
    (hx:x<10^m) (hb:b<100) : cap m a x b<10^(m+4) := by
  have hu:=Nat.mul_le_mul_left (10^m) (show a≤99 by omega)
  rw [Nat.pow_add]
  unfold cap
  simp only [show (10:Nat)^4=10000 by decide]
  omega

theorem nonpal_C (m a x b : Nat) (ha:0<a) (ha':a<10)
    (hx:x<10^m) (hb:b<10) (hne:a≠b) :
    ¬ Palindrome (C m a x b) := by
  intro h
  unfold Palindrome at h
  rw [reverse_C m a x b ha ha' hx hb] at h
  unfold C at h
  omega

-- Exact five-clock arithmetic with all containing widths explicit.
theorem five_steps (m k s t v w : Nat)
    (hk:k<10^m) (hs:s<10^m) (ht:t<10^m)
    (hv:v<10^m) (hw:w<10^m)
    (h1:s=k+R m k) (h2:t=s+R m s)
    (h3:t+R m t=10^m+v) (h4:v+R m v=10^m+w) :
    step (C m 1 k 0)=C m 1 s 1 ∧
    step (C m 1 s 1)=C m 2 t 2 ∧
    step (C m 2 t 2)=C m 5 v 4 ∧
    step (C m 5 v 4)=C (m+1) 1 w 9 ∧
    step (C (m+1) 1 w 9)=C (m+2) 1 (w+10*R m w+1) 0 := by
  have hp:0<10^m := Nat.pow_pos (by decide)
  have hwide:w<10^(m+1) := by rw [Nat.pow_succ]; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [step_C _ _ _ _ (by decide) (by decide) hk (by decide), ←h1]
    unfold C
    omega
  · rw [step_C _ _ _ _ (by decide) (by decide) hs (by decide), ←h2]
    unfold C
    omega
  · rw [step_C _ _ _ _ (by decide) (by decide) ht (by decide), h3]
    unfold C
    omega
  · rw [step_C _ _ _ _ (by decide) (by decide) hv (by decide),h4]
    unfold C
    rw [Nat.pow_succ]
    omega
  · have hr:R (m+1) w=10*R m w:=by simpa using reverse_high_zeros m 1 w hw
    rw [step_C _ _ _ _ (by decide) (by decide) hwide (by decide), hr]
    unfold C
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega

def A (m h : Nat) := h+R m h
def B (m h : Nat) := A m h+R m (A m h)
def V (m h : Nat) := B m h-10^m
def Y (m h : Nat) := V m h+R m (V m h)+1
def D (m h : Nat) := Y m h+R m (Y m h)+1
def delta (m h : Nat) := D m h/10^m
def E (m h : Nat) := D m h%10^m
def nextH (m h : Nat) :=
  (5+delta m h)*10^m + E m h + 10*R m (E m h) + 6+delta m h

theorem whole_return (m h : Nat)
    (hh:h<10^m) (ha:A m h<10^m) (hb:10^m≤B m h)
    (hy:Y m h<10^m) :
    nextH m h<10^(m+2) ∧
    orbit (whole m h) 5=whole (m+2) (nextH m h) ∧
    (A m h≠R m (A m h) → ∀ j, j<5 → ¬Palindrome (orbit (whole m h) j)) := by
  let k:=cap m 4 h 4
  let s:=cap m 44 (A m h) 44
  let t:=cap m 89 (V m h) 88
  let v:=cap m 77 (Y m h) 86
  let w:=cap m (45+delta m h) (E m h) 63
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hv:V m h<10^m := by
    have hr:=paddedReverse_lt m (A m h)
    unfold V B
    omega
  have hd:D m h<2*10^m := by
    have hr:=paddedReverse_lt m (Y m h)
    unfold D
    omega
  have hδ:delta m h≤1 := by
    unfold delta
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  have he:E m h<10^m := Nat.mod_lt _ hp
  have hde:E m h+10^m*delta m h=D m h:=Nat.mod_add_div _ _
  have hrE:=paddedReverse_lt m (E m h)
  have hmδ:delta m h *10^m≤10^m:=by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (10^m) hδ
  have hn:nextH m h<10^(m+2) := by
    unfold nextH
    rw [Nat.pow_add,Nat.add_mul]
    simp only [show (10:Nat)^2=100 by decide]
    omega
  have hk:k<10^(m+4):=cap_lt _ _ _ _ (by decide) hh (by decide)
  have hs:s<10^(m+4):=cap_lt _ _ _ _ (by decide) ha (by decide)
  have ht:t<10^(m+4):=cap_lt _ _ _ _ (by decide) hv (by decide)
  have hv':v<10^(m+4):=cap_lt _ _ _ _ (by decide) hy (by decide)
  have hw:w<10^(m+4):=cap_lt _ _ _ _ (by omega) he (by decide)
  have rk:R (m+4) k=cap m 40 (R m h) 40 := by
    unfold k
    rw [reverse_cap m 4 h 4 (by decide) hh (by decide)]
    rfl
  have rs:R (m+4) s=cap m 44 (R m (A m h)) 44 := by
    unfold s
    rw [reverse_cap m 44 (A m h) 44 (by decide) ha (by decide)]
    rfl
  have rt:R (m+4) t=cap m 88 (R m (V m h)) 98 := by
    unfold t
    rw [reverse_cap m 89 (V m h) 88 (by decide) hv (by decide)]
    rfl
  have rv:R (m+4) v=cap m 68 (R m (Y m h)) 77 := by
    unfold v
    rw [reverse_cap m 77 (Y m h) 86 (by decide) hy (by decide)]
    rfl
  have rw':R (m+4) w=cap m 36 (R m (E m h)) (54+10*delta m h) := by
    unfold w
    rw [reverse_cap m (45+delta m h) (E m h) 63 (by omega) he (by decide)]
    have hz:delta m h=0∨delta m h=1:=by omega
    rcases hz with h0|h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  have hpow:10^(m+4)=10000*10^m:=by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have h1:s=k+R (m+4) k := by
    rw [rk]
    unfold s k cap A
    omega
  have h2:t=s+R (m+4) s := by
    rw [rs]
    unfold t s cap
    have he':V m h+10^m=B m h:=Nat.sub_add_cancel hb
    change V m h+10^m=A m h+R m (A m h) at he'
    omega
  have h3:t+R (m+4) t=10^(m+4)+v := by
    rw [rt,hpow]
    unfold t v cap Y
    omega
  have h4:v+R (m+4) v=10^(m+4)+w := by
    rw [rv,hpow]
    have heq:=hde
    change E m h+10^m*delta m h=Y m h+R m (Y m h)+1 at heq
    unfold v w cap
    simp only [Nat.mul_add]
    omega
  have h5: w+10*R (m+4) w+1=cap (m+2) 4 (nextH m h) 4 := by
    rw [rw']
    unfold w cap nextH
    simp only [Nat.pow_add,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,show (10:Nat)^2=100 by decide]
    rw [Nat.mul_comm (delta m h) (10^m)]
    omega
  obtain ⟨e1,e2,e3,e4,e5⟩ :=
    five_steps (m+4) k s t v w hk hs ht hv' hw h1 h2 h3 h4
  have bnd0:¬Palindrome (C (m+4) 1 k 0):=nonpal_C _ _ _ _ (by decide) (by decide) hk (by decide) (by decide)
  have bnd2:¬Palindrome (C (m+4) 2 t 2):=by
    intro hbad
    unfold Palindrome at hbad
    rw [reverse_C _ _ _ _ (by decide) (by decide) ht (by decide),rt] at hbad
    unfold C t cap at hbad
    omega
  have bnd3:¬Palindrome (C (m+4) 5 v 4):=nonpal_C _ _ _ _ (by decide) (by decide) hv' (by decide) (by decide)
  have bnd4:¬Palindrome (C ((m+4)+1) 1 w 9):=nonpal_C _ _ _ _ (by decide) (by decide)
    (by rw [Nat.pow_succ]; omega) (by decide) (by decide)
  refine ⟨hn,?_,?_⟩
  · unfold whole
    change step (step (step (step (step (C (m+4) 1 k 0)))))=_
    rw [e1,e2,e3,e4,e5,h5]
  · intro hsafe j hj
    have bnd1:¬Palindrome (C (m+4) 1 s 1):=by
      intro hbad
      unfold Palindrome at hbad
      rw [reverse_C _ _ _ _ (by decide) (by decide) hs (by decide),rs] at hbad
      unfold C s cap at hbad
      omega
    have casesj:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases casesj with rfl|rfl|rfl|rfl|rfl
    · exact bnd0
    · change ¬Palindrome (step (C (m+4) 1 k 0))
      rw [e1]; exact bnd1
    · change ¬Palindrome (step (step (C (m+4) 1 k 0)))
      rw [e1,e2]; exact bnd2
    · change ¬Palindrome (step (step (step (C (m+4) 1 k 0))))
      rw [e1,e2,e3]; exact bnd3
    · change ¬Palindrome (step (step (step (step (C (m+4) 1 k 0)))))
      rw [e1,e2,e3,e4]; exact bnd4

theorem orbit_add_local (n a b : Nat) :
    orbit n (a+b)=orbit (orbit n a) b := by
  induction b with
  | zero => simp [orbit]
  | succ b ih =>
    change step (orbit n (a+b))=step (orbit (orbit n a) b)
    rw [ih]

theorem existence_of_H_path (m : Nat) (h : Nat→Nat)
    (hb:∀ t,h t<10^(m+2*t))
    (ha:∀ t,A (m+2*t) (h t)<10^(m+2*t))
    (hB:∀ t,10^(m+2*t)≤B (m+2*t) (h t))
    (hy:∀ t,Y (m+2*t) (h t)<10^(m+2*t))
    (hs:∀ t,A (m+2*t) (h t)≠R (m+2*t) (A (m+2*t) (h t)))
    (hr:∀ t,h (t+1)=nextH (m+2*t) (h t)) :
    DecimalLychrelExistence := by
  have he:∀t,orbit (whole m (h 0)) (5*t)=whole (m+2*t) (h t):=by
    intro t
    induction t with
    | zero => simp [orbit]
    | succ t ih =>
      rw [show 5*(t+1)=5*t+5 by omega,orbit_add_local,ih]
      have z:=(whole_return (m+2*t) (h t) (hb t) (ha t) (hB t) (hy t)).2.1
      rw [z,←hr t,show m+2*t+2=m+2*(t+1) by omega]
  refine ⟨whole m (h 0),?_⟩
  intro j
  rw [show j=5*(j/5)+j%5 by omega,orbit_add_local,he]
  exact (whole_return _ _ (hb (j/5)) (ha (j/5)) (hB (j/5)) (hy (j/5))).2.2
    (hs (j/5)) _ (Nat.mod_lt _ (by decide))

#print axioms Fusion196.WholeGGFFF.existence_of_H_path
#print axioms Fusion196.WholeGGFFF.five_steps
#print axioms Fusion196.WholeGGFFF.whole_return
end Fusion196.WholeGGFFF
