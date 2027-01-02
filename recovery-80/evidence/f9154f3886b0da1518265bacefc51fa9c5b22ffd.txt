import CompressedRankBridge

namespace Fusion196.DerivativeAmplitudeReset
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Low-first wrapping by equally wide ordinary decimal blocks. -/
def shell (d l r : Nat) (xs : List Block) : List Block := (d,l)::(xs++[(d,r)])

theorem width_append (xs ys : List Block) : width (xs++ys)=width xs+width ys := by
  induction xs with
  | nil => simp [width]
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    simp [width,ih,Nat.add_assoc]
theorem scale_append (xs ys : List Block) : scale (xs++ys)=scale xs*scale ys := by
  rw [scale_eq,scale_eq,scale_eq,width_append,Nat.pow_add]
theorem num_append (xs ys : List Block) : num (xs++ys)=num xs+scale xs*num ys := by
  induction xs with
  | nil => simp [num,scale]
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    simp only [List.cons_append,num,scale,ih,Nat.mul_add,Nat.mul_assoc]
    omega
theorem back_append (xs ys : List Block) :
    backwards (xs++ys)=backwards ys+scale ys*backwards xs := by
  induction xs with
  | nil => simp [backwards]
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    simp only [List.cons_append,backwards,ih,scale_append,Nat.mul_add]
    ac_rfl
theorem bound_append (xs ys : List Block) (hx : Bounded xs) (hy : Bounded ys) :
    Bounded (xs++ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    exact ⟨hx.1, ih hx.2⟩
theorem full_append (xs ys : List Block) (hx : Bounded xs) (hy : Full ys) :
    Full (xs++ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rcases x with ⟨m,a⟩
    exact full_cons m a (xs++ys) hx.1 (ih hx.2)

theorem shell_width (d l r : Nat) (xs : List Block) :
    width (shell d l r xs)=d+width xs+d := by
  simp [shell,width,width_append,Nat.add_assoc]
theorem shell_num (d l r : Nat) (xs : List Block) :
    num (shell d l r xs)=l+10^d*num xs+10^(d+width xs)*r := by
  simp [shell,num,num_append,scale_eq,Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
theorem shell_back (d l r : Nat) (xs : List Block) :
    backwards (shell d l r xs)=
      paddedReverse d r+10^d*backwards xs+10^(d+width xs)*paddedReverse d l := by
  simp [shell,backwards,back_append,scale_append,scale_eq,width_append,width,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem shell_bound (d l r : Nat) (xs : List Block)
    (hl : l<10^d) (hr : r<10^d) (hx : Bounded xs) :
    Bounded (shell d l r xs) := by
  exact ⟨hl,bound_append xs _ hx ⟨hr,True.intro⟩⟩

structure Same (xs ys : List Block) : Prop where
  width_eq : width xs=width ys
  leftBound : Bounded xs
  rightBound : Bounded ys
  sum_eq : num xs+backwards xs=num ys+backwards ys

theorem same_single (d a : Nat) (ha : a<10^d) : Same [(d,a)] [(d,a)] :=
  ⟨rfl,⟨ha,True.intro⟩,⟨ha,True.intro⟩,rfl⟩

theorem shell_same (d l r l' r' : Nat) (xs ys : List Block)
    (hl : l<10^d) (hr : r<10^d) (hl' : l'<10^d) (hr' : r'<10^d)
    (he : l+paddedReverse d r=l'+paddedReverse d r')
    (he' : r+paddedReverse d l=r'+paddedReverse d l')
    (hs : Same xs ys) : Same (shell d l r xs) (shell d l' r' ys) := by
  refine ⟨?_,shell_bound _ _ _ _ hl hr hs.leftBound,
    shell_bound _ _ _ _ hl' hr' hs.rightBound,?_⟩
  · simp [shell_width,hs.width_eq]
  · rw [shell_num,shell_num,shell_back,shell_back,hs.width_eq]
    have h1 := congrArg (fun t : Nat => 10^d*t) hs.sum_eq
    have h2 := congrArg (fun t : Nat => 10^(d+width ys)*t) he'
    simp only [Nat.mul_add] at h1 h2
    omega

def lo (star : Bool) : Nat := if star then 3400 else 6623
def hi (star : Bool) : Nat := if star then 6599 else 3376
def clo (star : Bool) : Nat := if star then 3400 else 6611
def chi (star : Bool) : Nat := if star then 2399 else 1276
def amp (star : Bool) : Nat := if star then 6600 else 3377
def nine (h : Nat) := 10^h-1
def stock (h : Nat) : List Block := [(h,nine h)]
def gap (g : Nat) : List Block := [(g,0)]

theorem normal_shell (xs ys : List Block) (hs : Same xs ys) :
    Same (shell 4 (lo false) (hi false) xs) (shell 4 (lo true) (hi true) ys) :=
  shell_same _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hs
theorem flipped_shell (xs ys : List Block) (hs : Same xs ys) :
    Same (shell 4 (hi false) (lo false) xs) (shell 4 (hi true) (lo true) ys) :=
  shell_same _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hs
theorem special_shell (xs ys : List Block) (hs : Same xs ys) :
    Same (shell 4 (clo false) (chi false) xs) (shell 4 (clo true) (chi true) ys) :=
  shell_same _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hs

theorem stock_same (h : Nat) : Same (stock h) (stock h) :=
  same_single _ _ (by have hpos : 0<10^h := Nat.pow_pos (by decide); unfold nine; omega)
theorem gap_same (g : Nat) : Same (gap g) (gap g) :=
  same_single _ _ (Nat.pow_pos (by decide))
theorem stock_shell (h : Nat) (xs ys : List Block) (hs : Same xs ys) :
    Same (shell h (nine h) (nine h) xs) (shell h (nine h) (nine h) ys) := by
  have hb : nine h<10^h := by
    have hpos : 0<10^h := Nat.pow_pos (by decide)
    unfold nine
    omega
  exact shell_same _ _ _ _ _ _ _ hb hb hb hb rfl rfl hs
theorem gap_shell (g : Nat) (xs ys : List Block) (hs : Same xs ys) :
    Same (shell g 0 0 xs) (shell g 0 0 ys) :=
  shell_same _ _ _ _ _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) rfl rfl hs

/-- Every nonempty palindromic run/gap mask with all run and gap lengths >= 4.
Parameters h,g give their extra length beyond four. -/
inductive Shape where
  | single (h : Nat)
  | double (h g : Nat)
  | surround (h g : Nat) (inner : Shape)

def ordinary (b : Bool) : Shape → List Block
  | .single h => shell 4 (lo b) (hi b) (stock h)
  | .double h g => shell 4 (lo b) (hi b)
      (shell h (nine h) (nine h) (shell 4 (hi b) (lo b) (gap g)))
  | .surround h g s => shell 4 (lo b) (hi b)
      (shell h (nine h) (nine h) (shell 4 (hi b) (lo b) (shell g 0 0 (ordinary b s))))

def inside (b : Bool) : Shape → List Block
  | .single h => stock h
  | .double h g => shell h (nine h) (nine h) (shell 4 (hi b) (lo b) (gap g))
  | .surround h g s =>
      shell h (nine h) (nine h) (shell 4 (hi b) (lo b) (shell g 0 0 (ordinary b s)))

def special (b : Bool) (s : Shape) : List Block := shell 4 (clo b) (chi b) (inside b s)

theorem ordinary_same (s : Shape) : Same (ordinary false s) (ordinary true s) := by
  induction s with
  | single h => exact normal_shell _ _ (stock_same h)
  | double h g =>
    exact normal_shell _ _ (stock_shell _ _ _ (flipped_shell _ _ (gap_same g)))
  | surround h g s ih =>
    exact normal_shell _ _ (stock_shell _ _ _ (flipped_shell _ _ (gap_shell _ _ _ ih)))
theorem inside_same (s : Shape) : Same (inside false s) (inside true s) := by
  cases s with
  | single h => exact stock_same h
  | double h g => exact stock_shell _ _ _ (flipped_shell _ _ (gap_same g))
  | surround h g s =>
    exact stock_shell _ _ _ (flipped_shell _ _ (gap_shell _ _ _ (ordinary_same s)))
theorem special_same (s : Shape) : Same (special false s) (special true s) :=
  special_shell _ _ (inside_same s)

/-- Outer complementary caps. j is the number of extra digits beyond two. -/
def outerLo (j : Nat) := 100*nine j+12
def outerHi (j : Nat) := nine j+21*10^j
def word (b : Bool) (j : Nat) (s : Shape) := shell (j+2) (outerLo j) (outerHi j) (special b s)

theorem outer_bounds (j : Nat) :
    outerLo j<10^(j+2) ∧ outerHi j<10^(j+2) ∧ 10^(j+2-1)≤outerHi j := by
  have hp : 0<10^j := Nat.pow_pos (by decide)
  simp only [outerLo,outerHi,nine,Nat.pow_add,show 10^2=100 by decide,
    show j+2-1=j+1 by omega,show 10^1=10 by decide]
  omega

theorem word_same (j : Nat) (s : Shape) : Same (word false j s) (word true j s) := by
  have h:=outer_bounds j
  exact shell_same _ _ _ _ _ _ _ h.1 h.2.1 h.1 h.2.1 rfl rfl (special_same s)
theorem word_full (b : Bool) (j : Nat) (s : Shape) : Full (word b j s) := by
  have h:=outer_bounds j
  have hb : Bounded (special b s) := by
    cases b
    · exact (special_same s).leftBound
    · exact (special_same s).rightBound
  unfold word shell
  exact full_cons _ _ _ h.1
    (full_append _ _ hb (full_single _ _ (by omega) h.2.2 h.2.1))
theorem word_bound (b : Bool) (j : Nat) (s : Shape) : Bounded (word b j s) := by
  cases b
  · exact (word_same j s).leftBound
  · exact (word_same j s).rightBound

theorem outer_reverse (j : Nat) :
    paddedReverse (j+2) (outerLo j)=outerHi j ∧
    paddedReverse (j+2) (outerHi j)=outerLo j := by
  have hp : 0<10^j := Nat.pow_pos (by decide)
  have he : outerLo j = 12+10^2*nine j := by
    simp [outerLo,Nat.add_comm]
  have he' : outerHi j = nine j+10^j*21 := by simp [outerHi,Nat.mul_comm]
  constructor
  · rw [he,show j+2=2+j by omega,reverse_blocks 2 j 12 (nine j) (by decide) (by unfold nine;omega)]
    rw [show paddedReverse 2 12=21 by decide +kernel]
    unfold nine
    rw [reverse_nines]
    simp [outerHi,nine,Nat.mul_comm]
  · rw [he',reverse_blocks j 2 (nine j) 21 (by unfold nine;omega) (by decide)]
    rw [show paddedReverse 2 21=12 by decide +kernel]
    unfold nine
    rw [reverse_nines]
    simp [outerLo,nine,Nat.add_comm]

theorem special_nonpal (b : Bool) (s : Shape) :
    num (special b s) ≠ backwards (special b s) := by
  unfold special
  rw [shell_num,shell_back,Nat.pow_add]
  cases b <;> simp [clo,chi,
    show paddedReverse 4 6611=1166 by decide +kernel,
    show paddedReverse 4 1276=6721 by decide +kernel,
    show paddedReverse 4 3400=43 by decide +kernel,
    show paddedReverse 4 2399=9932 by decide +kernel,
    show 10^4=10000 by decide,Nat.mul_assoc] <;> omega

theorem word_nonpal (b : Bool) (j : Nat) (s : Shape) :
    ¬Palindrome (num (word b j s)) := by
  intro he
  unfold Palindrome at he
  rw [actual_reverse _ (word_bound b j s) (word_full b j s)] at he
  unfold word at he
  rw [shell_num,shell_back,(outer_reverse j).1,(outer_reverse j).2] at he
  have hm : 10^(j+2)*num (special b s)=10^(j+2)*backwards (special b s) := by omega
  have hn := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0<10^(j+2)) hm
  exact special_nonpal b s hn

theorem exact_shared_next (j : Nat) (s : Shape) :
    step (num (word false j s))=step (num (word true j s)) := by
  rw [step,step,actual_reverse _ (word_bound false j s) (word_full false j s),
    actual_reverse _ (word_bound true j s) (word_full true j s)]
  exact (word_same j s).sum_eq

theorem amplitude_reset (j : Nat) (s : Shape) :
    Full (word false j s) ∧ Full (word true j s) ∧
    width (word false j s)=width (word true j s) ∧
    ¬Palindrome (num (word false j s)) ∧ ¬Palindrome (num (word true j s)) ∧
    step (num (word false j s))=step (num (word true j s)) :=
  ⟨word_full false j s,word_full true j s,(word_same j s).width_eq,
    word_nonpal false j s,word_nonpal true j s,exact_shared_next j s⟩

/-- Length of the unpadded active part of the binary mask. -/
def span : Shape → Nat
  | .single h => h+4
  | .double h g => (h+4)+(g+4)+(h+4)
  | .surround h g s => (h+4)+(g+4)+span s+(g+4)+(h+4)

/-- The same underlying mask with 9 in each active digit, so this is 9*S
before inserting the outer j+2 zeros on either side. -/
def mask9 : Shape → Nat
  | .single h => nine (h+4)
  | .double h g => nine (h+4)+10^(h+g+8)*nine (h+4)
  | .surround h g s => nine (h+4)+10^(h+g+8)*mask9 s+
      10^(h+g+8+span s+g+4)*nine (h+4)

theorem ordinary_shell (b : Bool) (s : Shape) :
    ordinary b s = shell 4 (lo b) (hi b) (inside b s) := by
  cases s <;> rfl

theorem width_ordinary (b : Bool) (s : Shape) : width (ordinary b s)=span s+4 := by
  induction s with
  | single h => simp [ordinary,stock,shell_width,width,span]; omega
  | double h g => simp [ordinary,stock,gap,shell_width,width,span]; omega
  | surround h g s ih => simp [ordinary,shell_width,span,ih]; omega

theorem width_inside (b : Bool) (s : Shape) : 4+width (inside b s)=span s := by
  have he:=width_ordinary b s
  rw [ordinary_shell,shell_width] at he
  omega

theorem width_special (b : Bool) (s : Shape) : width (special b s)=span s+4 := by
  unfold special
  rw [shell_width,width_inside]

def run (b : Bool) (h : Nat) := shell 4 (lo b) (hi b) (stock h)
theorem width_run (b : Bool) (h : Nat) : width (run b h)=h+8 := by
  simp [run,stock,shell_width,width]
  omega
theorem width_gap (g : Nat) : width (gap g)=g := by simp [gap,width]
theorem num_gap (g : Nat) : num (gap g)=0 := by simp [gap,num]

theorem num_run (b : Bool) (h : Nat) : num (run b h)=amp b*nine (h+4) := by
  have hpos : 0<10^h := Nat.pow_pos (by decide)
  unfold run
  rw [shell_num]
  cases b <;> simp [stock,num,width,lo,hi,amp,nine,Nat.pow_add,Nat.mul_assoc] <;> omega

theorem ordinary_double (b : Bool) (h g : Nat) :
    ordinary b (.double h g)=run b h++(gap g++run b h) := by
  simp [ordinary,run,stock,gap,shell,List.append_assoc]

theorem ordinary_surround (b : Bool) (h g : Nat) (s : Shape) :
    ordinary b (.surround h g s)=
      run b h++(gap g++(ordinary b s++(gap g++run b h))) := by
  simp [ordinary,run,stock,gap,shell,List.append_assoc]

theorem numeric_ordinary (b : Bool) (s : Shape) :
    num (ordinary b s)=amp b*mask9 s := by
  induction s with
  | single h => exact num_run b h
  | double h g =>
    rw [ordinary_double]
    simp [num_append,num_gap,num_run,scale_eq,width_run,width_gap,mask9,
      Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  | surround h g s ih =>
    rw [ordinary_surround]
    simp [num_append,num_gap,num_run,scale_eq,width_run,width_gap,width_ordinary,ih,mask9,
      Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem special_balance0 (s : Shape) :
    num (special false s)+12+2100*10^(span s)=3377*mask9 s := by
  have he:=numeric_ordinary false s
  rw [ordinary_shell,shell_num,width_inside] at he
  unfold special
  rw [shell_num,width_inside]
  simp [lo,hi,clo,chi,amp] at he ⊢
  omega
theorem special_balance1 (s : Shape) :
    num (special true s)+4200*10^(span s)=6600*mask9 s := by
  have he:=numeric_ordinary true s
  rw [ordinary_shell,shell_num,width_inside] at he
  unfold special
  rw [shell_num,width_inside]
  simp [lo,hi,clo,chi,amp] at he ⊢
  omega

theorem outer_low_balance (j : Nat) : outerLo j+88=10^(j+2) := by
  have hp : 0<10^j := Nat.pow_pos (by decide)
  simp [outerLo,nine,Nat.pow_add]
  omega
theorem outer_high_balance (j : Nat) : outerHi j+1=22*10^j := by
  have hp : 0<10^j := Nat.pow_pos (by decide)
  simp [outerHi,nine]
  omega

def P (j : Nat) (s : Shape) := 10^(j+2+span s+2)
def U (j : Nat) (s : Shape) := 10^(2*(j+2)+span s+2)
def S9 (j : Nat) (s : Shape) := 10^(j+2)*mask9 s

theorem outer_high_scaled (j : Nat) (s : Shape) :
    10^(j+2+(span s+4))*outerHi j+100*P j s=22*U j s := by
  have he:=congrArg (fun t : Nat => 10^(j+2+(span s+4))*t) (outer_high_balance j)
  simp only [Nat.mul_add,Nat.mul_one] at he
  have hp : 10^(j+2+(span s+4))=100*P j s := by
    unfold P
    rw [show j+2+(span s+4)=j+2+span s+2+2 by omega,Nat.pow_add]
    simp [Nat.mul_comm]
  have hx : 10^(j+2+(span s+4))*(22*10^j)=22*U j s := by
    unfold U
    rw [show 2*(j+2)+span s+2 = (j+2+(span s+4))+j by omega]
    simp only [Nat.pow_add]
    ac_rfl
  rw [hx] at he
  rw [hp] at he ⊢
  exact he

theorem scale_special0 (j : Nat) (s : Shape) :
    10^(j+2)*num (special false s)+12*10^(j+2)+21*P j s=3377*S9 j s := by
  have he:=congrArg (fun t : Nat => 10^(j+2)*t) (special_balance0 s)
  simp only [Nat.mul_add] at he
  have hp : 10^(j+2)*(2100*10^(span s))=21*P j s := by
    unfold P
    simp only [Nat.pow_add]
    simp only [show (10^2 : Nat)=100 by decide,show (2100 : Nat)=21*100 by decide]
    ac_rfl
  have he' : 10^(j+2)*(3377*mask9 s)=3377*S9 j s := by unfold S9; ac_rfl
  rw [hp,he'] at he
  omega

theorem scale_special1 (j : Nat) (s : Shape) :
    10^(j+2)*num (special true s)+42*P j s=6600*S9 j s := by
  have he:=congrArg (fun t : Nat => 10^(j+2)*t) (special_balance1 s)
  simp only [Nat.mul_add] at he
  have hp : 10^(j+2)*(4200*10^(span s))=42*P j s := by
    unfold P
    simp only [Nat.pow_add]
    simp only [show (10^2 : Nat)=100 by decide,show (4200 : Nat)=42*100 by decide]
    ac_rfl
  have he' : 10^(j+2)*(6600*mask9 s)=6600*S9 j s := by unfold S9; ac_rfl
  rw [hp,he'] at he
  exact he

/-- Additive-balance form of N4. Here P=10^(m+1-j_actual), U=10^(m+1),
and S9=9*S with j_actual=j+2. -/
theorem N4_balance (j : Nat) (s : Shape) :
    num (word false j s)+121*P j s+11*10^(j+2)+88=
      22*U j s+3377*S9 j s := by
  have h1:=outer_low_balance j
  have h2:=outer_high_scaled j s
  have h3:=scale_special0 j s
  unfold word
  rw [shell_num,width_special]
  omega

/-- Additive-balance form of N4*, the exact same-next representative with
inner coefficient 6600*S9 = 59400*S = 66*(10-1)*(100*S). -/
theorem N4star_balance (j : Nat) (s : Shape) :
    num (word true j s)+142*P j s+88=
      22*U j s+6600*S9 j s+10^(j+2) := by
  have h1:=outer_low_balance j
  have h2:=outer_high_scaled j s
  have h3:=scale_special1 j s
  unfold word
  rw [shell_num,width_special]
  omega

#print axioms N4_balance
#print axioms N4star_balance


#print axioms amplitude_reset
#print axioms exact_shared_next
#print axioms word_nonpal
end Fusion196.DerivativeAmplitudeReset
