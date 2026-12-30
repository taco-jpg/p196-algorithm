import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveNineReturnAlgebra

namespace W20ScalarT240.Terminal57FiveFifteenNineClosed
open Terminal76Boundary Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem twelve_nine : ∀ y : Fin 19, ∀ e : Fin 2,
    (y.val+e.val)/10=1 →
    (Terminal55SevenFifth.row56 9 y e).getD 4 0=5 →
    y.val=12 ∧ e.val=1 := by
  decide +kernel

private theorem twelve_fourteen : ∀ y : Fin 19, ∀ e : Fin 2,
    (y.val+e.val)/10=1 →
    (Terminal55SevenFifth.row56 14 y e).getD 4 0=5 →
    y.val=12 ∧ e.val=0 := by
  decide +kernel

theorem incoming_twelve (m : Nat) (y : Fin 19) (e : Fin 2)
    (hm : m=9 ∨ m=14) (source : (y.val+e.val)/10=1)
    (fifth : (Terminal55SevenFifth.row56 m y e).getD 4 0=5) :
    y.val=12 ∧ ((m=9 ∧ e.val=1) ∨ (m=14 ∧ e.val=0)) := by
  rcases hm with rfl | rfl
  · have h := twelve_nine y e source fifth
    exact ⟨h.1,Or.inl ⟨rfl,h.2⟩⟩
  · have h := twelve_fourteen y e source fifth
    exact ⟨h.1,Or.inr ⟨rfl,h.2⟩⟩

def U56 (z a : Nat) : Nat := (z+1)%10+(z+a)%10

def source56 (m : Nat) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 55 [7,6,7,m,12,z.val] a.val).take 6

private theorem source56_nine : ∀ z : Fin 19, ∀ a : Fin 2,
    (z.val+a.val)/10=1 →
    source56 9 z a=[14,12,15,9,5,U56 z.val a.val] := by
  decide +kernel

private theorem source56_fourteen : ∀ z : Fin 19, ∀ a : Fin 2,
    (z.val+a.val)/10=0 →
    source56 14 z a=[14,12,15,9,5,U56 z.val a.val] := by
  decide +kernel

theorem source56_shape (m e : Nat) (z : Fin 19) (a : Fin 2)
    (seed : (m=9 ∧ e=1) ∨ (m=14 ∧ e=0))
    (port : (z.val+a.val)/10=e) :
    source56 m z a=[14,12,15,9,5,U56 z.val a.val] := by
  rcases seed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact source56_nine z a port
  · exact source56_fourteen z a port

theorem U56_bound (z a : Nat) : U56 z a≤18 := by
  have h1 := Nat.mod_lt (z+1) (by decide : 0<10)
  have h2 := Nat.mod_lt (z+a) (by decide : 0<10)
  unfold U56
  omega

def moving57 (u b : Nat) : List Nat :=
  (step 56 [14,12,15,9,5,u] b).take 5

theorem moving57_fifth (u b : Nat) :
    (moving57 u b).getD 4 0=u%10+(5+(u+b)/10)%10 := by
  rfl

theorem incoming_sixth_cases (u b : Nat) (hu : u≤18) (hb : b≤1)
    (image : (moving57 u b).getD 4 0=9) : u=4 ∨ u=13 := by
  rw [moving57_fifth] at image
  have hq : (u+b)/10≤1 := by omega
  omega

theorem source_four_cases (m e z a : Nat)
    (seed : (m=9 ∧ e=1) ∨ (m=14 ∧ e=0))
    (hz : z≤18) (ha : a≤1) (port : (z+a)/10=e)
    (image : U56 z a=4) :
    (m=9 ∧ z=11 ∧ a=1) ∨ (m=14 ∧ z=1 ∧ a=1) := by
  unfold U56 at image
  rcases seed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem sixth_not_physical (u : Nat) (h : u=4 ∨ u=13)
    (physical : u∈[14,2,8]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at physical
  omega

theorem fourth_nine_source (x B L : Nat)
    (hx : x≤18) (hB : B≤1) (hL : L=0 ∨ L=1)
    (image : (x+L)%10+(6+9*L+(x+B)/10)%10=9) :
    x=3 ∨ x=12 := by
  have hq : (x+B)/10=0 ∨ (x+B)/10=1 := by omega
  rcases hL with rfl | rfl <;>
    rcases hq with hq | hq <;>
    simp only [hq] at image <;> omega

theorem twelve_fifth_source_fourteen (x p C L : Nat)
    (hx : x=8 ∨ x=17) (hp : p≤18) (hC : C≤1) (hL : L≤1)
    (image : (p+(x+L)/10)%10+(x+(p+C)/10)%10=12) :
    p=4 ∨ p=13 := by
  have hB : (p+C)/10=0 ∨ (p+C)/10=1 := by omega
  rcases hx with rfl | rfl
  · have hlow : (8+L)/10=0 := by omega
    rcases hB with hB | hB <;>
      simp only [hlow,hB] at image <;> omega
  · have hlow : (17+L)/10=1 := by omega
    rcases hB with hB | hB <;>
      simp only [hlow,hB] at image <;> omega

theorem incoming_fourteen_twelve_lower (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=14)
    (fifth : (image55 j x p y a).getD 4 0=12) :
    3≤(image55 j x p y a).getD 5 0 := by
  have coords := image55_coordinates j x p y a
  have hC : (y+a)/10≤1 := by omega
  have hB : (p+(y+a)/10)/10≤1 := by omega
  have hL := low3_bound j
  have hLle : low3 j≤1 := by omega
  have four := fourth_fourteen_source x ((p+(y+a)/10)/10) (low3 j)
    hx hB hL (coords.1.symm.trans fourth)
  have five := twelve_fifth_source_fourteen x p ((y+a)/10) (low3 j)
    four hp hC hLle (coords.2.1.symm.trans fifth)
  have reflected : 3≤(p+(y+a)/10)%10 := by
    rcases five with rfl | rfl <;> omega
  rw [coords.2.2]
  omega

theorem twelve_fifth_source_nine (x p C L : Nat)
    (hx : x=3 ∨ x=12) (hp : p≤18) (hC : C≤1) (hL : L≤1)
    (image : (p+(x+L)/10)%10+(x+(p+C)/10)%10=12) :
    p=9 ∨ p=18 := by
  have hB : (p+C)/10=0 ∨ (p+C)/10=1 := by omega
  rcases hx with rfl | rfl
  · have hlow : (3+L)/10=0 := by omega
    rcases hB with hB | hB <;>
      simp only [hlow,hB] at image <;> omega
  · have hlow : (12+L)/10=1 := by omega
    rcases hB with hB | hB <;>
      simp only [hlow,hB] at image <;> omega

theorem incoming_nine_twelve_eleven_source (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=9)
    (fifth : (image55 j x p y a).getD 4 0=12)
    (sixth : (image55 j x p y a).getD 5 0=11) : y=2 ∨ y=11 := by
  have coords := image55_coordinates j x p y a
  have hC : (y+a)/10≤1 := by omega
  have hB : (p+(y+a)/10)/10≤1 := by omega
  have hL := low3_bound j
  have hLle : low3 j≤1 := by omega
  have four := fourth_nine_source x ((p+(y+a)/10)/10) (low3 j)
    hx hB hL (coords.1.symm.trans fourth)
  have five := twelve_fifth_source_nine x p ((y+a)/10) (low3 j)
    four hp hC hLle (coords.2.1.symm.trans fifth)
  have fifthEq := coords.2.1.symm.trans fifth
  have sixthEq := coords.2.2.symm.trans sixth
  have splitC : (y+a)/10=0 ∨ (y+a)/10=1 := by omega
  rcases four with rfl | rfl
  · have low : (3+low3 j)/10=0 := by omega
    rcases five with rfl | rfl <;>
      rcases splitC with splitC | splitC <;>
      simp only [low,splitC] at fifthEq sixthEq <;> omega
  · have low : (12+low3 j)/10=1 := by omega
    rcases five with rfl | rfl <;>
      rcases splitC with splitC | splitC <;>
      simp only [low,splitC] at fifthEq sixthEq <;> omega

def image55next (j : Fin 3) (x p y t b : Nat) : List Nat :=
  (step 54 (source54 j x p y ++ [t]) b).take 7

theorem image55next_seventh (j : Fin 3) (x p y t b : Nat) :
    (image55next j x p y t b).getD 6 0 =
      (t+(norm (source54 j x p y) (leftLow 54 (cut 54))).2)%10+
      (y+(t+b)/10)%10 := by
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hj with hj | hj | hj
  · have he : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have he : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have he : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem image55next_upper (j : Fin 3) (x p y a t b : Nat)
    (hy : y=2 ∨ y=11) (ha : a≤1) (port : (t+b)/10=a) :
    (image55next j x p y t b).getD 6 0≤12 := by
  rw [image55next_seventh,port]
  have low := Nat.mod_lt
    (t+(norm (source54 j x p y) (leftLow 54 (cut 54))).2) (by decide : 0<10)
  rcases hy with rfl | rfl <;> omega

def narrow56 (t a : Nat) : List Nat :=
  (step 55 [7,6,7,9,12,11,t] a).take 7

theorem narrow56_seventh (t a : Nat) :
    (narrow56 t a).getD 6 0=(t+1)%10+(t+a)%10 := by
  rfl

theorem narrow56_upper (t a : Nat) (ht : t≤12) (ha : a≤1)
    (port : (t+a)/10=1) : (narrow56 t a).getD 6 0≤6 := by
  rw [narrow56_seventh]
  omega

def reflected57 (u r d : Nat) : List Nat :=
  (step 56 [14,12,15,9,5,u,r] d).take 6

theorem reflected57_sixth (u r d : Nat) :
    (reflected57 u r d).getD 5 0=(r+u/10)%10+(u+(r+d)/10)%10 := by
  rfl

theorem reflected57_four_upper (r d : Nat) (hr : r≤6) (hd : d≤1) :
    (reflected57 4 r d).getD 5 0≤10 := by
  rw [reflected57_sixth]
  omega

theorem reflected57_thirteen_upper (r d : Nat) (hr : r≤18) (hd : d≤1) :
    (reflected57 13 r d).getD 5 0≤13 := by
  rw [reflected57_sixth]
  have q : (r+d)/10≤1 := by omega
  have low := Nat.mod_lt (r+13/10) (by decide : 0<10)
  omega

def out58 (y a : Nat) : List Nat :=
  (step 57 [8,9,5,15,9,y] a).take 6

theorem out58_shape (y a : Nat) (port : (y+a)/10=1) :
    out58 y a=[16,18,11,11,0,(y+1)%10+(y+a)%10] := by
  change [
    8+(8+(9+(5+(15+(9+(y+a)/10)/10)/10)/10)/10)%10,
    9+(9+(5+(15+(9+(y+a)/10)/10)/10)/10)%10,
    5+(5+(15+(9+(y+a)/10)/10)/10)%10,
    5+(15+(9+(y+a)/10)/10)%10,
    0+(9+(y+a)/10)%10,
    (y+1)%10+(y+a)%10]=_
  rw [port]

theorem out58_upper (y a : Nat) (hy : y≤13) (ha : a≤1)
    (port : (y+a)/10=1) : (y+1)%10+(y+a)%10≤8 := by
  omega

def out59 (u b : Nat) : List Nat :=
  (step 58 [16,18,11,11,0,u] b).take 6

theorem out59_sixth (u b : Nat) :
    (out59 u b).getD 5 0=(u+0)%10+(0+(u+b)/10)%10 := by
  rfl

theorem out59_upper (u b : Nat) (hu : u≤8) (hb : b≤1) :
    (out59 u b).getD 5 0≤8 := by
  rw [out59_sixth]
  omega

theorem selected_nine (w x a b c r : Nat)
    (h : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=15) (hx : x=9) : a=1 ∧ c=1 := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at h
  omega

theorem remaining_pairs (w x a b c r : Nat)
    (h : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=15) (hne : x≠9) :
    (x,a)∈[(10,0),(14,0),(14,1)] := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

#print axioms incoming_twelve
#print axioms source56_shape
#print axioms incoming_sixth_cases
#print axioms source_four_cases
#print axioms sixth_not_physical
#print axioms incoming_fourteen_twelve_lower
#print axioms incoming_nine_twelve_eleven_source
#print axioms image55next_seventh
#print axioms image55next_upper
#print axioms narrow56_upper
#print axioms reflected57_four_upper
#print axioms reflected57_thirteen_upper
#print axioms out58_shape
#print axioms out58_upper
#print axioms out59_upper
#print axioms selected_nine
#print axioms remaining_pairs
end W20ScalarT240.Terminal57FiveFifteenNineClosed
