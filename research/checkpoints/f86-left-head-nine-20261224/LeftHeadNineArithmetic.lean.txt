import Std

namespace PeriodicCapReturn.LeftHeadNine
set_option Elab.async false
set_option maxRecDepth 256
set_option maxHeartbeats 4000000

/-- Five possible shared head/carry traces across actual phases9 through15.
The last four entries are the actual suffix exits at9,11,13,15. -/
def Trace (a9 a10 a11 a12 a13 a14 a15 b9 b11 b13 b15 : Nat) : Prop :=
  [a9,a10,a11,a12,a13,a14,a15,b9,b11,b13,b15] ∈
    [[11,3,9,0,2,4,11,0,1,0,1],
     [12,5,11,4,6,13,11,0,1,1,1],
     [14,9,16,13,6,13,11,0,0,1,1],
     [15,12,9,0,2,4,11,1,1,0,1],
     [16,14,11,4,6,13,11,1,1,1,1]]

private theorem cut15 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : a%10+(a+b)%10=3) :
    a=11 ∧ b=1 := by
  by_cases h : a<10 <;> omega

private theorem shift14 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (he : 11=a%10+7+(a+b)/10) : a=4 ∨ a=13 := by
  by_cases h : a<9
  · rw [Nat.mod_eq_of_lt (show a<10 by omega),
      Nat.div_eq_of_lt (show a+b<10 by omega)] at he
    omega
  · by_cases h' : a=9
    · subst a
      have hbb : b=0 ∨ b=1 := by omega
      rcases hbb with rfl|rfl <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+b)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : a%10=a-10 := by
        rw [Nat.mod_eq_sub_mod hlo,Nat.mod_eq_of_lt (show a-10<10 by omega)]
      rw [hd,hm] at he
      omega

private theorem shift12zero (a b : Nat) (ha : a≤18) (hb : b≤1)
    (he : 2=a%10+2+(a+b)/10) : a=0 := by
  by_cases h : a<9
  · rw [Nat.mod_eq_of_lt (show a<10 by omega),
      Nat.div_eq_of_lt (show a+b<10 by omega)] at he
    omega
  · by_cases h' : a=9
    · subst a
      have hbb : b=0 ∨ b=1 := by omega
      rcases hbb with rfl|rfl <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+b)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : a%10=a-10 := by
        rw [Nat.mod_eq_sub_mod hlo,Nat.mod_eq_of_lt (show a-10<10 by omega)]
      rw [hd,hm] at he
      omega

private theorem shift12six (a b : Nat) (ha : a≤18) (hb : b≤1)
    (he : 6=a%10+2+(a+b)/10) : a=4 ∨ a=13 := by
  by_cases h : a<9
  · rw [Nat.mod_eq_of_lt (show a<10 by omega),
      Nat.div_eq_of_lt (show a+b<10 by omega)] at he
    omega
  · by_cases h' : a=9
    · subst a
      have hbb : b=0 ∨ b=1 := by omega
      rcases hbb with rfl|rfl <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+b)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : a%10=a-10 := by
        rw [Nat.mod_eq_sub_mod hlo,Nat.mod_eq_of_lt (show a-10<10 by omega)]
      rw [hd,hm] at he
      omega

private theorem shift10nine (a b : Nat) (ha : a≤18) (hb : b≤1)
    (he : 9=a%10+6+(a+b)/10) : a=3 ∨ a=12 := by
  by_cases h : a<9
  · rw [Nat.mod_eq_of_lt (show a<10 by omega),
      Nat.div_eq_of_lt (show a+b<10 by omega)] at he
    omega
  · by_cases h' : a=9
    · subst a
      have hbb : b=0 ∨ b=1 := by omega
      rcases hbb with rfl|rfl <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+b)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : a%10=a-10 := by
        rw [Nat.mod_eq_sub_mod hlo,Nat.mod_eq_of_lt (show a-10<10 by omega)]
      rw [hd,hm] at he
      omega

private theorem shift10eleven (a b : Nat) (ha : a≤18) (hb : b≤1)
    (he : 11=a%10+6+(a+b)/10) : a=5 ∨ a=14 := by
  by_cases h : a<9
  · rw [Nat.mod_eq_of_lt (show a<10 by omega),
      Nat.div_eq_of_lt (show a+b<10 by omega)] at he
    omega
  · by_cases h' : a=9
    · subst a
      have hbb : b=0 ∨ b=1 := by omega
      rcases hbb with rfl|rfl <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+b)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : a%10=a-10 := by
        rw [Nat.mod_eq_sub_mod hlo,Nat.mod_eq_of_lt (show a-10<10 by omega)]
      rw [hd,hm] at he
      omega

private theorem shift10sixteen (a b : Nat) (ha : a≤18) (hb : b≤1)
    (he : 16=a%10+6+(a+b)/10) : a=9 ∧ b=1 := by
  by_cases h : a<9
  · rw [Nat.mod_eq_of_lt (show a<10 by omega),
      Nat.div_eq_of_lt (show a+b<10 by omega)] at he
    omega
  · by_cases h' : a=9
    · subst a
      have hbb : b=0 ∨ b=1 := by omega
      rcases hbb with rfl|rfl <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+b)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : a%10=a-10 := by
        rw [Nat.mod_eq_sub_mod hlo,Nat.mod_eq_of_lt (show a-10<10 by omega)]
      rw [hd,hm] at he
      omega

private theorem zero4 (a b : Nat) (hb : b≤1)
    (hp : (a+b)/10=0) (he : 4=a%10+(a+b)%10) : a=2 ∧ b=0 := by
  omega

private theorem zero13 (a b : Nat) (hb : b≤1)
    (hp : (a+b)/10=0) (he : 13=a%10+(a+b)%10) : a=6 ∧ b=1 := by
  omega

private theorem high0 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 0=(a+1)%10+(a+b)%10) : a=9 ∧ b=1 := by
  by_cases h : a<10 <;> omega

private theorem high4 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 4=(a+1)%10+(a+b)%10) : a=11 ∧ b=1 := by
  by_cases h : a<10 <;> omega

private theorem high13 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 13=(a+1)%10+(a+b)%10) : a=16 ∧ b=0 := by
  by_cases h : a<10 <;> omega

private theorem high3 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 3=(a+1)%10+(a+b)%10) : a=11 ∧ b=0 := by
  by_cases h : a<10 <;> omega

private theorem high12 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 12=(a+1)%10+(a+b)%10) : a=15 ∧ b=1 := by
  by_cases h : a<10 <;> omega

private theorem high5 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 5=(a+1)%10+(a+b)%10) : a=12 ∧ b=0 := by
  by_cases h : a<10 <;> omega

private theorem high14 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 14=(a+1)%10+(a+b)%10) : a=16 ∧ b=1 := by
  by_cases h : a<10 <;> omega

private theorem high9 (a b : Nat) (ha : a≤18) (hb : b≤1)
    (hp : (a+b)/10=1) (he : 9=(a+1)%10+(a+b)%10) : a=14 ∧ b=0 := by
  by_cases h : a<10 <;> omega

/-- Necessary arithmetic only. In the physical adapter each b is the
reverse normalization exit of that same row's actual suffix. -/
theorem trace_of_equations
    (a9 a10 a11 a12 a13 a14 a15 b9 b10 b11 b12 b13 b14 b15 : Nat)
    (ha9 : a9≤18) (ha10 : a10≤18) (ha11 : a11≤18)
    (ha12 : a12≤18) (ha13 : a13≤18) (ha14 : a14≤18) (ha15 : a15≤18)
    (hb9 : b9≤1) (hb10 : b10≤1) (hb11 : b11≤1)
    (hb12 : b12≤1) (hb13 : b13≤1) (hb14 : b14≤1) (hb15 : b15≤1)
    (p9 : (a9+b9)/10=1)
    (e9 : a10=(a9+1)%10+(a9+b9)%10)
    (e10 : a11=a10%10+6+(a10+b10)/10)
    (p11 : (a11+b11)/10=1)
    (e11 : a12=(a11+1)%10+(a11+b11)%10)
    (e12 : a13=a12%10+2+(a12+b12)/10)
    (p13 : (a13+b13)/10=0)
    (e13 : a14=a13%10+(a13+b13)%10)
    (e14 : a15=a14%10+7+(a14+b14)/10)
    (p15 : (a15+b15)/10=1)
    (e15 : a15%10+(a15+b15)%10=3) :
    Trace a9 a10 a11 a12 a13 a14 a15 b9 b11 b13 b15 ∧
      (a9=14 → b10=1) := by
  have h15 : a15=11 ∧ b15=1 := cut15 a15 b15 ha15 hb15 p15 e15
  rcases h15 with ⟨rfl,rfl⟩
  have h14 : a14=4 ∨ a14=13 := shift14 a14 b14 ha14 hb14 e14
  rcases h14 with rfl|rfl
  · have h13 : a13=2 ∧ b13=0 := zero4 a13 b13 hb13 p13 e13
    rcases h13 with ⟨rfl,rfl⟩
    have h12 : a12=0 := shift12zero a12 b12 ha12 hb12 e12
    rcases h12 with rfl
    have h11 : a11=9 ∧ b11=1 := high0 a11 b11 ha11 hb11 p11 e11
    rcases h11 with ⟨rfl,rfl⟩
    have h10 : a10=3 ∨ a10=12 := shift10nine a10 b10 ha10 hb10 e10
    rcases h10 with rfl|rfl
    · have h9 : a9=11 ∧ b9=0 := high3 a9 b9 ha9 hb9 p9 e9
      rcases h9 with ⟨rfl,rfl⟩
      simp [Trace]
    · have h9 : a9=15 ∧ b9=1 := high12 a9 b9 ha9 hb9 p9 e9
      rcases h9 with ⟨rfl,rfl⟩
      simp [Trace]
  · have h13 : a13=6 ∧ b13=1 := zero13 a13 b13 hb13 p13 e13
    rcases h13 with ⟨rfl,rfl⟩
    have h12 : a12=4 ∨ a12=13 := shift12six a12 b12 ha12 hb12 e12
    rcases h12 with rfl|rfl
    · have h11 : a11=11 ∧ b11=1 := high4 a11 b11 ha11 hb11 p11 e11
      rcases h11 with ⟨rfl,rfl⟩
      have h10 : a10=5 ∨ a10=14 := shift10eleven a10 b10 ha10 hb10 e10
      rcases h10 with rfl|rfl
      · have h9 : a9=12 ∧ b9=0 := high5 a9 b9 ha9 hb9 p9 e9
        rcases h9 with ⟨rfl,rfl⟩
        simp [Trace]
      · have h9 : a9=16 ∧ b9=1 := high14 a9 b9 ha9 hb9 p9 e9
        rcases h9 with ⟨rfl,rfl⟩
        simp [Trace]
    · have h11 : a11=16 ∧ b11=0 := high13 a11 b11 ha11 hb11 p11 e11
      rcases h11 with ⟨rfl,rfl⟩
      have h10 : a10=9 ∧ b10=1 := shift10sixteen a10 b10 ha10 hb10 e10
      rcases h10 with ⟨rfl,rfl⟩
      have h9 : a9=14 ∧ b9=0 := high9 a9 b9 ha9 hb9 p9 e9
      rcases h9 with ⟨rfl,rfl⟩
      simp [Trace]

private theorem step16_bounds (a b z c : Nat)
    (ha : a≤18) (hb : b≤1)
    (he : z=a%10+3+(a+b)/10) (hp : (z+c)/10=0) :
    (a≤6 ∨ (10≤a ∧ a≤15)) ∧ 3≤z ∧ z≤9 := by
  have hzlo : 3≤z := by omega
  have hzhi : z≤9 := by omega
  refine ⟨?_,hzlo,hzhi⟩
  by_cases h : a<9
  · omega
  · by_cases h' : a=9 <;> omega

private theorem step17_bounds (a b z : Nat)
    (hal : 3≤a) (hau : a≤9) (hb : b≤1)
    (hp : (a+b)/10=0) (he : z=(a+1)%10+(a+b)%10) :
    7≤z ∧ z≤18 := by
  by_cases h : a=9 <;> omega

private theorem step18_bounds (a b z : Nat)
    (hal : 7≤a) (hau : a≤18) (hb : b≤1)
    (he : z=a%10+3+(a+b)/10) : 4≤z ∧ z≤13 := by
  by_cases h : a<9
  · omega
  · by_cases h' : a=9 <;> omega

/-- The next three physical heads after the phase15 cut have these bounds. -/
theorem after_cut_of_equations
    (a16 a17 a18 a19 b16 b17 b18 : Nat)
    (ha16 : a16≤18) (hb16 : b16≤1) (hb17 : b17≤1) (hb18 : b18≤1)
    (e16 : a17=a16%10+3+(a16+b16)/10)
    (p17 : (a17+b17)/10=0)
    (e17 : a18=(a17+1)%10+(a17+b17)%10)
    (e18 : a19=a18%10+3+(a18+b18)/10) :
    (a16≤6 ∨ (10≤a16 ∧ a16≤15)) ∧
    3≤a17 ∧ a17≤9 ∧ 7≤a18 ∧ a18≤18 ∧ 4≤a19 ∧ a19≤13 := by
  have h16 := step16_bounds a16 b16 a17 b17 ha16 hb16 e16 p17
  have h18 := step17_bounds a17 b17 a18 h16.2.1 h16.2.2 hb17 p17 e17
  have h19 := step18_bounds a18 b18 a19 h18.1 h18.2 hb18 e18
  exact ⟨h16.1,h16.2.1,h16.2.2,h18.1,h18.2,h19.1,h19.2⟩

#print axioms trace_of_equations
#print axioms after_cut_of_equations
end PeriodicCapReturn.LeftHeadNine
