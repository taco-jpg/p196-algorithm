import P196.Foundations.LychrelDigitSums
namespace P196.Research.FourRows49Isolated
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem high_q_normalized (r c q : Nat) (hc : c ≤ 1)
    (rh : (r+c)/10=1) (eq : q=r%10+(r+c)%10)
    (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    10 ≤ r ∧ q + 20 = 2*r+c := by
  have r10 : 10 ≤ r := by
    by_cases hr : r < 10
    · have r9 : r=9 := by omega
      have c1 : c=1 := by omega
      simp only [r9,c1,Nat.reduceAdd,Nat.reduceMod] at eq
      omega
    · omega
  have rm : r%10=r-10 := by omega
  have rcm : (r+c)%10=r+c-10 := by omega
  rw [rm,rcm] at eq
  exact ⟨r10,by omega⟩

private theorem high_t_normalized (t b r : Nat) (ht : t≤18) (hb : b≤1)
    (th : (t+b)/10=1) (r10 : 10≤r)
    (er : r=(t+1)%10+(t+b)%10) :
    10 ≤ t ∧ r + 19 = 2*t+b := by
  have t10 : 10≤t := by
    by_cases ht10 : t<10
    · have t9 : t=9 := by omega
      have b1 : b=1 := by omega
      simp only [t9,b1,Nat.reduceAdd,Nat.reduceMod] at er
      omega
    · omega
  have tm : (t+1)%10=t-9 := by omega
  have tbm : (t+b)%10=t+b-10 := by omega
  rw [tm,tbm] at er
  exact ⟨t10,by omega⟩

private theorem low_u_normalized (u a t : Nat) (ha : a≤1)
    (uh : (u+a)/10=0) (t10 : 10≤t)
    (et : t=(u+1)%10+(u+a)%10) :
    u ≤ 8 ∧ t=2*u+1+a := by
  have u8 : u≤8 := by
    by_cases h : u≤8
    · exact h
    · have u9 : u=9 := by omega
      have a0 : a=0 := by omega
      simp only [u9,a0,Nat.reduceAdd,Nat.reduceMod] at et
      omega
  have um : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
  have uam : (u+a)%10=u+a := Nat.mod_eq_of_lt (by omega)
  rw [um,uam] at et
  exact ⟨u8,by omega⟩

private theorem linear_four (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (et : t=2*u+1+a) (er : r+19=2*t+b) (eq : q+20=2*r+c)
    (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=6 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=16 ∧ r=13 ∧ q=6 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=18 ∧ r=17 ∧ q=15 ∧ a=1 ∧ b=0 ∧ c=1) := by
  rcases qs with q1 | q6 | q10 | q15 <;> omega

theorem four_rows (u t r q a b c : Nat)
    (ht : t≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=1) (rh : (r+c)/10=1)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=6 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=16 ∧ r=13 ∧ q=6 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=18 ∧ r=17 ∧ q=15 ∧ a=1 ∧ b=0 ∧ c=1) := by
  obtain ⟨r10,eqn⟩ := high_q_normalized r c q hc rh eq qs
  obtain ⟨t10,ern⟩ := high_t_normalized t b r ht hb th r10 er
  obtain ⟨_,etn⟩ := low_u_normalized u a t ha uh t10 et
  exact linear_four u t r q a b c ha hb hc etn ern eqn qs

#print axioms four_rows
end P196.Research.FourRows49Isolated
