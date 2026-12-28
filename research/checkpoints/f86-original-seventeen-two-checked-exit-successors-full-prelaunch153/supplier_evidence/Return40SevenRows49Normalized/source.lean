import P196.Foundations.LychrelDigitSums
namespace P196.Research.Return40SevenRows49Scalars
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem quotient_one_bounds (x : Nat) (h : x / 10 = 1) :
    10 ≤ x ∧ x < 20 := by omega

private theorem quotient_zero_bound (x : Nat) (h : x / 10 = 0) :
    x < 10 := by omega

private theorem quotient_one_remainder (x : Nat) (h : x / 10 = 1) :
    x % 10 = x - 10 := by
  simp only [Nat.mod_eq_sub_mul_div, h, Nat.mul_one]

private theorem teens_remainder (x : Nat) (lo : 10 ≤ x) (hi : x < 20) :
    x % 10 = x - 10 := by
  rw [Nat.mod_eq_sub_mod lo]
  exact Nat.mod_eq_of_lt (by omega)

private theorem high_output_linear (r c q : Nat) (hc : c ≤ 1)
    (rh : (r+c)/10=1) (eq : q=r%10+(r+c)%10) (qn : q ≠ 9) :
    10 ≤ r ∧ q+20=2*r+c := by
  have bounds := quotient_one_bounds (r+c) rh
  have r9 : 9 ≤ r := by
    clear rh eq qn
    omega
  have rne : r ≠ 9 := by
    intro hr
    have c1 : c=1 := by
      clear rh eq qn
      omega
    have q9 : q=9 := by
      simpa only [hr,c1,Nat.reduceAdd,Nat.reduceMod] using eq
    exact qn q9
  have r10 : 10 ≤ r := by
    clear hc rh eq qn bounds
    omega
  have r20 : r < 20 := by
    clear rh eq qn
    omega
  rw [teens_remainder r r10 r20, quotient_one_remainder (r+c) rh] at eq
  constructor
  · exact r10
  · clear rh qn
    omega

private theorem high_middle_linear (t b r : Nat) (ht : t ≤ 18) (hb : b ≤ 1)
    (th : (t+b)/10=1) (r10 : 10 ≤ r)
    (er : r=(t+1)%10+(t+b)%10) :
    10 ≤ t ∧ r+19=2*t+b := by
  have bounds := quotient_one_bounds (t+b) th
  have t9 : 9 ≤ t := by
    clear th er r10
    omega
  have tne : t ≠ 9 := by
    intro hh
    have b1 : b=1 := by
      clear th er r10
      omega
    have r0 : r=0 := by
      simpa only [hh,b1,Nat.reduceAdd,Nat.reduceMod] using er
    omega
  have t10 : 10 ≤ t := by
    clear th er r10 bounds
    omega
  have lo : 10 ≤ t+1 := by
    clear th er
    omega
  have hi : t+1 < 20 := by
    clear th er
    omega
  rw [teens_remainder (t+1) lo hi, quotient_one_remainder (t+b) th] at er
  constructor
  · exact t10
  · clear th
    omega

private theorem low_input_linear (u a t : Nat) (ha : a ≤ 1)
    (uh : (u+a)/10=0) (t10 : 10 ≤ t)
    (et : t=(u+1)%10+(u+a)%10) :
    u ≤ 8 ∧ t=2*u+1+a := by
  have small := quotient_zero_bound (u+a) uh
  have u9 : u ≤ 9 := by
    clear uh et t10
    omega
  have une : u ≠ 9 := by
    intro hh
    have a0 : a=0 := by
      clear uh et t10
      omega
    have t9 : t=9 := by
      simpa only [hh,a0,Nat.reduceAdd,Nat.reduceMod] using et
    omega
  have u8 : u ≤ 8 := by
    clear uh et t10
    omega
  have us : u+1 < 10 := by
    clear uh et t10
    omega
  rw [Nat.mod_eq_of_lt us, Nat.mod_eq_of_lt small] at et
  constructor
  · exact u8
  · clear uh
    omega

private theorem low_output_linear (r c q : Nat)
    (rh : (r+c)/10=0) (eq : q=r%10+(r+c)%10) :
    r < 10 ∧ q=2*r+c := by
  have small := quotient_zero_bound (r+c) rh
  have rs : r < 10 := by
    clear rh eq
    omega
  rw [Nat.mod_eq_of_lt rs, Nat.mod_eq_of_lt small] at eq
  exact ⟨rs, by omega⟩

private theorem low_middle_linear (t b r : Nat) (hb : b ≤ 1)
    (th : (t+b)/10=0) (r7 : r ≤ 7)
    (er : r=(t+1)%10+(t+b)%10) :
    t ≤ 8 ∧ r=2*t+1+b := by
  have small := quotient_zero_bound (t+b) th
  have t9 : t ≤ 9 := by
    clear th er r7
    omega
  have tne : t ≠ 9 := by
    intro hh
    have b0 : b=0 := by
      clear th er r7
      omega
    have r9 : r=9 := by
      simpa only [hh,b0,Nat.reduceAdd,Nat.reduceMod] using er
    omega
  have t8 : t ≤ 8 := by
    clear th er r7
    omega
  have ts : t+1 < 10 := by
    clear th er r7
    omega
  rw [Nat.mod_eq_of_lt ts, Nat.mod_eq_of_lt small] at er
  exact ⟨t8, by clear th; omega⟩

private theorem high_input_linear (u a t : Nat) (hu : u ≤ 18) (ha : a ≤ 1)
    (uh : (u+a)/10=1) (t1 : 1 ≤ t)
    (et : t=(u+1)%10+(u+a)%10) :
    10 ≤ u ∧ t+19=2*u+a := by
  have bounds := quotient_one_bounds (u+a) uh
  have u9 : 9 ≤ u := by
    clear uh et t1
    omega
  have une : u ≠ 9 := by
    intro hh
    have a1 : a=1 := by
      clear uh et t1
      omega
    have t0 : t=0 := by
      simpa only [hh,a1,Nat.reduceAdd,Nat.reduceMod] using et
    omega
  have u10 : 10 ≤ u := by
    clear uh et t1
    omega
  have lo : 10 ≤ u+1 := by
    clear uh et
    omega
  have hi : u+1 < 20 := by
    clear uh et
    omega
  rw [teens_remainder (u+1) lo hi, quotient_one_remainder (u+a) uh] at et
  exact ⟨u10, by clear uh; omega⟩

theorem four_rows (u t r q a b c : Nat)
    (ht : t≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=1) (rh : (r+c)/10=1)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=6 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=16 ∧ r=13 ∧ q=6 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=18 ∧ r=17 ∧ q=15 ∧ a=1 ∧ b=0 ∧ c=1) := by
  have qn : q ≠ 9 := by
    clear ht ha hb hc uh th rh et er eq
    rcases qs with h | h | h | h <;> omega
  obtain ⟨r10,qline⟩ := high_output_linear r c q hc rh eq qn
  obtain ⟨t10,rline⟩ := high_middle_linear t b r ht hb th r10 er
  obtain ⟨u8,tline⟩ := low_input_linear u a t ha uh t10 et
  clear ht uh th rh et er eq qn
  rcases qs with q1 | q6 | q10 | q15
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem three_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=10 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=0 ∧ b=0 ∧ c=1) := by
  obtain ⟨rsmall,qline⟩ := low_output_linear r c q rh eq
  have r7 : r ≤ 7 := by
    clear hu ha hb uh th rh et er eq
    rcases qs with h | h | h | h <;> omega
  obtain ⟨t8,rline⟩ := low_middle_linear t b r hb th r7 er
  have t1 : 1 ≤ t := by
    clear hu ha uh th rh et er eq
    rcases qs with h | h | h | h <;> omega
  obtain ⟨u10,tline⟩ := high_input_linear u a t hu ha uh t1 et
  clear hu uh th rh et er eq
  rcases qs with q1 | q6 | q10 | q15
  · omega
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem incoming_cases (p prev u k d : Nat)
    (hp : p≤13) (hprev : prev=5 ∨ prev=6) (hu : u≤11)
    (hd : d≤1) (ek : k=(p+d)/10) (eu : u=p%10+prev+k) :
    (p≤8 ∧ k=0 ∧ u=p+prev) ∨ (10≤p ∧ k=1 ∧ u+10=p+prev+1) := by
  have pcs : p≤8 ∨ p=9 ∨ 10≤p := by
    clear hp hprev hu hd ek eu
    omega
  rcases pcs with p8 | p9 | p10
  · have ps : p < 10 := by
      clear hprev hu ek eu
      omega
    have pds : p+d < 10 := by
      clear hprev hu ek eu
      omega
    have k0 : k=0 := ek.trans (Nat.div_eq_of_lt pds)
    rw [Nat.mod_eq_of_lt ps,k0] at eu
    exact Or.inl ⟨p8,k0,eu⟩
  · simp only [p9,Nat.reduceMod] at eu
    clear hp hd ek
    rcases hprev with h | h <;> omega
  · have ps : p < 20 := by
      clear hprev hu ek eu
      omega
    have pdlo : 1*10 ≤ p+d := by
      clear hprev hu ek eu
      omega
    have pdhi : p+d < (1+1)*10 := by
      clear hprev hu ek eu
      omega
    have k1 : k=1 := ek.trans (Nat.div_eq_of_lt_le pdlo pdhi)
    rw [teens_remainder p p10 ps,k1] at eu
    exact Or.inr ⟨p10,k1,by clear ek; omega⟩

#print axioms four_rows
#print axioms three_rows
#print axioms incoming_cases
end P196.Research.Return40SevenRows49Scalars
