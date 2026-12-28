import P196.Foundations.LychrelDigitSums
namespace P196.Research.Return40Column50ExclusionScalars
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem high_three_impossible (u t r a b c : Nat)
    (hu : u≤11) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=1) (rh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10) : False := by
  have u9 : 9≤u := by clear et er th rh; omega
  by_cases he : u=9
  · have a1 : a=1 := by clear et er th rh; omega
    have t9 : t=9 := by simpa only [he,a1,Nat.reduceAdd,Nat.reduceMod] using et
    have b1 : b=1 := by clear et er rh uh; omega
    have r0 : r=0 := by simpa only [t9,b1,Nat.reduceAdd,Nat.reduceMod] using er
    clear et er uh th
    omega
  · have u10 : 10≤u := by clear et er th rh uh; omega
    have um : u%10=u-10 := by
      rw [Nat.mod_eq_sub_mod u10]
      exact Nat.mod_eq_of_lt (by omega)
    have uam : (u+a)%10=u+a-10 := by
      simp only [Nat.mod_eq_sub_mul_div,uh,Nat.mul_one]
    rw [um,uam] at et
    clear er rh uh
    omega

theorem low_three_forces_at_most_one (u t r a b c : Nat)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) : u≤1 := by
  have us : u+a<10 := by clear et er th rh; omega
  have ts : t+b<10 := by clear et er uh rh; omega
  have rs : r<10 := by clear et er uh th; omega
  have tsmall : t<10 := by omega
  rw [Nat.mod_eq_of_lt tsmall,Nat.mod_eq_of_lt ts] at er
  have t4 : t≤4 := by clear et uh th rh; omega
  have une : u≠9 := by
    intro he
    have a0 : a=0 := by clear et er uh th rh; omega
    have t9 : t=9 := by simpa only [he,a0,Nat.reduceAdd,Nat.reduceMod] using et
    omega
  have up : u+1<10 := by clear et er uh th rh; omega
  rw [Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt us] at et
  clear uh th rh er
  omega

theorem low_middle_large_forces_sixteen_or_seventeen (u t r q a b c : Nat)
    (hu : 5≤u) (hc : c≤1) (uh : (u+a)/10=0) (th : (t+b)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=16 ∨ q=17 := by
  have us : u+a<10 := by clear et er eq th; omega
  have ts : t+b<10 := by clear et er eq uh; omega
  have u9 : u=9 := by
    by_cases small : u≤8
    · have up : u+1<10 := by omega
      rw [Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt us] at et
      clear uh th er eq
      omega
    · clear et er eq uh th
      omega
  have a0 : a=0 := by clear et er eq uh th; omega
  have t9 : t=9 := by simpa only [u9,a0,Nat.reduceAdd,Nat.reduceMod] using et
  have b0 : b=0 := by clear et er eq uh th; omega
  have r18 : r=18 := by simpa only [t9,b0,Nat.reduceAdd,Nat.reduceMod] using er
  have cm : (18+c)%10=8+c := by omega
  rw [r18,cm] at eq
  simp only [Nat.reduceMod] at eq
  clear et er uh th
  omega

#print axioms high_three_impossible
#print axioms low_three_forces_at_most_one
#print axioms low_middle_large_forces_sixteen_or_seventeen
end P196.Research.Return40Column50ExclusionScalars
