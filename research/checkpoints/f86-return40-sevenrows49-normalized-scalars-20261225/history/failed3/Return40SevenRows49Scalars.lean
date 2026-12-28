import P196.Foundations.LychrelDigitSums
namespace P196.Research.Return40SevenRows49Scalars
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem four_rows (u t r q a b c : Nat)
    (ht : t≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=1) (rh : (r+c)/10=1)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=6 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=16 ∧ r=13 ∧ q=6 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=18 ∧ r=17 ∧ q=15 ∧ a=1 ∧ b=0 ∧ c=1) := by
  have r10 : 10≤r := by
    clear ht ha hb uh th et er
    by_cases rr : r<10
    · have r9 : r=9 := by omega
      have c1 : c=1 := by omega
      simp only [r9,c1,Nat.reduceAdd,Nat.reduceMod] at eq
      omega
    · omega
  have rm : r%10=r-10 := by
    clear ht ha hb hc uh th et er eq qs
    omega
  have rcm : (r+c)%10=r+c-10 := by
    clear ht ha hb hc uh th et er eq qs rm
    omega
  rw [rm,rcm] at eq
  have t10 : 10≤t := by
    clear ht ha hc uh et eq qs rm rcm rh
    by_cases tt : t<10
    · have t9 : t=9 := by omega
      have b1 : b=1 := by omega
      simp only [t9,b1,Nat.reduceAdd,Nat.reduceMod] at er
      omega
    · omega
  have tm : (t+1)%10=t-9 := by
    clear ha hb hc uh th rh et er eq qs rm rcm r10
    omega
  have tbm : (t+b)%10=t+b-10 := by
    clear ht ha hb hc uh rh et er eq qs rm rcm r10 tm
    omega
  rw [tm,tbm] at er
  have u8 : u≤8 := by
    clear ht ha hb hc th rh er eq qs rm rcm r10 tm tbm
    by_cases uu : u≤8
    · exact uu
    · have u9 : u=9 := by omega
      have a0 : a=0 := by omega
      simp only [u9,a0,Nat.reduceAdd,Nat.reduceMod] at et
      omega
  have um : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by
    clear ht ha hb hc uh th rh et er eq qs rm rcm tm tbm r10 t10
    omega)
  have uam : (u+a)%10=u+a := Nat.mod_eq_of_lt (by
    clear ht ha hb hc th rh et er eq qs rm rcm tm tbm r10 t10 um
    omega)
  rw [um,uam] at et
  clear ht uh th rh rm rcm tm tbm um uam
  rcases qs with q1 | q6 | q10 | q15 <;> omega

theorem three_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=10 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=0 ∧ b=0 ∧ c=1) := by
  have rm : r%10=r := Nat.mod_eq_of_lt (by
    clear hu ha hb hc uh th et er eq qs
    omega)
  have rcm : (r+c)%10=r+c := Nat.mod_eq_of_lt (by
    clear hu ha hb hc uh th et er eq qs rm
    omega)
  rw [rm,rcm] at eq
  have t8 : t≤8 := by
    clear hu ha uh et rm rcm rh
    by_cases tt : t≤8
    · exact tt
    · have t9 : t=9 := by omega
      have b0 : b=0 := by omega
      simp only [t9,b0,Nat.reduceAdd,Nat.reduceMod] at er
      omega
  have tm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by
    clear hu ha hb hc uh th rh et er eq qs rm rcm
    omega)
  have tbm : (t+b)%10=t+b := Nat.mod_eq_of_lt (by
    clear hu ha hb hc uh rh et er eq qs rm rcm tm
    omega)
  rw [tm,tbm] at er
  have u10 : 10≤u := by
    clear hu hb th rh rm rcm tm tbm t8
    by_cases uu : u<10
    · have u9 : u=9 := by omega
      have a1 : a=1 := by omega
      simp only [u9,a1,Nat.reduceAdd,Nat.reduceMod] at et
      omega
    · omega
  have um : (u+1)%10=u-9 := by
    clear ha hb hc uh th rh et er eq qs rm rcm tm tbm t8
    omega
  have uam : (u+a)%10=u+a-10 := by
    clear hu ha hb hc th rh et er eq qs rm rcm tm tbm t8 um
    omega
  rw [um,uam] at et
  clear hu uh th rh rm rcm tm tbm um uam
  rcases qs with q1 | q6 | q10 | q15 <;> omega

theorem incoming_cases (p prev u k d : Nat)
    (hp : p≤13) (hprev : prev=5 ∨ prev=6) (hu : u≤11)
    (hd : d≤1) (ek : k=(p+d)/10) (eu : u=p%10+prev+k) :
    (p≤8 ∧ k=0 ∧ u=p+prev) ∨ (10≤p ∧ k=1 ∧ u+10=p+prev+1) := by
  have pcs : p≤8 ∨ p=9 ∨ 10≤p := by omega
  rcases pcs with p8 | p9 | p10
  · have pm : p%10=p := Nat.mod_eq_of_lt (by omega)
    have k0 : k=0 := by omega
    rw [pm,k0] at eu
    exact Or.inl ⟨p8,k0,by omega⟩
  · simp only [p9,Nat.reduceMod] at eu
    omega
  · have pm : p%10=p-10 := by omega
    have k1 : k=1 := by omega
    rw [pm,k1] at eu
    exact Or.inr ⟨p10,k1,by omega⟩

#print axioms four_rows
#print axioms three_rows
#print axioms incoming_cases
end P196.Research.Return40SevenRows49Scalars
