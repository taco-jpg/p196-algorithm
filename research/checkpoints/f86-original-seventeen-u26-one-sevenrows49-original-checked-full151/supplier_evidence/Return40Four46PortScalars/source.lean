import P196.Foundations.LychrelDigitSums
namespace P196.Research.Return40Four46PortScalars
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem incoming_eleven_small (p u b d : Nat)
    (hp : p≤18) (hlo : 3≤p) (hb : b≤1) (hd : d≤1)
    (he : b=(p+d)/10) (hu : u=(p+1)%10+(11+b)%10) (hs : u≤2) :
    p=9 ∧ ((u=1 ∧ b=0 ∧ d=0) ∨ (u=2 ∧ b=1 ∧ d=1)) := by
  have bCases : b=0 ∨ b=1 := by omega
  rcases bCases with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    have pUpper : p≤9 := by omega
    by_cases small : p≤8
    · rw [Nat.mod_eq_of_lt (show p+1<10 by omega)] at hu
      omega
    · have p9 : p=9 := by omega
      simp only [p9,Nat.reduceAdd,Nat.reduceMod] at hu
      have d0 : d=0 := by omega
      exact ⟨p9,Or.inl ⟨hu,rfl,d0⟩⟩
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    have pLower : 9≤p := by omega
    have rem : (p+1)%10=p-9 := by omega
    rw [rem] at hu
    have p9 : p=9 := by omega
    have u2 : u=2 := by omega
    have d1 : d=1 := by omega
    exact ⟨p9,Or.inr ⟨u2,rfl,d1⟩⟩

theorem three_rows_scalar (u t r q a b c : Nat)
    (hu : u=1 ∨ u=2) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hrh : (r+c)/10=0)
    (ht : t=u%10+(u+a)%10)
    (hr : r=t%10+(t+b)%10)
    (hq : q=(r+1)%10+(r+c)%10)
    (mirror : u=1 → a=1)
    (hn9 : q≠9) (hn13 : q≠13) (hn14 : q≠14) (hn18 : q≠18) :
    (u=1 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=1 ∧ b=1 ∧ c=0) ∨
    (u=1 ∧ t=3 ∧ r=7 ∧ q=16 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=2 ∧ t=4 ∧ r=8 ∧ q=17 ∧ a=0 ∧ b=0 ∧ c=0) := by
  rcases hu with u1 | u2
  · have a1 := mirror u1
    have t3 : t=3 := by simpa only [u1,a1,Nat.reduceAdd,Nat.reduceMod] using ht
    have rr : r=6+b := by
      rw [t3] at hr
      rw [Nat.mod_eq_of_lt (show 3+b<10 by omega)] at hr
      simp only [Nat.reduceMod] at hr
      omega
    have qe : q=13+2*b+c := by
      rw [Nat.mod_eq_of_lt (show r+1<10 by omega),Nat.mod_eq_of_lt (show r+c<10 by omega)] at hq
      omega
    have b1 : b=1 := by omega
    have r7 : r=7 := by omega
    have cc : c=0 ∨ c=1 := by omega
    rcases cc with c0 | c1
    · exact Or.inl ⟨u1,t3,r7,by omega,a1,b1,c0⟩
    · exact Or.inr (Or.inl ⟨u1,t3,r7,by omega,a1,b1,c1⟩)
  · have tt : t=4+a := by
      rw [u2] at ht
      rw [Nat.mod_eq_of_lt (show 2+a<10 by omega)] at ht
      simp only [Nat.reduceMod] at ht
      omega
    have rr : r=2*t+b := by
      rw [Nat.mod_eq_of_lt (show t<10 by omega),Nat.mod_eq_of_lt (show t+b<10 by omega)] at hr
      omega
    have a0 : a=0 := by omega
    have t4 : t=4 := by omega
    have b0 : b=0 := by
      by_cases h : b=0
      · exact h
      · have b1 : b=1 := by omega
        have r9 : r=9 := by omega
        have c0 : c=0 := by omega
        have q9 : q=9 := by simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using hq
        exact False.elim (hn9 q9)
    have r8 : r=8 := by omega
    have qe : q=17+c := by
      rw [r8] at hq
      rw [Nat.mod_eq_of_lt (show 8+c<10 by omega)] at hq
      simp only [Nat.reduceAdd,Nat.reduceMod] at hq
      omega
    have c0 : c=0 := by omega
    exact Or.inr (Or.inr ⟨u2,t4,r8,by omega,a0,b0,c0⟩)

#print axioms incoming_eleven_small
#print axioms three_rows_scalar
end P196.Research.Return40Four46PortScalars
