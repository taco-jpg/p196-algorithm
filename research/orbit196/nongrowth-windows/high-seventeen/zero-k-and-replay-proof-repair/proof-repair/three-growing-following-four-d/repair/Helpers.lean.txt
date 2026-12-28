private theorem repair_first_ae
    (A E D an ab ax en eb ex : Nat)
    (hA : A≤18 ∧ an≤1 ∧ ab≤1 ∧ ax≤1 ∧
      10*an≤A ∧ A≤10*an+9 ∧ 10*ab≤A+ax ∧ A+ax≤10*ab+9)
    (hE : E≤18 ∧ en≤1 ∧ eb≤1 ∧ ex≤1 ∧
      10*en≤E+1 ∧ E+1≤10*en+9 ∧ 10*eb≤E+ex ∧ E+ex≤10*eb+9)
    (hD : 4≤D ∧ D≤9)
    (hAE : E+10*(an+0)=A+8+0+ab)
    (hED : D+10*(en+1)=E+11+1+eb) :
    en=1 ∧ eb=1 ∧ E=D+7 ∧ an=ab ∧ A+1=D+9*ab := by
  omega

private theorem repair_second_ae
    (A E D an ax en eb ex : Nat)
    (hA : A≤18 ∧ an≤1 ∧ ax≤1 ∧
      10*an≤A+1 ∧ A+1≤10*an+9 ∧ A+ax≤9)
    (hE : E≤18 ∧ en≤1 ∧ eb≤1 ∧ ex≤1 ∧
      10*en≤E ∧ E≤10*en+9 ∧ 10*eb≤E+ex ∧ E+ex≤10*eb+9)
    (hD : 4≤D ∧ D≤9)
    (hAE : E+10*(an+0)=A+9+1+0)
    (hED : D+10*(en+0)=E+2+0+eb) :
    an=0 ∧ en=1 ∧ eb=1 ∧ E=D+7 ∧ A+3=D := by
  omega

private theorem repair_first_f_balance
    (F P l pb b A n : Nat)
    (hPhase : (P=5 ∧ l=0 ∧ pb=0) ∨ (P=14 ∧ l=1 ∧ pb=1))
    (hEq : A+10*(n+pb)=F+P+l+b) :
    A+10*n=F+5+b := by
  rcases hPhase with h | h <;> omega

private theorem repair_second_f_balance
    (F P l pb b A n : Nat)
    (hPhase : (P=6 ∧ l=0 ∧ pb=0) ∨ (P=15 ∧ l=1 ∧ pb=1))
    (hEq : A+10*(n+pb)=F+P+l+b) :
    A+10*n=F+6+b := by
  rcases hPhase with h | h <;> omega


private theorem repair_first_f_rows
    (F A D n b x l c : Nat)
    (hF : F≤18 ∧ n≤1 ∧ b≤1 ∧ x≤1 ∧ l≤1 ∧
      10*n≤F+l ∧ F+l≤10*n+9 ∧ 10*b≤F+x ∧ F+x≤10*b+9)
    (hc : c≤1) (hD : D=4 ∨ D=5 ∨ D=6 ∨ D=9)
    (hA : A+1=D+9*c) (hEq : A+10*n=F+5+b) :
    (F=0 ∧ A=5 ∧ D=6 ∧ n=0 ∧ b=0 ∧ c=0) ∨
    (F=3 ∧ A=8 ∧ D=9 ∧ n=0 ∧ b=0 ∧ c=0) ∨
    (F=7 ∧ A=12 ∧ D=4 ∧ n=0 ∧ b=0 ∧ c=1) ∨
    (F=8 ∧ A=13 ∧ D=5 ∧ n=0 ∧ b=0 ∧ c=1) ∨
    (F=9 ∧ A=14 ∧ D=6 ∧ n=0 ∧ b=0 ∧ c=1 ∧ l=0 ∧ x=0) ∨
    (F=12 ∧ A=8 ∧ D=9 ∧ n=1 ∧ b=1 ∧ c=0) ∨
    (F=16 ∧ A=12 ∧ D=4 ∧ n=1 ∧ b=1 ∧ c=1) ∨
    (F=17 ∧ A=13 ∧ D=5 ∧ n=1 ∧ b=1 ∧ c=1) ∨
    (F=18 ∧ A=14 ∧ D=6 ∧ n=1 ∧ b=1 ∧ c=1) ∨
    (F=9 ∧ A=4 ∧ D=5 ∧ n=1 ∧ b=0 ∧ c=0 ∧ l=1 ∧ x=0) ∨
    (F=9 ∧ A=5 ∧ D=6 ∧ n=1 ∧ b=1 ∧ c=0 ∧ l=1 ∧ x=1) := by
  have hn : n=0 ∨ n=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hD with rfl | rfl | rfl | rfl
  · rcases hcCases with rfl | rfl
    · have hAValue : A=3 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · omega
        · omega
      · rcases hb with rfl | rfl
        · omega
        · omega
    · have hAValue : A=12 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=7 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=16 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))
  · rcases hcCases with rfl | rfl
    · have hAValue : A=4 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · omega
        · omega
      · rcases hb with rfl | rfl
        · have hFValue : F=9 := by omega
          subst F
          have hlValue : l=1 := by omega
          have hxValue : x=0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩))))))))))
        · omega
    · have hAValue : A=13 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=8 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=17 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))))))))
  · rcases hcCases with rfl | rfl
    · have hAValue : A=5 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=0 := by omega
          subst F
          exact Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=9 := by omega
          subst F
          have hlValue : l=1 := by omega
          have hxValue : x=1 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩))))))))))
    · have hAValue : A=14 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=9 := by omega
          subst F
          have hlValue : l=0 := by omega
          have hxValue : x=0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩)))))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=18 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))))
  · rcases hcCases with rfl | rfl
    · have hAValue : A=8 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · have hFValue : F=3 := by omega
          subst F
          exact Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))
        · omega
      · rcases hb with rfl | rfl
        · omega
        · have hFValue : F=12 := by omega
          subst F
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩))))))
    · have hAValue : A=17 := by omega
      subst A
      rcases hn with rfl | rfl
      · rcases hb with rfl | rfl
        · omega
        · omega
      · rcases hb with rfl | rfl
        · omega
        · omega

private theorem repair_second_f_rows
    (F A D n b x l : Nat)
    (hF : F≤18 ∧ n≤1 ∧ b≤1 ∧ x≤1 ∧ l≤1 ∧
      10*n≤F+l ∧ F+l≤10*n+9 ∧ 10*b≤F+x ∧ F+x≤10*b+9)
    (hD : D=4 ∨ D=5 ∨ D=6 ∨ D=9)
    (hA : A+3=D) (hEq : A+10*n=F+6+b) :
    (F=0 ∧ A=6 ∧ D=9 ∧ n=0 ∧ b=0) ∨
    (F=9 ∧ A=6 ∧ D=9 ∧ n=1 ∧ b=1 ∧ l=1 ∧ x=1) := by
  have hn : n=0 ∨ n=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  rcases hD with rfl | rfl | rfl | rfl
  · have hAValue : A=1 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · omega
      · omega
    · rcases hb with rfl | rfl
      · omega
      · omega
  · have hAValue : A=2 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · omega
      · omega
    · rcases hb with rfl | rfl
      · omega
      · omega
  · have hAValue : A=3 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · omega
      · omega
    · rcases hb with rfl | rfl
      · omega
      · omega
  · have hAValue : A=6 := by omega
    subst A
    rcases hn with rfl | rfl
    · rcases hb with rfl | rfl
      · have hFValue : F=0 := by omega
        subst F
        exact Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)
      · omega
    · rcases hb with rfl | rfl
      · omega
      · have hFValue : F=9 := by omega
        subst F
        have hlValue : l=1 := by omega
        have hxValue : x=1 := by omega
        exact Or.inr (⟨rfl,rfl,rfl,rfl,rfl,hlValue,hxValue⟩)

