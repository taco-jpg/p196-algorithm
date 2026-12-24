import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! Scalar inversions for the actual phase5 eleven corridor.
Each normalization distinguishes9 from the intervals below and above
it. No finite transition table is generated or evaluated. -/
namespace NeutralNineCap.EightBulkElevenPredecessorArithmetic
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def Options (D c : Nat) : Prop :=
  (D=5 ∧ c=0) ∨ (D=7 ∧ c=1) ∨ (D=8 ∧ c=0) ∨
  (D=9 ∧ c=1) ∨ (D=10 ∧ c=0) ∨ (D=14 ∧ c=1)

private theorem normal_cases (n c : Nat) (hn : n≤18) (hc : c≤1) :
    (n≤8 ∧ (n+c)/10=0 ∧ n%10=n ∧
      (n+1)%10=n+1 ∧ (n+c)%10=n+c) ∨
    (n=9 ∧ (n+c)/10=c ∧ n%10=9 ∧
      (n+1)%10=0 ∧ (n+c)%10=9-9*c) ∨
    (10≤n ∧ (n+c)/10=1 ∧ n%10=n-10 ∧
      (n+1)%10=n-9 ∧ (n+c)%10=n+c-10) := by
  by_cases h9 : n=9
  · right; left
    subst n
    exact ⟨rfl,by omega,rfl,rfl,by omega⟩
  · by_cases hl : n<9
    · left
      have hnc : n+c<10 := by omega
      exact ⟨by omega,Nat.div_eq_of_lt hnc,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hnc⟩
    · right; right
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem shifted_tail_inverse (L c : Nat) (hL : L≤18) (hc : c≤1)
    (h : (L+c)/10+(L+1)%10=2 ∨
      (L+c)/10+(L+1)%10=4 ∨ (L+c)/10+(L+1)%10=6) :
    L=1 ∨ L=3 ∨ L=5 ∨ L=10 ∨ L=12 ∨ L=14 := by
  rcases normal_cases L c hL hc with hl|h9|hh <;> omega

private theorem unshifted_tail_inverse (L c : Nat) (hL : L≤18) (hc : c≤1)
    (h : 1+(L+c)/10+L%10=2 ∨
      1+(L+c)/10+L%10=4 ∨ 1+(L+c)/10+L%10=6) :
    L=1 ∨ L=3 ∨ L=5 ∨ L=10 ∨ L=12 ∨ L=14 := by
  rcases normal_cases L c hL hc with hl|h9|hh <;> omega

private theorem low_K_inverse (K c L e : Nat)
    (hK : 3≤K) (hc : c≤1) (he : e≤1) (hzero : (K+c)/10=0)
    (hL : L=(K+c)%10+K%10) (hL18 : L≤18)
    (ha : (L+e)/10+(L+1)%10=2 ∨
      (L+e)/10+(L+1)%10=4 ∨ (L+e)/10+(L+1)%10=6) :
    K=5 ∨ K=6 ∨ K=7 := by
  have hsmall : K+c<10 := by omega
  have hm : (K+c)%10=K+c := Nat.mod_eq_of_lt hsmall
  have hm0 : K%10=K := Nat.mod_eq_of_lt (by omega)
  have hopt := shifted_tail_inverse L e hL18 he ha
  omega

private theorem nine_K_inverse (B c K d L e : Nat)
    (hB : B≤18) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hz : (B+c)/10=0) (hK : K=9+(B+1)%10)
    (hq : (K+d)/10=1) (hL : L=(K+d)%10+K%10)
    (hL18 : L≤18)
    (ha : 1+(L+e)/10+L%10=2 ∨
      1+(L+e)/10+L%10=4 ∨ 1+(L+e)/10+L%10=6) :
    B=0 ∨ B=1 ∨ B=2 ∨ B=5 ∨ B=6 ∨ B=7 := by
  have hB9 : B≤9 := by omega
  have hopt := unshifted_tail_inverse L e hL18 he ha
  by_cases h9 : B=9
  · have hK9 : K=9 := by omega
    have hd1 : d=1 := by omega
    have hL9 : L=9 := by omega
    omega
  · have hB8 : B≤8 := by omega
    have hm : (B+1)%10=B+1 := Nat.mod_eq_of_lt (by omega)
    have hKlo : 10≤K := by omega
    have hKhi : K≤18 := by omega
    have hmK : K%10=K-10 := by omega
    have hmKd : (K+d)%10=K+d-10 := by omega
    omega

private theorem inverse_B_four (B c K : Nat) (hB : B≤18) (hc : c≤1)
    (hK : K=4+(B+c)/10+B%10) (hopts : K=5 ∨ K=6 ∨ K=7) :
    B=1 ∨ B=2 ∨ B=3 ∨ B=10 ∨ B=11 ∨ B=12 := by
  rcases normal_cases B c hB hc with hl|h9|hh <;> omega

private theorem inverse_B_three (B c K : Nat) (hB : B≤18) (hc : c≤1)
    (hK : K=3+(B+c)/10+(B+1)%10) (hopts : K=5 ∨ K=6 ∨ K=7) :
    B=1 ∨ B=2 ∨ B=3 ∨ B=10 ∨ B=11 ∨ B=12 := by
  rcases normal_cases B c hB hc with hl|h9|hh <;> omega

private theorem inverse_A_zero (A c B : Nat) (hc : c≤1)
    (hA : 1≤A) (hz : (A+c)/10=0)
    (hB : B=(A+c)%10+A%10)
    (hopts : B=1 ∨ B=2 ∨ B=3 ∨ B=10 ∨ B=11 ∨ B=12) :
    A=1 ∨ A=5 ∨ A=6 := by
  have hsmall : A+c<10 := by omega
  have hm : (A+c)%10=A+c := Nat.mod_eq_of_lt hsmall
  have hm0 : A%10=A := Nat.mod_eq_of_lt (by omega)
  omega

private theorem inverse_A_one_nine (A c B : Nat) (hA : A≤18) (hc : c≤1)
    (hq : (A+c)/10=1) (hB : B=(A+c)%10+A%10)
    (hopts : B=0 ∨ B=1 ∨ B=2 ∨ B=5 ∨ B=6 ∨ B=7) :
    A=10 ∨ A=11 ∨ A=12 ∨ A=13 := by
  rcases normal_cases A c hA hc with hl|h9|hh <;> omega

private theorem inverse_A_one_thirteen (A c B : Nat) (hA : A≤18) (hc : c≤1)
    (hq : (A+c)/10=1) (hB : B=(A+c)%10+A%10)
    (hopts : B=1 ∨ B=2 ∨ B=3 ∨ B=10 ∨ B=11 ∨ B=12) :
    A=10 ∨ A=11 ∨ A=15 ∨ A=16 := by
  rcases normal_cases A c hA hc with hl|h9|hh <;> omega

private theorem inverse_T_one (T c A : Nat) (hT : T≤18) (hc : c≤1)
    (hA : A=1+(T+c)/10+T%10) (hopts : A=1 ∨ A=5 ∨ A=6) :
    T=0 ∨ T=4 ∨ T=5 ∨ T=13 ∨ T=14 := by
  rcases normal_cases T c hT hc with hl|h9|hh <;> omega

private theorem inverse_T_three (T c A : Nat) (hT : T≤18) (hc : c≤1)
    (hA : A=3+(T+c)/10+T%10) (hopts : A=10 ∨ A=11 ∨ A=12 ∨ A=13) :
    T=7 ∨ T=8 ∨ T=9 ∨ T=16 ∨ T=17 ∨ T=18 := by
  rcases normal_cases T c hT hc with hl|h9|hh <;> omega

private theorem inverse_T_five (T c A : Nat) (hT : T≤18) (hc : c≤1)
    (hA : A=5+(T+c)/10+T%10) (hopts : A=10 ∨ A=11 ∨ A=15 ∨ A=16) :
    T=5 ∨ T=6 ∨ T=9 ∨ T=14 ∨ T=15 := by
  rcases normal_cases T c hT hc with hl|h9|hh <;> omega

private theorem inverse_k_four (k c T : Nat) (hk : 4≤k) (hc : c≤1)
    (hz : (k+c)/10=0) (hT : T=(k+c)%10+(k+1)%10)
    (hopts : T=0 ∨ T=4 ∨ T=5 ∨ T=13 ∨ T=14) : k=6 := by
  have hsmall : k+c<10 := by omega
  have hm : (k+c)%10=k+c := Nat.mod_eq_of_lt hsmall
  by_cases h9 : k=9
  · have hm1 : (k+1)%10=0 := by omega
    omega
  · have hm1 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem inverse_k_five (k c T : Nat) (hk : 5≤k) (hc : c≤1)
    (hz : (k+c)/10=0) (hT : T=(k+c)%10+(k+1)%10)
    (hopts : T=7 ∨ T=8 ∨ T=9 ∨ T=16 ∨ T=17 ∨ T=18) :
    k=7 ∨ k=8 ∨ k=9 := by
  have hsmall : k+c<10 := by omega
  have hm : (k+c)%10=k+c := Nat.mod_eq_of_lt hsmall
  by_cases h9 : k=9
  · exact Or.inr (Or.inr h9)
  · have hm1 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem inverse_k_six (k c T : Nat) (hk : 6≤k) (hc : c≤1)
    (hz : (k+c)/10=0) (hT : T=(k+c)%10+(k+1)%10)
    (hopts : T=5 ∨ T=6 ∨ T=9 ∨ T=14 ∨ T=15) :
    k=6 ∨ k=7 ∨ k=9 := by
  have hsmall : k+c<10 := by omega
  have hm : (k+c)%10=k+c := Nat.mod_eq_of_lt hsmall
  by_cases h9 : k=9
  · exact Or.inr (Or.inr h9)
  · have hm1 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem inverse_Y_four (Y c k : Nat) (hY : Y≤18) (hc : c≤1)
    (hk : k=4+(Y+c)/10+(Y+1)%10) (hopts : k=6) : Y=1 ∨ Y=10 := by
  rcases normal_cases Y c hY hc with hl|h9|hh <;> omega

private theorem inverse_Y_five (Y c k : Nat) (hY : Y≤18) (hc : c≤1)
    (hk : k=5+(Y+c)/10+(Y+1)%10) (hopts : k=7 ∨ k=8 ∨ k=9) :
    Y=1 ∨ Y=2 ∨ Y=3 ∨ Y=10 ∨ Y=11 ∨ Y=12 := by
  rcases normal_cases Y c hY hc with hl|h9|hh <;> omega

private theorem inverse_Y_six (Y c k : Nat) (hY : Y≤18) (hc : c≤1)
    (hk : k=6+(Y+c)/10+(Y+1)%10) (hopts : k=6 ∨ k=7 ∨ k=9) :
    Y=0 ∨ Y=2 ∨ Y=9 ∨ Y=11 := by
  rcases normal_cases Y c hY hc with hl|h9|hh <;> omega

private theorem inverse_U_zero_four (U c Y : Nat) (hc : c≤1)
    (hU : 3≤U) (hz : (U+c)/10=0) (hY : Y=(U+c)%10+U%10)
    (hopts : Y=1 ∨ Y=10) : U=5 := by
  have hsmall : U+c<10 := by omega
  have hm : (U+c)%10=U+c := Nat.mod_eq_of_lt hsmall
  have hm0 : U%10=U := Nat.mod_eq_of_lt (by omega)
  omega

private theorem inverse_U_one (U c Y : Nat) (hU : U≤13) (hc : c≤1)
    (hq : (U+c)/10=1) (hY : Y=(U+c)%10+U%10)
    (hopts : Y=1 ∨ Y=2 ∨ Y=3 ∨ Y=10 ∨ Y=11 ∨ Y=12) :
    U=10 ∨ U=11 := by
  rcases normal_cases U c (by omega) hc with hl|h9|hh <;> omega

private theorem inverse_U_zero_six (U c Y : Nat) (hc : c≤1)
    (hU : 4≤U) (hz : (U+c)/10=0) (hY : Y=(U+c)%10+U%10)
    (hopts : Y=0 ∨ Y=2 ∨ Y=9 ∨ Y=11) : U=4 ∨ U=5 := by
  have hsmall : U+c<10 := by omega
  have hm : (U+c)%10=U+c := Nat.mod_eq_of_lt hsmall
  have hm0 : U%10=U := Nat.mod_eq_of_lt (by omega)
  omega

private theorem inverse_t_three5 (t c U : Nat) (ht : t≤18) (hc : c≤1)
    (hU : U=3+(t+c)/10+t%10) (hopts : U=5) : t=2 ∨ t=11 := by
  rcases normal_cases t c ht hc with hl|h9|hh <;> omega

private theorem inverse_t_three10 (t c U : Nat) (ht : t≤18) (hc : c≤1)
    (hU : U=3+(t+c)/10+t%10) (hopts : U=10 ∨ U=11) :
    t=7 ∨ t=8 ∨ t=16 ∨ t=17 := by
  rcases normal_cases t c ht hc with hl|h9|hh <;> omega

private theorem inverse_t_four (t c U : Nat) (ht : t≤18) (hc : c≤1)
    (hU : U=4+(t+c)/10+t%10) (hopts : U=4 ∨ U=5) :
    t=0 ∨ t=1 ∨ t=10 := by
  rcases normal_cases t c ht hc with hl|h9|hh <;> omega

private theorem source_zero_one (D c t : Nat) (hD : 5≤D) (hD18 : D≤18)
    (hc : c≤1) (hq : (D+c)/10=0) (ht : t=(D+c)%10+(D+1)%10)
    (hopts : t=2 ∨ t=11) : D=5 ∧ c=0 := by
  rcases normal_cases D c hD18 hc with hl|h9|hh <;> omega

private theorem source_zero_three (D c t : Nat) (hD : 5≤D) (hD18 : D≤18)
    (hc : c≤1) (hq : (D+c)/10=0) (ht : t=(D+c)%10+(D+1)%10)
    (hopts : t=7 ∨ t=8 ∨ t=16 ∨ t=17) :
    (D=7 ∧ c=1) ∨ (D=8 ∧ c=0) := by
  rcases normal_cases D c hD18 hc with hl|h9|hh <;> omega

private theorem source_one (D c t : Nat) (hD : 5≤D) (hD18 : D≤18)
    (hc : c≤1) (hq : (D+c)/10=1) (ht : t=(D+c)%10+(D+1)%10)
    (hopts : t=0 ∨ t=1 ∨ t=10) :
    (D=9 ∧ c=1) ∨ (D=10 ∧ c=0) ∨ (D=14 ∧ c=1) := by
  rcases normal_cases D c hD18 hc with hl|h9|hh <;> omega

private theorem base_lower (a b c : Nat) : a≤a+b+c := by omega
private theorem three_upper (t c U : Nat) (ht : t≤18) (hc : c≤1)
    (hU : U=3+(t+c)/10+t%10) : U≤13 := by
  have hq : (t+c)/10≤1 := by omega
  have hm : t%10≤9 := by omega
  omega

/-- These equalities are extracted from the displayed complete rows.
The three alternatives retain the actual phase11/12/13 carries and
the phase15 terminal alphabet supplied by the second physical crop. -/
structure Route where
  D : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat
  c9 : Nat
  c10 : Nat
  c11 : Nat
  c12 : Nat
  c13 : Nat
  c14 : Nat
  q : Nat
  t : Nat
  U : Nat
  b : Nat
  Y : Nat
  k : Nat
  T : Nat
  A : Nat
  B : Nat
  K : Nat
  L : Nat
  D_ge : 5≤D
  D_le : D≤18
  c5_le : c5≤1
  c6_le : c6≤1
  c7_le : c7≤1
  c8_le : c8≤1
  c9_le : c9≤1
  c10_le : c10≤1
  c11_le : c11≤1
  c12_le : c12≤1
  c13_le : c13≤1
  c14_le : c14≤1
  t_le : t≤18
  Y_le : Y≤18
  T_le : T≤18
  A_le : A≤18
  B_le : B≤18
  L_le : L≤18
  q_eq : q=(D+c5)/10
  t_eq : t=(D+c5)%10+(D+1)%10
  U_eq : U=3+q+(t+c6)/10+t%10
  b_eq : b=(U+c7)/10
  Y_eq : Y=(U+c7)%10+U%10
  k_eq : k=4+2*q+b+(Y+c8)/10+(Y+1)%10
  k_zero : (k+c9)/10=0
  T_eq : T=(k+c9)%10+(k+1)%10
  A_eq : A=1+4*q+2*b+(T+c10)/10+T%10
  B_eq : B=(A+c11)%10+A%10
  L_eq : L=(K+c13)%10+K%10
  late :
    (q=0 ∧ b=0 ∧ (A+c11)/10=0 ∧
      K=4+(B+c12)/10+B%10 ∧ (K+c13)/10=0 ∧
      ((L+c14)/10+(L+1)%10=2 ∨
       (L+c14)/10+(L+1)%10=4 ∨ (L+c14)/10+(L+1)%10=6)) ∨
    (q=0 ∧ b=1 ∧ (A+c11)/10=1 ∧ (B+c12)/10=0 ∧
      K=9+(B+1)%10 ∧ (K+c13)/10=1 ∧
      (1+(L+c14)/10+L%10=2 ∨
       1+(L+c14)/10+L%10=4 ∨ 1+(L+c14)/10+L%10=6)) ∨
    (q=1 ∧ b=0 ∧ (A+c11)/10=1 ∧
      K=3+(B+c12)/10+(B+1)%10 ∧ (K+c13)/10=0 ∧
      ((L+c14)/10+(L+1)%10=2 ∨
       (L+c14)/10+(L+1)%10=4 ∨ (L+c14)/10+(L+1)%10=6))

/-- The original predecessor and its own incoming carry have six
possibilities. No independent carry is introduced in this inversion. -/
theorem route_options (p : Route) : Options p.D p.c5 := by
  rcases p.late with
    ⟨hq,hb,hAq,hK,hKq,ha⟩ |
    ⟨hq,hb,hAq,hBq,hK,hKq,ha⟩ |
    ⟨hq,hb,hAq,hK,hKq,ha⟩
  · have hK3 : 3≤p.K := by
      rw [hK]
      exact Nat.le_trans (by decide : 3≤4) (base_lower 4 _ _)
    have hKopts := low_K_inverse p.K p.c13 p.L p.c14
      hK3 p.c13_le p.c14_le hKq p.L_eq p.L_le ha
    have hBopts := inverse_B_four p.B p.c12 p.K p.B_le p.c12_le hK hKopts
    have hA : p.A=1+(p.T+p.c10)/10+p.T%10 := by
      simpa only [hq,hb,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using p.A_eq
    have hA1 : 1≤p.A := by
      rw [hA]
      exact base_lower 1 _ _
    have hAopts := inverse_A_zero p.A p.c11 p.B p.c11_le hA1 hAq p.B_eq hBopts
    have hTopts := inverse_T_one p.T p.c10 p.A p.T_le p.c10_le hA hAopts
    have hk : p.k=4+(p.Y+p.c8)/10+(p.Y+1)%10 := by
      simpa only [hq,hb,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using p.k_eq
    have hk4 : 4≤p.k := by
      rw [hk]
      exact base_lower 4 _ _
    have hk6 := inverse_k_four p.k p.c9 p.T hk4 p.c9_le p.k_zero p.T_eq hTopts
    have hYopts := inverse_Y_four p.Y p.c8 p.k p.Y_le p.c8_le hk hk6
    have hU : p.U=3+(p.t+p.c6)/10+p.t%10 := by
      simpa only [hq,Nat.add_zero] using p.U_eq
    have hU3 : 3≤p.U := by
      rw [hU]
      exact base_lower 3 _ _
    have hU5 := inverse_U_zero_four p.U p.c7 p.Y p.c7_le hU3
      (p.b_eq.symm.trans hb) p.Y_eq hYopts
    have htopts := inverse_t_three5 p.t p.c6 p.U p.t_le p.c6_le hU hU5
    exact Or.inl (source_zero_one p.D p.c5 p.t p.D_ge p.D_le p.c5_le
      (p.q_eq.symm.trans hq) p.t_eq htopts)
  · have hBopts := nine_K_inverse p.B p.c12 p.K p.c13 p.L p.c14
      p.B_le p.c12_le p.c13_le p.c14_le hBq hK hKq p.L_eq p.L_le ha
    have hAopts := inverse_A_one_nine p.A p.c11 p.B
      p.A_le p.c11_le hAq p.B_eq hBopts
    have hA : p.A=3+(p.T+p.c10)/10+p.T%10 := by
      simpa only [hq,hb,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using p.A_eq
    have hTopts := inverse_T_three p.T p.c10 p.A p.T_le p.c10_le hA hAopts
    have hk : p.k=5+(p.Y+p.c8)/10+(p.Y+1)%10 := by
      simpa only [hq,hb,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using p.k_eq
    have hk5 : 5≤p.k := by
      rw [hk]
      exact base_lower 5 _ _
    have hkopts := inverse_k_five p.k p.c9 p.T hk5 p.c9_le p.k_zero p.T_eq hTopts
    have hYopts := inverse_Y_five p.Y p.c8 p.k p.Y_le p.c8_le hk hkopts
    have hU : p.U=3+(p.t+p.c6)/10+p.t%10 := by
      simpa only [hq,Nat.add_zero] using p.U_eq
    have hU13 := three_upper p.t p.c6 p.U p.t_le p.c6_le hU
    have hUopts := inverse_U_one p.U p.c7 p.Y hU13 p.c7_le
      (p.b_eq.symm.trans hb) p.Y_eq hYopts
    have htopts := inverse_t_three10 p.t p.c6 p.U p.t_le p.c6_le hU hUopts
    rcases source_zero_three p.D p.c5 p.t p.D_ge p.D_le p.c5_le
      (p.q_eq.symm.trans hq) p.t_eq htopts with h7|h8
    · exact Or.inr (Or.inl h7)
    · exact Or.inr (Or.inr (Or.inl h8))
  · have hK3 : 3≤p.K := by
      rw [hK]
      exact base_lower 3 _ _
    have hKopts := low_K_inverse p.K p.c13 p.L p.c14
      hK3 p.c13_le p.c14_le hKq p.L_eq p.L_le ha
    have hBopts := inverse_B_three p.B p.c12 p.K p.B_le p.c12_le hK hKopts
    have hAopts := inverse_A_one_thirteen p.A p.c11 p.B
      p.A_le p.c11_le hAq p.B_eq hBopts
    have hA : p.A=5+(p.T+p.c10)/10+p.T%10 := by
      simpa only [hq,hb,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using p.A_eq
    have hTopts := inverse_T_five p.T p.c10 p.A p.T_le p.c10_le hA hAopts
    have hk : p.k=6+(p.Y+p.c8)/10+(p.Y+1)%10 := by
      simpa only [hq,hb,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using p.k_eq
    have hk6 : 6≤p.k := by
      rw [hk]
      exact base_lower 6 _ _
    have hkopts := inverse_k_six p.k p.c9 p.T hk6 p.c9_le p.k_zero p.T_eq hTopts
    have hYopts := inverse_Y_six p.Y p.c8 p.k p.Y_le p.c8_le hk hkopts
    have hU : p.U=4+(p.t+p.c6)/10+p.t%10 := by
      simpa only [hq,Nat.reduceAdd] using p.U_eq
    have hU4 : 4≤p.U := by
      rw [hU]
      exact base_lower 4 _ _
    have hUopts := inverse_U_zero_six p.U p.c7 p.Y p.c7_le hU4
      (p.b_eq.symm.trans hb) p.Y_eq hYopts
    have htopts := inverse_t_four p.t p.c6 p.U p.t_le p.c6_le hU hUopts
    exact Or.inr (Or.inr (Or.inr
      (source_one p.D p.c5 p.t p.D_ge p.D_le p.c5_le
        (p.q_eq.symm.trans hq) p.t_eq htopts)))

#print axioms route_options
end NeutralNineCap.EightBulkElevenPredecessorArithmetic
