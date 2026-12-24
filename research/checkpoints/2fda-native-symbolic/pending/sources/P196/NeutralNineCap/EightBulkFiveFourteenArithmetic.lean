import P196.NeutralNineCap.EightBulkFourThirteenCorridor

/-! Scalar inversion of the actual fifth/fourteenth root corridors.
This source is consumed by the physical-prefix adapter. Every quotient
uses the carry of its own displayed prefix. No finite search is a proof. -/
namespace NeutralNineCap.EightBulkFiveFourteenArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_image_options (f c g c7 : Nat)
    (hf : f≤18) (hc : c≤1)
    (hg : g=3+(f+c)/10+(f+1)%10)
    (hp : (g=0 ∧ c7=1) ∨ (g=2 ∧ c7=1) ∨
      (g=5 ∧ c7=0) ∨ (g=7 ∧ c7=0)) :
    (f=1 ∨ f=3 ∨ f=10 ∨ f=12) ∧ c7=0 := by
  have hglo : 3≤g := by omega
  have hgopts : (g=5 ∨ g=7) ∧ c7=0 := by
    rcases hp with h0|h2|h5|h7 <;> omega
  refine ⟨?_,hgopts.2⟩
  by_cases hlo : f≤8
  · have hd : (f+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
    rcases hgopts.1 with h5|h7 <;> omega
  · by_cases h9 : f=9
    · have hd : (f+c)/10≤1 := by omega
      have hm : (f+1)%10=0 := by omega
      rcases hgopts.1 with h5|h7 <;> omega
    · have hd : (f+c)/10=1 := by omega
      have hm : (f+1)%10=f-9 := by omega
      rcases hgopts.1 with h5|h7 <;> omega

private theorem fifth_source_options (w c f : Nat)
    (hw : w≤14) (hc : c≤1) (hdiv : (w+c)/10=1)
    (hf : f=(w+c)%10+w%10)
    (hopts : f=1 ∨ f=3 ∨ f=10 ∨ f=12) :
    (w=10 ∨ w=11) ∧ c=1 := by
  by_cases h9 : w=9
  · have hc1 : c=1 := by omega
    have hm1 : (w+c)%10=0 := by omega
    have hm2 : w%10=9 := by omega
    rcases hopts with h1|h3|h10|h12 <;> omega
  · have hwlo : 10≤w := by omega
    have hm1 : (w+c)%10=w+c-10 := by omega
    have hm2 : w%10=w-10 := by omega
    rcases hopts with h1|h3|h10|h12 <;> omega

private theorem fourth_source_options (v c w : Nat)
    (hv : v≤18) (hc : c≤1)
    (hw : w=4+(v+c)/10+(v+1)%10)
    (hopts : w=10 ∨ w=11) :
    v=5 ∨ v=6 ∨ v=14 ∨ v=15 := by
  by_cases hlo : v≤8
  · have hd : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rcases hopts with h10|h11 <;> omega
  · by_cases h9 : v=9
    · have hd : (v+c)/10≤1 := by omega
      have hm : (v+1)%10=0 := by omega
      rcases hopts with h10|h11 <;> omega
    · have hd : (v+c)/10=1 := by omega
      have hm : (v+1)%10=v-9 := by omega
      rcases hopts with h10|h11 <;> omega

private theorem third_source_options (s c1 c2 c3 t b v : Nat)
    (hs : 4≤s) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (ht : t=2*s+c1) (ht18 : t≤18)
    (hb : b=2+(t+c2)/10+(t+1)%10)
    (hv : v=2*b+c3)
    (hopts : v=5 ∨ v=6 ∨ v=14 ∨ v=15) :
    (s=4 ∨ s=6) ∧ c1=1 := by
  have hbopts : b=2 ∨ b=3 ∨ b=7 := by
    rcases hopts with h5|h6|h14|h15 <;> omega
  by_cases h8 : t=8
  · have hd : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=9 := by omega
    rcases hbopts with h2|h3|h7 <;> omega
  · by_cases h9 : t=9
    · exact ⟨Or.inl (by omega),by omega⟩
    · have hd : (t+c2)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      rcases hbopts with h2|h3|h7 <;> omega

private theorem root_source_options (a j c s : Nat)
    (ha : a≤18) (hj : j≤1) (hc : c≤1)
    (hs : s=5-j+(a+c)/10+(a+j)%10)
    (hopts : s=4 ∨ s=6) :
    a=1 ∨ a=10 ∨ (j=1 ∧ a=9) := by
  have hbits : j=0 ∨ j=1 := by omega
  rcases hbits with hj0|hj1
  · by_cases hlo : a≤8
    · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+j)%10=a := by
        rw [hj0,Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      rcases hopts with h4|h6 <;> omega
    · by_cases h9 : a=9
      · have hd : (a+c)/10≤1 := by omega
        have hm : (a+j)%10=9 := by omega
        rcases hopts with h4|h6 <;> omega
      · have hd : (a+c)/10=1 := by omega
        have hm : (a+j)%10=a-10 := by omega
        rcases hopts with h4|h6 <;> omega
  · by_cases hlo : a≤8
    · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+j)%10=a+1 := by omega
      rcases hopts with h4|h6 <;> omega
    · by_cases h9 : a=9
      · exact Or.inr (Or.inr ⟨hj1,h9⟩)
      · have hd : (a+c)/10=1 := by omega
        have hm : (a+j)%10=a-9 := by omega
        rcases hopts with h4|h6 <;> omega

structure Route where
  a : Nat
  j : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  s : Nat
  t : Nat
  b : Nat
  v : Nat
  w : Nat
  f : Nat
  g : Nat
  a_le : a≤18
  j_le : j≤1
  c0_le : c0≤1
  c1_le : c1≤1
  c2_le : c2≤1
  c3_le : c3≤1
  c4_le : c4≤1
  c5_le : c5≤1
  c6_le : c6≤1
  c7_le : c7≤1
  t_le : t≤18
  v_le : v≤18
  f_le : f≤18
  s_eq : s=5-j+(a+c0)/10+(a+j)%10
  t_eq : t=2*s+c1
  b_eq : b=2+(t+c2)/10+(t+1)%10
  v_eq : v=2*b+c3
  w_eq : w=4+(v+c4)/10+(v+1)%10
  w_carry : (w+c5)/10=1
  f_eq : f=(w+c5)%10+w%10
  g_eq : g=3+(f+c6)/10+(f+1)%10
  crop : (g=0 ∧ c7=1) ∨ (g=2 ∧ c7=1) ∨
    (g=5 ∧ c7=0) ∨ (g=7 ∧ c7=0)

/-- The scalar relation is a necessary projection of actual physical rows.
It selects the root predecessor and three actual-prefix carries. -/
theorem route_options (p : Route) :
    (p.a=1 ∨ p.a=10 ∨ (p.j=1 ∧ p.a=9)) ∧
    p.c1=1 ∧ p.c5=1 ∧ p.c7=0 ∧ (p.w=10 ∨ p.w=11) := by
  have hf := last_image_options p.f p.c6 p.g p.c7 p.f_le p.c6_le
    p.g_eq p.crop
  have hq : (p.v+p.c4)/10≤1 := by
    have hv:=p.v_le
    have hc:=p.c4_le
    omega
  have hm : (p.v+1)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt (p.v+1) (by decide))
  have hw14 : p.w≤14 := by
    have he:=p.w_eq
    omega
  have hw := fifth_source_options p.w p.c5 p.f hw14 p.c5_le
    p.w_carry p.f_eq hf.1
  have hv := fourth_source_options p.v p.c4 p.w p.v_le p.c4_le
    p.w_eq hw.1
  have hs4 : 4≤p.s := by
    have hj:=p.j_le
    have hs:=p.s_eq
    omega
  have hs := third_source_options p.s p.c1 p.c2 p.c3 p.t p.b p.v
    hs4 p.c1_le p.c2_le p.c3_le p.t_eq p.t_le p.b_eq p.v_eq hv
  have ha := root_source_options p.a p.j p.c0 p.s p.a_le p.j_le p.c0_le
    p.s_eq hs.1
  exact ⟨ha,hs.2,hw.2,hf.2,hw.1⟩

#print axioms route_options
end NeutralNineCap.EightBulkFiveFourteenArithmetic
