import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFiveFourteenArithmetic

/-! The e=0 fourth-prefix relation is inverted symbolically.
The post-crop terminal alphabet is reused through the existing scalar
lemma; the actual physical extraction is a separate source. -/
namespace NeutralNineCap.EightBulkFourThirteenArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourThirteenLastImageOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFourteenArithmetic
    `NeutralNineCap.EightBulkFiveFourteenArithmetic.last_image_options))

private theorem last_image_options (f c g c7 : Nat)
    (hf : f≤18) (hc : c≤1)
    (hg : g=4+(f+c)/10+f%10)
    (hp : (g=0 ∧ c7=1) ∨ (g=2 ∧ c7=1) ∨
      (g=5 ∧ c7=0) ∨ (g=7 ∧ c7=0)) :
    (f=1 ∨ f=3 ∨ f=10 ∨ f=12) ∧ c7=0 := by
  have h9 : f≠9 := by
    intro h9
    have hm : f%10=9 := by omega
    rcases hp with h0|h2|h5|h7 <;> omega
  have hsucc : (f+1)%10=f%10+1 := by
    by_cases hlo : f≤8
    · have hm : f%10=f := Nat.mod_eq_of_lt (by omega)
      have hm' : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have hm : f%10=f-10 := by omega
      have hm' : (f+1)%10=f-9 := by omega
      omega
  have hg' : g=3+(f+c)/10+(f+1)%10 := by omega
  exact existingFourThirteenLastImageOptions f c g c7 hf hc hg' hp

private theorem fifth_source_options (w c f : Nat)
    (hc : c≤1) (hdiv : (w+c)/10=0)
    (hf : f=(w+c)%10+w%10)
    (hopts : f=1 ∨ f=3 ∨ f=10 ∨ f=12) :
    (w=0 ∧ c=1) ∨ (w=1 ∧ c=1) ∨
      (w=5 ∧ c=0) ∨ (w=6 ∧ c=0) := by
  have hm1 : (w+c)%10=w+c := Nat.mod_eq_of_lt (by omega)
  have hm2 : w%10=w := Nat.mod_eq_of_lt (by omega)
  rcases hopts with h1|h3|h10|h12 <;> omega

private theorem fourth_source_options (v c w : Nat)
    (hv : v≤18) (hc : c≤1)
    (hw : w=(v+c)/10+(v+1)%10)
    (hopts : w=0 ∨ w=1 ∨ w=5 ∨ w=6) :
    v=0 ∨ v=4 ∨ v=5 ∨ v=9 ∨ v=13 ∨ v=14 := by
  by_cases hlo : v≤8
  · have hd : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rcases hopts with h0|h1|h5|h6 <;> omega
  · by_cases h9 : v=9
    · omega
    · have hd : (v+c)/10=1 := by omega
      have hm : (v+1)%10=v-9 := by omega
      rcases hopts with h0|h1|h5|h6 <;> omega

private theorem first_image_interval (s c1 c2 c3 t b v : Nat)
    (hs : 3≤s) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (ht : t=2*s+c1) (ht18 : t≤18)
    (hb : b=(t+c2)/10+(t+1)%10) (hv : v=2*b+c3)
    (hopts : v=0 ∨ v=4 ∨ v=5 ∨ v=9 ∨ v=13 ∨ v=14) :
    s≤7 := by
  have hbopts : b=0 ∨ b=2 ∨ b=4 ∨ b=6 ∨ b=7 := by
    rcases hopts with h0|h4|h5|h9|h13|h14 <;> omega
  by_cases hlo : t≤8
  · have hd : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    rcases hbopts with h0|h2|h4|h6|h7 <;> omega
  · by_cases h9 : t=9
    · omega
    · have hd : (t+c2)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      rcases hbopts with h0|h2|h4|h6|h7 <;> omega

private theorem root_source_options (a j c s : Nat)
    (ha : a≤18) (hj : j≤1) (hc : c≤1)
    (hs : s=4-j+(a+c)/10+(a+j)%10) (hshi : s≤7) :
    a≤3 ∨ (10≤a ∧ a≤12) ∨ (j=1 ∧ a=9) := by
  have hbits : j=0 ∨ j=1 := by omega
  rcases hbits with hj0|hj1
  · by_cases hlo : a≤8
    · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+j)%10=a := by
        rw [hj0,Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases h9 : a=9
      · have hm : (a+j)%10=9 := by omega
        omega
      · have hd : (a+c)/10=1 := by omega
        have hm : (a+j)%10=a-10 := by omega
        omega
  · by_cases hlo : a≤8
    · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+j)%10=a+1 := by omega
      omega
    · by_cases h9 : a=9
      · exact Or.inr (Or.inr ⟨hj1,h9⟩)
      · have hd : (a+c)/10=1 := by omega
        have hm : (a+j)%10=a-9 := by omega
        omega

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
  s_eq : s=4-j+(a+c0)/10+(a+j)%10
  t_eq : t=2*s+c1
  b_eq : b=(t+c2)/10+(t+1)%10
  v_eq : v=2*b+c3
  w_eq : w=(v+c4)/10+(v+1)%10
  w_reset : (w+c5)/10=0
  f_eq : f=(w+c5)%10+w%10
  g_eq : g=4+(f+c6)/10+f%10
  crop : (g=0 ∧ c7=1) ∨ (g=2 ∧ c7=1) ∨
    (g=5 ∧ c7=0) ∨ (g=7 ∧ c7=0)

/-- Necessary scalar predecessor and same-prefix phase5 carry choices.
The Route is supplied by a separate complete physical-frame adapter. -/
theorem route_options (p : Route) :
    (p.a≤3 ∨ (10≤p.a ∧ p.a≤12) ∨ (p.j=1 ∧ p.a=9)) ∧
    ((p.w=0 ∧ p.c5=1) ∨ (p.w=1 ∧ p.c5=1) ∨
      (p.w=5 ∧ p.c5=0) ∨ (p.w=6 ∧ p.c5=0)) ∧ p.c7=0 := by
  have hf := last_image_options p.f p.c6 p.g p.c7
    p.f_le p.c6_le p.g_eq p.crop
  have hw := fifth_source_options p.w p.c5 p.f p.c5_le
    p.w_reset p.f_eq hf.1
  have hwopts : p.w=0 ∨ p.w=1 ∨ p.w=5 ∨ p.w=6 := by
    rcases hw with h0|h1|h5|h6 <;> omega
  have hv := fourth_source_options p.v p.c4 p.w p.v_le p.c4_le
    p.w_eq hwopts
  have hs3 : 3≤p.s := by
    have hj:=p.j_le
    have hs:=p.s_eq
    omega
  have hs := first_image_interval p.s p.c1 p.c2 p.c3 p.t p.b p.v
    hs3 p.c1_le p.c2_le p.c3_le p.t_eq p.t_le p.b_eq p.v_eq hv
  have ha := root_source_options p.a p.j p.c0 p.s p.a_le p.j_le p.c0_le
    p.s_eq hs
  exact ⟨ha,hw,hf.2⟩

#print axioms route_options
end NeutralNineCap.EightBulkFourThirteenArithmetic
