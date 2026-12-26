import Lean

/-!
Pure scalar preimages for the original head-four, third-fifteen/sixteen branch.
Source-only proposed proofs; no numerical root or trajectory is evaluated.
A separate adapter supplies every row and carry from the same original Q.
-/

namespace NeutralNineCap.FourHighThirdScalars

set_option autoImplicit false
set_option Elab.async false

private theorem bit_cases (b : Nat) (h : b ≤ 1) : b=0 ∨ b=1 := by
  omega

private theorem low_pair (x e : Nat) (he : e≤1)
    (hq : (x+e)/10=0) :
    x%10+(x+e)%10=2*x+e := by
  have hx : x<10 := by omega
  have hxe : x+e<10 := by omega
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxe]
  omega

private theorem high_pair_bound (x e y M : Nat)
    (hx : x≤M) (hM : M≤18) (he : e≤1)
    (hq : (x+e)/10=1) (hy : y=x%10+(x+e)%10) :
    (x=9 ∧ y=9) ∨ (10≤x ∧ y+20=2*x+e) := by
  have hxlo : 9≤x := by omega
  by_cases hx9 : x=9
  · have he1 : e=1 := by omega
    subst x
    subst e
    change y=9 at hy
    exact Or.inl ⟨rfl,hy⟩
  · have hx10 : 10≤x := by omega
    have hm1 : x%10+10=x := by omega
    have hm2 : (x+e)%10+10=x+e := by omega
    exact Or.inr ⟨hx10,by omega⟩

private theorem high_pair_upper_fifteen (x e y : Nat)
    (hx : x≤15) (he : e≤1) (hq : (x+e)/10=1)
    (hy : y=x%10+(x+e)%10) : y≤11 := by
  rcases high_pair_bound x e y 15 hx (by omega) he hq hy with h | h
  · omega
  · omega

private theorem high_pair_upper_sixteen (x e y : Nat)
    (hx : x≤16) (he : e≤1) (hq : (x+e)/10=1)
    (hy : y=x%10+(x+e)%10) : y≤13 := by
  rcases high_pair_bound x e y 16 hx (by omega) he hq hy with h | h
  · omega
  · omega

private theorem phase_two_high (x e d y f : Nat)
    (hx : x≤11) (he : e≤1) (hf : f≤1)
    (hd : d=(x+e)/10)
    (hy : y=(x+1)%10+2+d) (hq : (y+f)/10=1) :
    x=6 ∨ x=7 ∨ x=8 := by
  by_cases hlow : x<9
  · have hd0 : d=0 := by omega
    have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd0,hm] at hy
    omega
  · by_cases hx9 : x=9
    · have hdle : d≤1 := by omega
      subst x
      change y=2+d at hy
      omega
    · have hx10 : 10≤x := by omega
      have hd1 : d=1 := by omega
      have hm : (x+1)%10+9=x := by omega
      omega

private theorem high_pair_preimage_678 (x e y : Nat)
    (hx : x≤15) (he : e≤1) (hq : (x+e)/10=1)
    (hy : y=x%10+(x+e)%10)
    (hs : y=6 ∨ y=7 ∨ y=8) : x=13 ∨ x=14 := by
  rcases high_pair_bound x e y 15 hx (by omega) he hq hy with h | h
  · omega
  · omega

private theorem moving_high_preimage (x e d y f : Nat)
    (hx : x≤12) (he : e≤1) (hf : f≤1)
    (hd : d=(x+e)/10)
    (hy : y=(x+1)%10+1+d) (hq : (y+f)/10=1) :
    x=7 ∨ x=8 := by
  by_cases hlow : x<9
  · have hd0 : d=0 := by omega
    have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd0,hm] at hy
    omega
  · by_cases hx9 : x=9
    · have hdle : d≤1 := by omega
      subst x
      change y=1+d at hy
      omega
    · have hx10 : 10≤x := by omega
      have hd1 : d=1 := by omega
      have hm : (x+1)%10+9=x := by omega
      omega

private theorem high_shift_pair_preimage_78 (x e y : Nat)
    (hx : x≤15) (he : e≤1) (hq : (x+e)/10=1)
    (hy : y=(x+1)%10+(x+e)%10)
    (hs : y=7 ∨ y=8) : x=13 := by
  have hxlo : 9≤x := by omega
  by_cases hx9 : x=9
  · have he1 : e=1 := by omega
    subst x
    subst e
    change y=0 at hy
    omega
  · have hx10 : 10≤x := by omega
    have hm1 : (x+1)%10+9=x := by omega
    have hm2 : (x+e)%10+10=x+e := by omega
    omega

private theorem lower_phase_four_preimage (x e d : Nat)
    (hx : x≤18) (he : e≤1) (hd : d=(x+e)/10)
    (hy : x%10+5+d=13) : x=8 ∨ x=17 := by
  by_cases hlow : x<9
  · have hd0 : d=0 := by omega
    have hm : x%10=x := Nat.mod_eq_of_lt (by omega)
    rw [hd0,hm] at hy
    omega
  · by_cases hx9 : x=9
    · have hdle : d≤1 := by omega
      subst x
      change 9+5+d=13 at hy
      omega
    · have hx10 : 10≤x := by omega
      have hd1 : d=1 := by omega
      have hm : x%10+10=x := by omega
      omega

private theorem phase_two_preimage_48 (x e d y : Nat)
    (hx : x≤11) (he : e≤1) (hd : d=(x+e)/10)
    (hy : y=(x+1)%10+2+d) (hs : y=4 ∨ y=8) :
    x=1 ∨ x=5 ∨ x=10 := by
  by_cases hlow : x<9
  · have hd0 : d=0 := by omega
    have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd0,hm] at hy
    omega
  · by_cases hx9 : x=9
    · have hdle : d≤1 := by omega
      subst x
      change y=2+d at hy
      omega
    · have hx10 : 10≤x := by omega
      have hd1 : d=1 := by omega
      have hm : (x+1)%10+9=x := by omega
      omega

private theorem high_pair_preimage_1510 (x e y : Nat)
    (hx : x≤15) (he : e≤1) (hq : (x+e)/10=1)
    (hy : y=x%10+(x+e)%10)
    (hs : y=1 ∨ y=5 ∨ y=10) :
    x=10 ∨ x=12 ∨ x=15 := by
  rcases high_pair_bound x e y 15 hx (by omega) he hq hy with h | h
  · omega
  · omega

private theorem phase_two_four_preimage (x e d y : Nat)
    (hx : x≤13) (he : e≤1) (hd : d=(x+e)/10)
    (hy : y=(x+1)%10+4+d) (hyle : y≤4) : x=9 := by
  by_cases hlow : x<9
  · have hd0 : d=0 := by omega
    have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd0,hm] at hy
    omega
  · by_cases hx9 : x=9
    · exact hx9
    · have hx10 : 10≤x := by omega
      have hd1 : d=1 := by omega
      have hm : (x+1)%10+9=x := by omega
      omega

private theorem high_pair_preimage_nine (x e y : Nat)
    (hx : x≤16) (he : e≤1) (hq : (x+e)/10=1)
    (hy : y=x%10+(x+e)%10) (hy9 : y=9) :
    x=9 ∨ x=14 := by
  rcases high_pair_bound x e y 16 hx (by omega) he hq hy with h | h
  · omega
  · omega


/-- A finite interface of equations, all to be supplied by the original-Q adapter. -/
structure Window (V W D E : Nat → Nat) (s8 v w : Nat) : Prop where
  w0 : W 0=w
  vb : ∀ t, t<8 → V t≤18
  wb : ∀ t, t<8 → W t≤18
  db : ∀ t, t<8 → D t≤1
  eb : ∀ t, t<8 → E t≤1
  de : ∀ t, t<8 → D t=(W t+E t)/10
  t1 : V 1=v%10
  t2 : V 2=(V 1+1)%10+(V 1+D 1)%10
  t3 : V 3=V 2%10
  t4 : V 4=(V 3+1)%10+(V 3+D 3)%10
  t5 : V 5=(V 4+1)%10+9
  t6 : V 6=V 5%10+(V 5+D 5)%10
  t7 : V 7=V 6%10
  q4 : (V 4+D 4)/10=0
  q5 : (V 5+D 5)/10=1
  q6 : (V 6+D 6)/10=1
  q7 : (V 7+D 7)/10=0
  f1 : W 1=(w+v/10)%10+(v+D 0)%10
  f2 : W 2=(W 1+(V 1+1)/10)%10+(W 1+E 1)%10
  f3 : W 3=(W 2+V 2/10)%10+(V 2+D 2)%10
  f4 : W 4=(W 3+(V 3+1)/10)%10+(W 3+E 3)%10
  f5 : W 5=(W 4+(V 4+1)/10)%10+(V 4+D 4)%10
  f6 : W 6=(W 5+V 5/10)%10+(W 5+E 5)%10
  f7 : W 7=(W 6+V 6/10)%10+(V 6+D 6)%10
  move : s8=(V 7+1)%10+(V 7+D 7)%10
  move_bounds : 4≤s8 ∧ s8≤9

variable {V W D E : Nat → Nat} {s8 w : Nat}

private theorem fifteen_path (z : Window V W D E s8 15 w) :
    V 1=5 ∧ V 2=11+D 1 ∧ V 3=1+D 1 ∧
    V 4=3+2*D 1+D 3 ∧ V 5=13+2*D 1+D 3 ∧
    V 6=6+4*D 1+2*D 3+D 5 := by
  have d1 := z.db 1 (by decide)
  have d3 := z.db 3 (by decide)
  have d5 := z.db 5 (by decide)
  have v1 : V 1=5 := z.t1
  have v2 : V 2=11+D 1 := by
    have e := z.t2
    rw [v1] at e
    have hm : (5+D 1)%10=5+D 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at e
    omega
  have v3 : V 3=1+D 1 := by
    have e := z.t3
    rw [v2] at e
    omega
  have v4 : V 4=3+2*D 1+D 3 := by
    have e := z.t4
    have hma : (V 3+1)%10=V 3+1 := Nat.mod_eq_of_lt (by omega)
    have hmb : (V 3+D 3)%10=V 3+D 3 := Nat.mod_eq_of_lt (by omega)
    rw [hma,hmb] at e
    omega
  have v5 : V 5=13+2*D 1+D 3 := by
    have e := z.t5
    have hm : (V 4+1)%10=V 4+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at e
    omega
  have v6 : V 6=6+4*D 1+2*D 3+D 5 := by
    have e := z.t6
    have hma : V 5%10+10=V 5 := by omega
    have hmb : (V 5+D 5)%10+10=V 5+D 5 := by omega
    omega
  exact ⟨v1,v2,v3,v4,v5,v6⟩

private theorem sixteen_initial (z : Window V W D E s8 16 w) :
    V 1=6 ∧ V 2=13+D 1 ∧ V 3=3+D 1 ∧
    V 4=7+2*D 1+D 3 := by
  have d1 := z.db 1 (by decide)
  have d3 := z.db 3 (by decide)
  have v1 : V 1=6 := z.t1
  have v2 : V 2=13+D 1 := by
    have e := z.t2
    rw [v1] at e
    have hm : (6+D 1)%10=6+D 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at e
    omega
  have v3 : V 3=3+D 1 := by
    have e := z.t3
    rw [v2] at e
    omega
  have v4 : V 4=7+2*D 1+D 3 := by
    have e := z.t4
    have hma : (V 3+1)%10=V 3+1 := Nat.mod_eq_of_lt (by omega)
    have hmb : (V 3+D 3)%10=V 3+D 3 := Nat.mod_eq_of_lt (by omega)
    rw [hma,hmb] at e
    omega
  exact ⟨v1,v2,v3,v4⟩

private theorem fifteen_first_bounds (z : Window V W D E s8 15 w) :
    5≤W 1 ∧ W 1≤15 := by
  have d0 := z.db 0 (by decide)
  have e := z.f1
  change W 1=(w+1)%10+(15+D 0)%10 at e
  have hm : (15+D 0)%10=5+D 0 := by omega
  rw [hm] at e
  have hr : (w+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem sixteen_first_bounds (z : Window V W D E s8 16 w) :
    6≤W 1 ∧ W 1≤16 := by
  have d0 := z.db 0 (by decide)
  have e := z.f1
  change W 1=(w+1)%10+(16+D 0)%10 at e
  have hm : (16+D 0)%10=6+D 0 := by omega
  rw [hm] at e
  have hr : (w+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem fifteen_low_first (z : Window V W D E s8 15 w)
    (d1 : D 1=0) : W 1=8 := by
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := fifteen_path z
  have db3 := z.db 3 (by decide)
  have db5 := z.db 5 (by decide)
  have db6 := z.db 6 (by decide)
  have q6 := z.q6
  have d3 : D 3=1 := by omega
  have d5 : D 5=1 := by omega
  have vv2 : V 2=11 := by omega
  have vv3 : V 3=1 := by omega
  have vv4 : V 4=4 := by omega
  have low1 : (W 1+E 1)/10=0 := (z.de 1 (by decide)).symm.trans d1
  have high3 : (W 3+E 3)/10=1 := (z.de 3 (by decide)).symm.trans d3
  have high5 : (W 5+E 5)/10=1 := (z.de 5 (by decide)).symm.trans d5
  have eb1 := z.eb 1 (by decide)
  have eb2 := z.eb 2 (by decide)
  have eb3 := z.eb 3 (by decide)
  have eb4 := z.eb 4 (by decide)
  have eb5 := z.eb 5 (by decide)
  have wb2 := z.wb 2 (by decide)
  have first := (fifteen_first_bounds z).1
  have f2 : W 2=2*W 1+E 1 := by
    have e := z.f2
    rw [v1] at e
    change W 2=W 1%10+(W 1+E 1)%10 at e
    exact e.trans (low_pair (W 1) (E 1) eb1 low1)
  have w2lo : 10≤W 2 := by omega
  have d2 : D 2=1 := by
    have e := z.de 2 (by decide)
    omega
  have f3 : W 3+7=W 2 := by
    have e := z.f3
    rw [vv2,d2] at e
    change W 3=(W 2+1)%10+2 at e
    have hm : (W 2+1)%10+9=W 2 := by omega
    omega
  have w3b : 9≤W 3 ∧ W 3≤11 := by omega
  have w3nine : W 3=9 := by
    apply Classical.byContradiction
    intro hn
    have w3ten : 10≤W 3 := by omega
    have f4 : W 4+20=2*W 3+E 3 := by
      have e := z.f4
      rw [vv3] at e
      change W 4=W 3%10+(W 3+E 3)%10 at e
      have hma : W 3%10+10=W 3 := by omega
      have hmb : (W 3+E 3)%10+10=W 3+E 3 := by omega
      omega
    have w4small : W 4≤3 := by omega
    have d4 : D 4=0 := by
      have e := z.de 4 (by decide)
      omega
    have f5 : W 5=W 4+4 := by
      have e := z.f5
      rw [vv4,d4] at e
      change W 5=W 4%10+4 at e
      simpa only [Nat.mod_eq_of_lt (by omega : W 4<10)] using e
    omega
  omega


private theorem high_shift_pair_upper (x e y : Nat)
    (hx : x≤15) (he : e≤1) (hq : (x+e)/10=1)
    (hy : y=(x+1)%10+(x+e)%10) : y≤12 := by
  have hxlo : 9≤x := by omega
  by_cases hx9 : x=9
  · have he1 : e=1 := by omega
    subst x
    subst e
    change y=0 at hy
    omega
  · have hx10 : 10≤x := by omega
    have hma : (x+1)%10+9=x := by omega
    have hmb : (x+e)%10+10=x+e := by omega
    omega

private theorem fifteen_high_first (z : Window V W D E s8 15 w)
    (d1 : D 1=1) : W 1∈[10,12,13,14,15] := by
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := fifteen_path z
  have db2 := z.db 2 (by decide)
  have db3 := z.db 3 (by decide)
  have db4 := z.db 4 (by decide)
  have db5 := z.db 5 (by decide)
  have db6 := z.db 6 (by decide)
  have db7 := z.db 7 (by decide)
  have eb1 := z.eb 1 (by decide)
  have eb2 := z.eb 2 (by decide)
  have eb3 := z.eb 3 (by decide)
  have eb4 := z.eb 4 (by decide)
  have eb5 := z.eb 5 (by decide)
  have eb6 := z.eb 6 (by decide)
  have eb7 := z.eb 7 (by decide)
  have high1 : (W 1+E 1)/10=1 := (z.de 1 (by decide)).symm.trans d1
  have vv2 : V 2=12 := by omega
  have vv3 : V 3=2 := by omega
  have f2 : W 2=W 1%10+(W 1+E 1)%10 := by
    have e := z.f2
    rw [v1] at e
    exact e
  have w1hi := (fifteen_first_bounds z).2
  have w2hi := high_pair_upper_fifteen (W 1) (E 1) (W 2) w1hi eb1 high1 f2
  have f3 : W 3=(W 2+1)%10+2+D 2 := by
    have e := z.f3
    rw [vv2] at e
    have hm : (12+D 2)%10=2+D 2 := by omega
    rw [hm] at e
    omega
  rcases bit_cases (D 3) db3 with d3 | d3
  · have vv4 : V 4=5 := by omega
    have vv5 : V 5=15 := by omega
    have vv6 : V 6=10+D 5 := by omega
    have vv7 : V 7=D 5 := by
      have e := z.t7
      rw [vv6] at e
      omega
    have d57 : D 5=1 ∧ D 7=1 := by
      have e := z.move
      rw [vv7] at e
      have hma : (D 5+1)%10=D 5+1 := Nat.mod_eq_of_lt (by omega)
      have hmb : (D 5+D 7)%10=D 5+D 7 := Nat.mod_eq_of_lt (by omega)
      rw [hma,hmb] at e
      have hlo := z.move_bounds.1
      omega
    have vv6eleven : V 6=11 := by omega
    have low3 : (W 3+E 3)/10=0 := (z.de 3 (by decide)).symm.trans d3
    have high5 : (W 5+E 5)/10=1 :=
      (z.de 5 (by decide)).symm.trans d57.1
    have high7 : (W 7+E 7)/10=1 :=
      (z.de 7 (by decide)).symm.trans d57.2
    have f5 : W 5=W 4%10+5+D 4 := by
      have e := z.f5
      rw [vv4] at e
      have hm : (5+D 4)%10=5+D 4 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at e
      omega
    have w5hi : W 5≤15 := by
      have hm : W 4%10<10 := Nat.mod_lt _ (by decide)
      omega
    have f6 : W 6=(W 5+1)%10+(W 5+E 5)%10 := by
      have e := z.f6
      rw [vv5] at e
      exact e
    have w6hi := high_shift_pair_upper (W 5) (E 5) (W 6) w5hi eb5 high5 f6
    have f7 : W 7=(W 6+1)%10+1+D 6 := by
      have e := z.f7
      rw [vv6eleven] at e
      have hm : (11+D 6)%10=1+D 6 := by omega
      rw [hm] at e
      omega
    have w6opts := moving_high_preimage (W 6) (E 6) (D 6) (W 7) (E 7)
      w6hi eb6 eb7 (z.de 6 (by decide)) f7 high7
    have w5thirteen := high_shift_pair_preimage_78 (W 5) (E 5) (W 6)
      w5hi eb5 high5 f6 w6opts
    have w4opts := lower_phase_four_preimage (W 4) (E 4) (D 4)
      (z.wb 4 (by decide)) eb4 (z.de 4 (by decide)) (by omega)
    have f4 : W 4=2*W 3+E 3 := by
      have e := z.f4
      rw [vv3] at e
      change W 4=W 3%10+(W 3+E 3)%10 at e
      exact e.trans (low_pair (W 3) (E 3) eb3 low3)
    have w3opts : W 3=4 ∨ W 3=8 := by omega
    have w2opts := phase_two_preimage_48 (W 2) (E 2) (D 2) (W 3)
      w2hi eb2 (z.de 2 (by decide)) f3 w3opts
    have w1opts := high_pair_preimage_1510 (W 1) (E 1) (W 2)
      w1hi eb1 high1 f2 w2opts
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    omega
  · have high3 : (W 3+E 3)/10=1 := (z.de 3 (by decide)).symm.trans d3
    have w2opts := phase_two_high (W 2) (E 2) (D 2) (W 3) (E 3)
      w2hi eb2 eb3 (z.de 2 (by decide)) f3 high3
    have w1opts := high_pair_preimage_678 (W 1) (E 1) (W 2)
      w1hi eb1 high1 f2 w2opts
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    omega

private theorem sixteen_low_impossible (z : Window V W D E s8 16 w)
    (d1 : D 1=0) : False := by
  obtain ⟨v1,v2,v3,v4⟩ := sixteen_initial z
  have db3 := z.db 3 (by decide)
  have db5 := z.db 5 (by decide)
  have db7 := z.db 7 (by decide)
  have vv2 : V 2=13 := by omega
  have vv3 : V 3=3 := by omega
  have vv4 : V 4=7+D 3 := by omega
  have vv5 : V 5=17+D 3 := by
    have e := z.t5
    have hm : (V 4+1)%10=V 4+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at e
    omega
  have vv6 : V 6=14+2*D 3+D 5 := by
    have e := z.t6
    have hma : V 5%10+10=V 5 := by omega
    have hmb : (V 5+D 5)%10+10=V 5+D 5 := by omega
    omega
  have vv7 : V 7=4+2*D 3+D 5 := by
    have e := z.t7
    rw [vv6] at e
    omega
  have d357 : D 3=0 ∧ D 5=0 ∧ D 7=0 := by
    have e := z.move
    have hma : (V 7+1)%10=V 7+1 := Nat.mod_eq_of_lt (by omega)
    have hmb : (V 7+D 7)%10=V 7+D 7 := Nat.mod_eq_of_lt (by omega)
    rw [hma,hmb] at e
    have hhi := z.move_bounds.2
    omega
  have low1 : (W 1+E 1)/10=0 := (z.de 1 (by decide)).symm.trans d1
  have low3 : (W 3+E 3)/10=0 := (z.de 3 (by decide)).symm.trans d357.1
  have low5 : (W 5+E 5)/10=0 := (z.de 5 (by decide)).symm.trans d357.2.1
  have eb1 := z.eb 1 (by decide)
  have eb2 := z.eb 2 (by decide)
  have eb3 := z.eb 3 (by decide)
  have eb4 := z.eb 4 (by decide)
  have wb2 := z.wb 2 (by decide)
  have wb4 := z.wb 4 (by decide)
  have first := (sixteen_first_bounds z).1
  have f2 : W 2=2*W 1+E 1 := by
    have e := z.f2
    rw [v1] at e
    change W 2=W 1%10+(W 1+E 1)%10 at e
    exact e.trans (low_pair (W 1) (E 1) eb1 low1)
  have w2lo : 12≤W 2 := by omega
  have d2 : D 2=1 := by
    have e := z.de 2 (by decide)
    omega
  have f3 : W 3+5=W 2 := by
    have e := z.f3
    rw [vv2,d2] at e
    change W 3=(W 2+1)%10+4 at e
    have hm : (W 2+1)%10+9=W 2 := by omega
    omega
  have f4 : W 4=2*W 3+E 3 := by
    have e := z.f4
    rw [vv3] at e
    change W 4=W 3%10+(W 3+E 3)%10 at e
    exact e.trans (low_pair (W 3) (E 3) eb3 low3)
  have w4lo : 14≤W 4 := by omega
  have d4 : D 4=1 := by
    have e := z.de 4 (by decide)
    omega
  have vv4seven : V 4=7 := by omega
  have f5 : W 5+2=W 4 := by
    have e := z.f5
    rw [vv4seven,d4] at e
    change W 5=W 4%10+8 at e
    have hm : W 4%10+10=W 4 := by omega
    omega
  omega

private theorem sixteen_high_first (z : Window V W D E s8 16 w)
    (d1 : D 1=1) : W 1=9 ∨ W 1=14 := by
  obtain ⟨v1,v2,v3,v4⟩ := sixteen_initial z
  have db2 := z.db 2 (by decide)
  have q4 := z.q4
  have d3 : D 3=0 := by omega
  have d4 : D 4=0 := by omega
  have vv2 : V 2=14 := by omega
  have vv3 : V 3=4 := by omega
  have high1 : (W 1+E 1)/10=1 := (z.de 1 (by decide)).symm.trans d1
  have low3 : (W 3+E 3)/10=0 := (z.de 3 (by decide)).symm.trans d3
  have low4 : (W 4+E 4)/10=0 := (z.de 4 (by decide)).symm.trans d4
  have eb1 := z.eb 1 (by decide)
  have eb2 := z.eb 2 (by decide)
  have eb3 := z.eb 3 (by decide)
  have first := (sixteen_first_bounds z).2
  have f2 : W 2=W 1%10+(W 1+E 1)%10 := by
    have e := z.f2
    rw [v1] at e
    exact e
  have w2hi := high_pair_upper_sixteen (W 1) (E 1) (W 2) first eb1 high1 f2
  have f4 : W 4=2*W 3+E 3 := by
    have e := z.f4
    rw [vv3] at e
    change W 4=W 3%10+(W 3+E 3)%10 at e
    exact e.trans (low_pair (W 3) (E 3) eb3 low3)
  have w3hi : W 3≤4 := by omega
  have f3 : W 3=(W 2+1)%10+4+D 2 := by
    have e := z.f3
    rw [vv2] at e
    have hm : (14+D 2)%10=4+D 2 := by omega
    rw [hm] at e
    omega
  have w2nine := phase_two_four_preimage (W 2) (E 2) (D 2) (W 3)
    w2hi eb2 (z.de 2 (by decide)) f3 w3hi
  exact high_pair_preimage_nine (W 1) (E 1) (W 2) first eb1 high1 f2 w2nine


theorem fifteen_first_options (z : Window V W D E s8 15 w) :
    W 1∈[8,10,12,13,14,15] := by
  rcases bit_cases (D 1) (z.db 1 (by decide)) with hd | hd
  · have hw := fifteen_low_first z hd
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    omega
  · have hw := fifteen_high_first z hd
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hw ⊢
    omega

theorem sixteen_first_options (z : Window V W D E s8 16 w) :
    W 1=9 ∨ W 1=14 := by
  rcases bit_cases (D 1) (z.db 1 (by decide)) with hd | hd
  · exact False.elim (sixteen_low_impossible z hd)
  · exact sixteen_high_first z hd

private theorem fifteen_root_preimage (w e d x : Nat)
    (hw : w≤18) (he : e≤1) (hd : d=(w+e)/10)
    (hx : x=(w+1)%10+5+d) (hs : x∈[8,10,12,13,14,15]) :
    w∈[2,4,6,7,8,11,13,15,16,17,18] := by
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs ⊢
  by_cases hlo : w<9
  · have hd0 : d=0 := by omega
    have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd0,hm] at hx
    omega
  · by_cases hw9 : w=9
    · have hdle : d≤1 := by omega
      subst w
      change x=0+5+d at hx
      omega
    · have hw10 : 10≤w := by omega
      have hd1 : d=1 := by omega
      have hm : (w+1)%10+9=w := by omega
      omega

private theorem sixteen_root_preimage (w e d x : Nat)
    (hw : w≤18) (he : e≤1) (hd : d=(w+e)/10)
    (hx : x=(w+1)%10+6+d) (hs : x=9 ∨ x=14) :
    w∈[2,7,11,16] := by
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
  by_cases hlo : w<9
  · have hd0 : d=0 := by omega
    have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd0,hm] at hx
    omega
  · by_cases hw9 : w=9
    · have hdle : d≤1 := by omega
      subst w
      change x=0+6+d at hx
      omega
    · have hw10 : 10≤w := by omega
      have hd1 : d=1 := by omega
      have hm : (w+1)%10+9=w := by omega
      omega

/-- Root fourth-cell preimage for the high third-fifteen branch. -/
theorem fifteen_root_options (z : Window V W D E s8 15 w) :
    w∈[2,4,6,7,8,11,13,15,16,17,18] := by
  have hw : w≤18 := by simpa only [z.w0] using z.wb 0 (by decide)
  have hd : D 0=(w+E 0)/10 := by simpa only [z.w0] using z.de 0 (by decide)
  have db := z.db 0 (by decide)
  have he := z.f1
  change W 1=(w+1)%10+(15+D 0)%10 at he
  have hm : (15+D 0)%10=5+D 0 := by omega
  rw [hm] at he
  have he' : W 1=(w+1)%10+5+D 0 := by omega
  exact fifteen_root_preimage w (E 0) (D 0) (W 1) hw
    (z.eb 0 (by decide)) hd he' (fifteen_first_options z)

/-- Root fourth-cell preimage for the high third-sixteen branch. -/
theorem sixteen_root_options (z : Window V W D E s8 16 w) :
    w∈[2,7,11,16] := by
  have hw : w≤18 := by simpa only [z.w0] using z.wb 0 (by decide)
  have hd : D 0=(w+E 0)/10 := by simpa only [z.w0] using z.de 0 (by decide)
  have db := z.db 0 (by decide)
  have he := z.f1
  change W 1=(w+1)%10+(16+D 0)%10 at he
  have hm : (16+D 0)%10=6+D 0 := by omega
  rw [hm] at he
  have he' : W 1=(w+1)%10+6+D 0 := by omega
  exact sixteen_root_preimage w (E 0) (D 0) (W 1) hw
    (z.eb 0 (by decide)) hd he' (sixteen_first_options z)

theorem fifteen_terminal_options (w d e : Nat)
    (hw : w∈[2,4,6,7,8,11,13,15,16,17,18])
    (hd : d∈[1,3,5,10,12,14]) (he : e∈[1,10])
    (hc : ((15:Int)-(w:Int)+(d:Int)-(e:Int)-1)%11=1) :
    w∈[2,4,6,8,11,13,15,17] := by
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hw hd he ⊢
  omega

theorem sixteen_terminal_options (w d e : Nat)
    (hw : w∈[2,7,11,16])
    (hd : d∈[1,3,5,10,12,14]) (he : e∈[1,10])
    (hc : ((16:Int)-(w:Int)+(d:Int)-(e:Int)-1)%11=1) :
    w∈[7,16] := by
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hw hd he ⊢
  omega

#print axioms fifteen_root_options
#print axioms sixteen_root_options

end NeutralNineCap.FourHighThirdScalars
