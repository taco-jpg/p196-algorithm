import SeventeenOneU26OneComplementaryRows31
import ComplementaryNineSevenPorts

namespace P196.Research.SeventeenOneU26OneComplementarySixteen32
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.ComplementaryFutureNineStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem finite_rows : ∀ (u : Fin 19) (a b c : Fin 2),
    let t := (u.val+1)%10+(u.val+a.val)%10
    let r := t%10+(t+b.val)%10
    let q := (r+1)%10+(r+c.val)%10
    (u.val+a.val)/10=0 → (t+b.val)/10=1 → (r+c.val)/10=0 →
    q≠3 → q≠8 → q≠12 → q≠17 →
    (u.val,t,r,q,a.val,b.val,c.val) ∈ ComplementaryRows17 := by decide

private theorem scalar_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=0) (etb : (t+b)/10=1) (erb : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10)
    (q3 : q≠3) (q8 : q≠8) (q12 : q≠12) (q17 : q≠17) :
    (u,t,r,q,a,b,c) ∈ ComplementaryRows17 := by
  subst t r q
  exact finite_rows ⟨u,Nat.lt_succ_of_le hu⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ eu etb erb q3 q8 q12 q17

private theorem nine_base (a b : Nat) (h : a+7=16+9*b) : a=9+9*b := by omega
private theorem sixteen_low (b : Nat) (hb : b≤1) : (16+b)/10=1 := by omega
private theorem sixteen_mod (b : Nat) (hb : b≤1) : (16+b)%10=6+b := by
  have h : b=0 ∨ b=1 := by omega
  rcases h with rfl | rfl <;> decide

private theorem finite_incoming : ∀ (p : Fin 19) (d : Fin 2),
    let k := (p.val+d.val)/10
    let u := (p.val+1)%10+6+k
    (u=6 → p.val=9 ∧ k=0) ∧
    (u=9 → (p.val=2 ∧ k=0) ∨ (p.val=11 ∧ k=1)) := by decide

private theorem incoming_ports (p d k u : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (hu : u=(p+1)%10+6+k) :
    (u=6 → p=9 ∧ k=0) ∧ (u=9 → (p=2 ∧ k=0) ∨ (p=11 ∧ k=1)) := by
  subst k u
  exact finite_incoming ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩

private theorem finite_base9 : ∀ (a : Fin 19) (alpha delta : Fin 2),
    let beta := (a.val+delta.val)/10
    let p := (a.val+alpha.val)%10+(9+9*alpha.val+beta)%10
    alpha.val=(9+9*alpha.val+beta)/10 →
    p≠2 ∧
    (p=9 → a.val=9*beta ∧ (a.val+alpha.val)/10=beta) ∧
    (p=11 → a.val=2+9*beta ∧ (a.val+alpha.val)/10=beta) := by decide

private theorem base9_ports (a alpha beta delta p : Nat)
    (ha : a≤18) (halpha : alpha≤1) (hd : delta≤1)
    (hb : beta=(a+delta)/10) (hc : alpha=(9+9*alpha+beta)/10)
    (hp : p=(a+alpha)%10+(9+9*alpha+beta)%10) :
    p≠2 ∧ (p=9 → a=9*beta ∧ (a+alpha)/10=beta) ∧
    (p=11 → a=2+9*beta ∧ (a+alpha)/10=beta) := by
  subst beta p
  exact finite_base9 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨alpha,Nat.lt_succ_of_le halpha⟩
    ⟨delta,Nat.lt_succ_of_le hd⟩ hc

private theorem six_or_nine (u t r q a b c : Nat)
    (h : (u,t,r,q,a,b,c) ∈ ComplementaryRows17) (hl : 6≤u) : u=6 ∨ u=9 := by
  simp [ComplementaryRows17,Prod.mk.injEq] at h
  omega

private theorem six_t_large (t r q a b c : Nat)
    (h : (6,t,r,q,a,b,c) ∈ ComplementaryRows17) : 10≤t := by
  simp [ComplementaryRows17,Prod.mk.injEq] at h
  omega

private theorem zero_pair_impossible (u t a b : Nat)
    (hu : 9≤u) (ha : a≤1) (hU : (u+a)/10=0) (hT : (t+b)/10=0)
    (et : t=u%10+(u+a)%10) : False := by
  have un : u=9 := by omega
  have an : a=0 := by omega
  rw [un,an] at et
  have tn : t=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  omega

private theorem zero_outer_impossible (u t r a b c : Nat)
    (hu : 9≤u) (ha : a≤1) (hb : b≤1)
    (hU : (u+a)/10=0) (hR : (r+c)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10) : False := by
  have un : u=9 := by omega
  have an : a=0 := by omega
  rw [un,an] at et
  have tn : t=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  have bs : b=0 ∨ b=1 := by omega
  rcases bs with b0 | b1
  · rw [tn,b0] at er
    simp only [Nat.reduceAdd,Nat.reduceMod] at er
    omega
  · rw [tn,b1] at er
    simp only [Nat.reduceAdd,Nat.reduceMod] at er
    omega

private theorem growing_nine_low_one_lower
    (P U : Nat → Nat) (W i : Nat) (hP : Admissible W P)
    (hi : i+1<W) (hg : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hp : P i=9) (hl : carry P i=1) (hh : carry P (W-i)=0) :
    9≤U (i+1) := by
  have hbit := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have back := row_high P W i hP (by omega)
  rw [hp,hh] at back
  have hn : carry P (W-(i+1))=0 := by omega
  have ln : carry P (i+1)=1 := by rw [row_low P i,hp,hl]
  have he := row_grow P W i hP hi hg
  rw [hPU (i+1) (by omega),hp,hn,ln] at he
  simp only [Nat.reduceAdd,Nat.reduceMod] at he
  omega

def SixteenRows4 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [(9,6,13,7,16,0,1,1),(9,6,14,8,18,1,0,1),(9,6,14,9,9,1,1,0),(11,9,9,9,9,0,1,0)]

private theorem reduced_rows (p u t r q a b c : Nat)
    (h : (u,t,r,q,a,b,c) ∈ ComplementaryRows17) (hl : 6≤u)
    (p6 : u=6 → p=9) (p9 : u=9 → p=11)
    (badT : ¬(u=6 ∧ a=0 ∧ b=0))
    (bad : ¬(u=6 ∧ a=0 ∧ c=0)) : (p,u,t,r,q,a,b,c) ∈ SixteenRows4 := by
  simp [ComplementaryRows17,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [SixteenRows4,Prod.mk.injEq]

theorem same_u26_one_complementary_sixteen32
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 →
    34≤V ∧ 36≤L ∧ carry A 33=carry A (V-32) ∧
    (P 32,U 32,T U L 32,R U L 32,Q U L 32,
      carry U (L-33),carry (T U L) (L-33),carry (R U L) (L-33)) ∈ SixteenRows4 ∧
    ((U 32=6 ∧ P 32=9 ∧ A 32=9*carry A (V-32) ∧ carry P (W-32)=0) ∨
      (U 32=9 ∧ P 32=11 ∧ A 32=2+9*carry A (V-32) ∧ carry P (W-32)=1)) ∧
    (U 32=6 → 9≤U 33) ∧
    (Q U L 32=9 →
      carry (Q U L) 32=1 ∧ carry (Q U L) (L-32)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 32=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 32=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 32=1-carry (Q U L) (L-29)) := by
  intro u28 u29 u31 p31
  obtain ⟨v32,l34,p30,a30,al31,u30,t30,r30,q30,ul31,tl31,rl31,rows31,ql30,qh30,b30,bl30,cl30,nine31⟩ :=
    same_u26_one_complementary_rows31 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29
  obtain ⟨t31,r31,q31,uh32,th32,rh32,ports31,al32,a31bal,ql31,qh31,b31,bl31,cl31⟩ := nine31 u31
  have a31 : A 31=9+9*carry A (V-31) := nine_base _ _ (by simpa only [p31] using a31bal)
  have h31A : 31<V := Nat.lt_of_lt_of_le (by decide : 31<32) v32
  have h32A := matched_successor_interior A V 31 h31A hA0 hGrowA al32
  have h32W : 32<W := Nat.lt_of_lt_of_le h32A (by omega)
  have h33W : 33<W := by omega
  have h32L : 32<L := Nat.lt_of_lt_of_le (by decide : 32<34) l34
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<34) l34
  have pbit := row_bit P W 31 hP (by omega)
  have pl32 : carry P 32=1 := by
    rw [row_low P 31,p31]
    exact sixteen_low _ pbit
  have pb32 := row_bit P W (W-32) hP (Nat.sub_le W 32)
  have ep32 : U 32=(P 32+1)%10+6+carry P (W-32) := by
    have he := row_grow P W 31 hP h32W hGrowP
    rw [hPU 32 (by omega),p31,pl32,sixteen_mod _ pb32] at he
    simpa only [Nat.add_assoc] using he
  have lower32 : 6≤U 32 := by omega
  have pd33 := row_bit P W (W-33) hP (Nat.sub_le W 33)
  have ph32 := row_high P W 32 hP h32W
  have pports := incoming_ports (P 32) (carry P (W-33)) (carry P (W-32)) (U 32)
    (hP.2.2.1 32 h32W) pd33 ph32 ep32
  have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
  have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
  have qb := row_bit (Q U L) L (L-29) hQ (Nat.sub_le L 29)
  have f31 := future_nine_step_with_polarity (Q U L) L 31 (carry (Q U L) (L-29))
    hQ hB h32L hcQ hcB hcC hsmall qb q31 ql31 qh31 b31 bl31
    (by intro h; simpa only [h,Nat.sub_zero] using cl31)
  have ub33 := row_bit U L (L-33) hU (Nat.sub_le L 33)
  have tb33 := row_bit (T U L) L (L-33) hT (Nat.sub_le L 33)
  have rb33 := row_bit (R U L) L (L-33) hR (Nat.sub_le L 33)
  have uh : (U 32+carry U (L-33))/10=0 := by
    simpa only [uh32] using (row_high U L 32 hU h32L).symm
  have th : (T U L 32+carry (T U L) (L-33))/10=1 := by
    simpa only [th32] using (row_high (T U L) L 32 hT h32L).symm
  have rh : (R U L 32+carry (R U L) (L-33))/10=0 := by
    simpa only [rh32] using (row_high (R U L) L 32 hR h32L).symm
  have et : T U L 32=(U 32+1)%10+(U 32+carry U (L-33))%10 := by
    simpa only [T,ul32] using row_ng U L 32 hU h32L hcU
  have er : R U L 32=T U L 32%10+(T U L 32+carry (T U L) (L-33))%10 := by
    simpa only [R,tl32,Nat.add_zero] using row_ng (T U L) L 32 hT h32L hcT
  have eq : Q U L 32=(R U L 32+1)%10+(R U L 32+carry (R U L) (L-33))%10 := by
    simpa only [Q,rl32] using row_ng (R U L) L 32 hR h32L hcR
  have rows := scalar_rows _ _ _ _ _ _ _ (hU.2.2.1 32 h32L) ub33 tb33 rb33 uh th rh et er eq
    f31.1 f31.2.1 f31.2.2.1 f31.2.2.2.1
  have uchoices := six_or_nine _ _ _ _ _ _ _ rows lower32
  have ab31 := row_bit A V (V-31) hA (Nat.sub_le V 31)
  have ad33 := row_bit A V (V-33) hA (Nat.sub_le V 33)
  have ac := row_high A V 31 hA h31A
  rw [a31] at ac
  have ah32 := row_high A V 32 hA h32A
  have epA := row_grow A V 31 hA h32A hGrowA
  rw [hAP 32 (by omega),a31,al32] at epA
  have ap := base9_ports (A 32) (carry A (V-31)) (carry A (V-32)) (carry A (V-33)) (P 32)
    (hA.2.2.1 32 h32A) ab31 ad33 ah32 ac epA
  have al33raw : carry A 33=(A 32+carry A (V-31))/10 := by rw [row_low A 32,al32]
  have data : carry A 33=carry A (V-32) ∧
      ((U 32=6 ∧ P 32=9 ∧ A 32=9*carry A (V-32) ∧ carry P (W-32)=0) ∨
       (U 32=9 ∧ P 32=11 ∧ A 32=2+9*carry A (V-32) ∧ carry P (W-32)=1)) := by
    rcases uchoices with u6 | u9
    · obtain ⟨p9,ph0⟩ := pports.1 u6
      obtain ⟨ae,al⟩ := ap.2.1 p9
      exact ⟨al33raw.trans al,Or.inl ⟨u6,p9,ae,ph0⟩⟩
    · rcases pports.2 u9 with h | h
      · exact False.elim (ap.1 h.1)
      · obtain ⟨ae,al⟩ := ap.2.2 h.1
        exact ⟨al33raw.trans al,Or.inr ⟨u9,h.1,ae,h.2⟩⟩
  have h33A := matched_successor_interior A V 32 h32A hA0 hGrowA data.1
  have v34 : 34≤V := h33A
  have l36 : 36≤L := by omega
  have nextLower : U 32=6 → 9≤U 33 := by
    intro u6
    obtain ⟨p9,ph0⟩ := pports.1 u6
    exact growing_nine_low_one_lower P U W 32 hP h33W hGrowP hPU p9 pl32 ph0
  have badT : ¬(U 32=6 ∧ carry U (L-33)=0 ∧ carry (T U L) (L-33)=0) := by
    rintro ⟨u6,hu0,ht0⟩
    have unext := nextLower u6
    have ul33 : carry U 33=0 := by rw [row_low U 32,u6,ul32]
    have ab := row_bit U L (L-34) hU (Nat.sub_le L 34)
    have un : (U 33+carry U (L-34))/10=0 := by
      simpa only [hu0] using (row_high U L 33 hU h33L).symm
    have tn : (T U L 33+carry (T U L) (L-34))/10=0 := by
      simpa only [ht0] using (row_high (T U L) L 33 hT h33L).symm
    have te : T U L 33=U 33%10+(U 33+carry U (L-34))%10 := by
      simpa only [T,ul33,Nat.add_zero] using row_ng U L 33 hU h33L hcU
    exact zero_pair_impossible _ _ _ _ unext ab un tn te
  have bad : ¬(U 32=6 ∧ carry U (L-33)=0 ∧ carry (R U L) (L-33)=0) := by
    rintro ⟨u6,hu0,hr0⟩
    have unext := nextLower u6
    have rs := rows
    rw [u6] at rs
    have tlarge := six_t_large _ _ _ _ _ _ rs
    have ul33 : carry U 33=0 := by rw [row_low U 32,u6,ul32]
    have tbound := hT.2.2.1 32 h32L
    have tl33 : carry (T U L) 33=1 := by
      rw [row_low (T U L) 32,tl32,Nat.add_zero]
      omega
    have ab := row_bit U L (L-34) hU (Nat.sub_le L 34)
    have bb := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
    have un : (U 33+carry U (L-34))/10=0 := by
      simpa only [hu0] using (row_high U L 33 hU h33L).symm
    have rn : (R U L 33+carry (R U L) (L-34))/10=0 := by
      simpa only [hr0] using (row_high (R U L) L 33 hR h33L).symm
    have te : T U L 33=U 33%10+(U 33+carry U (L-34))%10 := by
      simpa only [T,ul33,Nat.add_zero] using row_ng U L 33 hU h33L hcU
    have re : R U L 33=(T U L 33+1)%10+(T U L 33+carry (T U L) (L-34))%10 := by
      simpa only [R,tl33] using row_ng (T U L) L 33 hT h33L hcT
    exact zero_outer_impossible _ _ _ _ _ _ unext ab bb un rn te re
  have p6 : U 32=6 → P 32=9 := fun u6 => (pports.1 u6).1
  have p9 : U 32=9 → P 32=11 := by
    intro u9
    rcases pports.2 u9 with h | h
    · exact False.elim (ap.1 h.1)
    · exact h.1
  have reduced := reduced_rows _ _ _ _ _ _ _ _ rows lower32 p6 p9 badT bad
  exact ⟨v34,l36,data.1,reduced,data.2,nextLower,f31.2.2.2.2⟩

#print axioms same_u26_one_complementary_sixteen32
end P196.Research.SeventeenOneU26OneComplementarySixteen32
