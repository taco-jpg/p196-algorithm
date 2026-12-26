import P196.UniformCapGluing.RightPhaseThirtyTwoPrefix1789

/-!
SOURCE ONLY, UNCOMPILED, NOT SELECTED FOR A NATIVE GATE.

The actual phase31 predecessor [8,14,9] with its zero drop-three reverse
exit rules out the zero/zero phase32/33 case left by Prefix1789.
The argument retains the original four-column windows, table inlets and
independent widths. The same actual phase33/34 projections further restrict
the preceding fourth coefficients in the surviving cases. It does not
assert a complete C8 exclusion.

The imported Prefix1789 result is a separately frozen, still uncompiled
source proposal. Reused projection and list support has zero new credit.
-/
namespace N76RightPhaseThirtyOnePrefix8149
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseThirtyTwoPrefix1789
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact support copy; zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact support copy; zero new mathematical credit. -/
private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

/- Exact support copy; zero new mathematical credit. -/
private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

/- Exact support copy; zero new mathematical credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact support copy; zero new mathematical credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact support copy; zero new mathematical credit. -/
private theorem fourth_exit (V : List Nat) (hv : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  have row := split_four V hv
  have tail : V.drop 3=coeff V 3::V.drop 4 :=
    congrArg (fun W : List Nat => W.drop 3) row
  rw [tail,reverse_exit]

private theorem zero_one_zero_fourth_restriction
    (a b c d u e f g : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1)
    (ha : a+e≤9) (hb : b≤9) (hbpos : 1≤b)
    (hba : b=(a+1)%10+a+e) (hcb : c=b+9)
    (hdc : d=(c+1)%10+(c+f)%10)
    (hu : u=(d+1)%10+6+(d+g)/10) (hu0 : u≤9) :
    (a=0 ∨ a=2) ∧ (b=1 ∨ b=5 ∨ b=6) := by
  have cb : 10≤c ∧ c≤18 := by omega
  have dc : d+1=2*b+f := by omega
  have db : 1≤d ∧ d≤18 := by omega
  have q : (d+g)/10≤1 := by omega
  have dshape : d=1 ∨ d=2 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
  have bshape : b=1 ∨ b=5 ∨ b=6 := by omega
  have ashape : a=0 ∨ a=2 := by omega
  exact ⟨ashape,bshape⟩

private theorem one_zero_zero_fourth_restriction
    (a b c d u e f g q : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hq : q≤1)
    (ha : a+e≤9) (hb : 10≤b+f)
    (hba : b=(a+1)%10+a+e) (hcb : c=b%10)
    (hc : c+g≤9)
    (hdc : d=(c+1)%10+c+g)
    (hu : u=(d+1)%10+7+(d+q)/10) (hu0 : u≤9) :
    (a=4 ∨ a=6 ∨ a=9) ∧
    (b=9 ∨ b=10 ∨ b=14) ∧
    (c=0 ∨ c=4 ∨ c=9) := by
  have bb : 9≤b ∧ b≤18 := by omega
  have db : 1≤d ∧ d≤18 := by omega
  have quotient : (d+q)/10≤1 := by omega
  have dshape : d=1 ∨ d=9 ∨ d=10 := by omega
  have cshape : c=0 ∨ c=4 ∨ c=9 := by omega
  have bshape : b=9 ∨ b=10 ∨ b=14 := by omega
  have ashape : a=4 ∨ a=6 ∨ a=9 := by omega
  exact ⟨ashape,bshape,cshape⟩

theorem right228_phase31_prefix8149_carry_refinement
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a31 : coeff (R 31) 0=8) (b31 : coeff (R 31) 1=14)
    (c31 : coeff (R 31) 2=9)
    (k31 : exitCarry ((R 31).drop 3).reverse (tableFrame 31).highIn=0) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let D := fun t : Nat => coeff (R t) 3
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    K 32+K 33=1 ∧ D 31+E 31≤9 ∧
    D 32=(D 31+1)%10+D 31+E 31 ∧ 1≤D 32 ∧
    ((K 32=0 ∧ K 33=1 ∧ D 32≤9 ∧ D 33=D 32+9 ∧
       (D 31≤4 ∨ D 31=9) ∧ coeff (R 36) 2=5+K 37 ∧
       (K 37=0 → (D 31=0 ∨ D 31=2) ∧
         (D 32=1 ∨ D 32=5 ∨ D 32=6))) ∨
     (K 32=1 ∧ K 33=0 ∧ 9≤D 32 ∧ D 33=D 32%10 ∧
       (D 31=4 ∨ D 31=6 ∨ D 31=9) ∧
       (D 32=9 ∨ D 32=10 ∨ D 32=14) ∧
       (D 33=0 ∨ D 33=4 ∨ D 33=9) ∧ coeff (R 36) 2=7)) := by
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let D := fun t : Nat => coeff (R t) 3
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  have hk32 : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have hk33 : K 33≤1 := actual_suffix_bound R h (33 : Fin 228) 3
  have he31 : E 31≤1 := actual_suffix_bound R h (31 : Fin 228) 4
  have he32 : E 32≤1 := actual_suffix_bound R h (32 : Fin 228) 4
  have he33 : E 33≤1 := actual_suffix_bound R h (33 : Fin 228) 4
  have he34 : E 34≤1 := actual_suffix_bound R h (34 : Fin 228) 4
  have rel31 : K 31=(D 31+E 31)/10 :=
    fourth_exit (R 31) (hw (31 : Fin 228)) (tableFrame 31).highIn
  have rel32 : K 32=(D 32+E 32)/10 :=
    fourth_exit (R 32) (hw (32 : Fin 228)) (tableFrame 32).highIn
  have rel33 : K 33=(D 33+E 33)/10 :=
    fourth_exit (R 33) (hw (33 : Fin 228)) (tableFrame 33).highIn
  have rel35 : K 35=(D 35+E 35)/10 :=
    fourth_exit (R 35) (hw (35 : Fin 228)) (tableFrame 35).highIn
  have zero31 : K 31=0 := k31
  have bound31 : D 31+E 31≤9 := by omega
  have row31 := split_four (R 31) (hw (31 : Fin 228))
  rw [a31,b31,c31] at row31
  change R 31=8::14::9::D 31::(R 31).drop 4 at row31
  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [row31] at edge31
  have long32 : 5<([8,8]++R (32 : Nat)).length := by
    have hh : 4≤(R (32 : Nat)).length := hw (32 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have ab32 := actual_low_value (tableFrame 31) [4,4]
    (9::D 31::(R 31).drop 4) ([8,8]++R 32) 8 14 0 4 8 2
    rfl rfl (by omega) edge31
  rw [reverse_exit,reverse_exit] at ab32
  change lowJointValue 8 14 0 ((9+(D 31+E 31)/10)/10)=
    (coeff (R 32) 0,coeff (R 32) 1) at ab32
  rw [←rel31,zero31] at ab32
  have a32 : coeff (R 32) 0=17 := by
    have first := congrArg Prod.fst ab32
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.fst,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      using first.symm
  have b32 : coeff (R 32) 1=8 := by
    have second := congrArg Prod.snd ab32
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.snd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      using second.symm
  have cd32 := actual_low_value (tableFrame 31) [4,4,8,14]
    ((R 31).drop 4) ([8,8]++R 32) 9 (D 31) 0 4 8 4
    rfl rfl long32 edge31
  change lowJointValue 9 (D 31) 1 (E 31)=
    (coeff (R 32) 2,D 32) at cd32
  have third32 := congrArg Prod.fst cd32
  change (9+1)%10+(9+(D 31+E 31)/10)%10=coeff (R 32) 2 at third32
  rw [←rel31,zero31] at third32
  have c32 : coeff (R 32) 2=9 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      using third32.symm
  have fourth32 := congrArg Prod.snd cd32
  change (D 31+1)%10+(D 31+E 31)%10=D 32 at fourth32
  have step32 : D 32=(D 31+1)%10+D 31+E 31 := by omega
  have positive32 : 1≤D 32 := by omega
  clear ab32 cd32 third32 fourth32 row31 edge31
  have row32 := split_four (R 32) (hw (32 : Fin 228))
  rw [a32,b32,c32] at row32
  change R 32=17::8::9::D 32::(R 32).drop 4 at row32
  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  rw [row32] at edge32
  have long33 : 5<([16,16]++R (33 : Nat)).length := by
    have hh : 4≤(R (33 : Nat)).length := hw (33 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth33 := actual_high_value (tableFrame 32) [8,8,17,8]
    ((R 32).drop 4) ([16,16]++R 33) 9 (D 32) 0 8 16 5
    rfl rfl long33 edge32
  change D 32%10+(9+(D 32+E 32)/10)%10=D 33 at fourth33
  rw [←rel32] at fourth33
  have not_zero_zero : ¬(K 32=0 ∧ K 33=0) := by
    rintro ⟨z32,z33⟩
    have small32 : D 32≤9 := by omega
    have small33 : D 33≤9 := by omega
    have row := fourth33
    simp only [z32,Nat.add_zero,Nat.reduceMod] at row
    omega
  clear row32 edge32
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    have hp := hw p
    omega
  have refined := right228_phase32_prefix1789_carry_refinement R h hw3 a32 b32 c32
  rcases refined with ⟨no_double,a33,b33,c33,a34,b34,c34,
    _a35,_b35,_c35,_a36,_b36,third36,_lo36,_hi36,_a37,_b37,_c37,branches⟩
  clear _a35 _b35 _c35 _a36 _b36 _lo36 _hi36 _a37 _b37 _c37
  have row33 := split_four (R 33) (hw (33 : Fin 228))
  rw [a33,b33] at row33
  have edge33 := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33
  rw [row33] at edge33
  have long34 : 5<([14,14]++R (34 : Nat)).length := by
    have hh : 4≤(R (34 : Nat)).length := hw (34 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have cd34 := actual_low_value (tableFrame 33) [16,16,16,16]
    ((R 33).drop 4) ([14,14]++R 34) (coeff (R 33) 2) (D 33) 1 7 14 4
    rfl rfl long34 edge33
  have fourth34 := congrArg Prod.snd cd34
  change (D 33+(coeff (R 33) 2+1)/10)%10+(D 33+E 33)%10=D 34 at fourth34
  have low33 : (coeff (R 33) 2+1)/10=1 := by omega
  rw [low33] at fourth34
  have step34 : D 34=(D 33+1)%10+(D 33+E 33)%10 := fourth34.symm
  clear row33 edge33 cd34 fourth34
  have row34 := split_four (R 34) (hw (34 : Fin 228))
  rw [a34,b34] at row34
  have edge34 := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34
  rw [row34] at edge34
  have long35 : 5<([10,10]++R (35 : Nat)).length := by
    have hh : 4≤(R (35 : Nat)).length := hw (35 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth35 := actual_high_value (tableFrame 34) [14,14,14,14]
    ((R 34).drop 4) ([10,10]++R 35) (coeff (R 34) 2) (D 34) 1 5 10 5
    rfl rfl long35 edge34
  change (D 34+(coeff (R 34) 2+1)/10)%10+
    (coeff (R 34) 2+(D 34+E 34)/10)%10=D 35 at fourth35
  have low34 : (coeff (R 34) 2+1)/10=1 := by omega
  rw [low34] at fourth35
  have step35 : D 35=(D 34+1)%10+
      (coeff (R 34) 2+(D 34+E 34)/10)%10 := fourth35.symm
  have bound34 : D 34≤18 := by
    have h1 : (D 33+1)%10<10 := Nat.mod_lt _ (by decide)
    have h2 : (D 33+E 33)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have quotient34 : (D 34+E 34)/10≤1 := by omega
  clear row34 edge34 fourth35 a33 b33 c33 a34 b34 low33 low34
  have complementary : K 32+K 33=1 := by
    rcases no_double with hz|hz <;> omega
  refine ⟨complementary,bound31,step32,positive32,?_⟩
  by_cases zero32 : K 32=0
  · have one33 : K 33=1 := by omega
    have small32 : D 32≤9 := by omega
    have exact33 : D 33=D 32+9 := by
      have row := fourth33
      simp only [zero32,Nat.add_zero,Nat.reduceMod] at row
      omega
    have previous : D 31≤4 ∨ D 31=9 := by omega
    have exact36 : coeff (R 36) 2=5+K 37 := by
      rcases branches with ⟨z32,z33,k35⟩|⟨z32,o33,k35⟩|⟨o32,z33,k35⟩ <;> omega
    have inward : K 37=0 → (D 31=0 ∨ D 31=2) ∧
        (D 32=1 ∨ D 32=5 ∨ D 32=6) := by
      intro zero37
      have zero35 : K 35=0 := by
        rcases branches with ⟨z32,z33,k35⟩|⟨z32,o33,k35⟩|⟨o32,z33,k35⟩ <;> omega
      have small35 : D 35≤9 := by omega
      have exact34 : coeff (R 34) 2=16 := by omega
      have actual35 : D 35=(D 34+1)%10+6+(D 34+E 34)/10 := by omega
      exact zero_one_zero_fourth_restriction
        (D 31) (D 32) (D 33) (D 34) (D 35) (E 31) (E 33) (E 34)
        he31 he33 he34 bound31 small32 positive32 step32 exact33 step34 actual35 small35
    exact Or.inl ⟨zero32,one33,small32,exact33,previous,exact36,inward⟩
  · have one32 : K 32=1 := by omega
    have zero33 : K 33=0 := by omega
    have large32 : 9≤D 32 := by omega
    have exact33 : D 33=D 32%10 := by
      have row := fourth33
      simpa only [one32,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using row.symm
    have zero35 : K 35=0 := by
      rcases branches with ⟨z32,z33,k35⟩|⟨z32,o33,k35⟩|⟨o32,z33,k35⟩ <;> omega
    have small35 : D 35≤9 := by omega
    have exact34 : coeff (R 34) 2=17 := by omega
    have actual35 : D 35=(D 34+1)%10+7+(D 34+E 34)/10 := by omega
    have small33 : D 33+E 33≤9 := by omega
    have actual34 : D 34=(D 33+1)%10+D 33+E 33 := by omega
    have previous := one_zero_zero_fourth_restriction
      (D 31) (D 32) (D 33) (D 34) (D 35) (E 31) (E 32) (E 33) (E 34)
      he31 he32 he33 he34 bound31 (by omega) step32 exact33 small33 actual34 actual35 small35
    have exact36 : coeff (R 36) 2=7 := by
      rcases branches with ⟨z32,z33,k35⟩|⟨z32,o33,k35⟩|⟨o32,z33,k35⟩ <;> omega
    exact Or.inr ⟨one32,zero33,large32,exact33,previous.1,previous.2.1,previous.2.2,exact36⟩

end N76RightPhaseThirtyOnePrefix8149
#print axioms N76RightPhaseThirtyOnePrefix8149.right228_phase31_prefix8149_carry_refinement
