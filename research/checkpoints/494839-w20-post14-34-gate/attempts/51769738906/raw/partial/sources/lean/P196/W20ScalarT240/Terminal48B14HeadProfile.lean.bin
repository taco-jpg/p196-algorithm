import P196.W20ScalarT240.Terminal48B14Head

/-!
Refine the original B14/head9 history using its own earlier moving44 edge.
The exact clock-zero45 inverse has four prefix/inlet branches. The final
branch forces a genuine source44 nine with low0/high1 and target high1,
contradicting the accepted MovingNineTail dual endpoint at depth5.

All unknown rows and carries retain their actual original times.
No scalarCarry value, row-period identification, cap witness, or P196
decision is assumed. Terminal48B14Head and its source dependencies remain
pending. The copied private list/guard/coordinate projections are credited
to its exact87eed source; the accepted nine-tail induction is not repeated.
SOURCE ONLY: compilation, official replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal48B14HeadProfile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z c = true) :
    (partialRaw t Q c).drop 1 = Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem coordinates45nine (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 45 [9,a,z,x] dst c = true) :
    dst.getD 0 0 = (9+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 1 0 = (a+1)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0 = (z+(a+1)/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0 = (x+(z+(a+1)/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 45 [9,a,z,x] dst c (by decide) he
  rw [←hout]
  refine ⟨?_,rfl,rfl,rfl⟩
  change 0+(9+(a+(z+(x+c)/10)/10)/10)%10 =
    (9+(a+(z+(x+c)/10)/10)/10)%10
  exact Nat.zero_add _

private theorem phase45_head_nine_predecessor
    (a z x c u v : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (hu : u=6 ∨ u=15) (hv : v=4 ∨ v=13)
    (he : partialEdgeB 45 [9,a,z,x] [9,15,u,v] c = true) :
    a=7 ∧
      ((z=3 ∧ x=2 ∧ c=0) ∨
       (z=3 ∧ x=6 ∧ c=1) ∨
       (z=7 ∧ x=12 ∧ c=0) ∨
       (z=7 ∧ x=16 ∧ c=1)) := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ := coordinates45nine a z x c [9,15,u,v] he
  change 9=(9+(a+(z+(x+c)/10)/10)/10)%10 at e0
  change 15=(a+1)%10+(a+(z+(x+c)/10)/10)%10 at e1
  change u=(z+(a+1)/10)%10+(z+(x+c)/10)%10 at e2
  change v=(x+(z+(a+1)/10)/10)%10+(x+c)%10 at e3
  have h1zero : (a+(z+(x+c)/10)/10)/10=0 := by omega
  have ha7 : a=7 := by omega
  subst a
  have h2zero : (z+(x+c)/10)/10=0 := by omega
  change u=z%10+(z+(x+c)/10)%10 at e2
  change v=(x+z/10)%10+(x+c)%10 at e3
  have hz9 : z≤9 := by omega
  have hz0 : z/10=0 := by omega
  rw [hz0] at e3
  have hz' : (z=3 ∧ (x+c)/10=0) ∨
      (z=7 ∧ (x+c)/10=1) := by
    rcases hu with rfl | rfl
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  refine ⟨rfl,?_⟩
  rcases hz' with ⟨rfl,hx0⟩ | ⟨rfl,hx1⟩
  · rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)
  · rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))

private theorem coordinates44 (a b c d k : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,a,b,c,d] dst k = true) :
    dst.getD 0 0 = a%10+(3+(a+(b+(c+(d+k)/10)/10)/10)/10)%10 ∧
    dst.getD 1 0 = (b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10 ∧
    dst.getD 3 0 = (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 := by
  have hout := moving_output 44 [3,a,b,c,d] dst k (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase44_sixteen_forces_dual_nine (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (he : partialEdgeB 44 [3,a,b,c,d] [9,7,7,16] k = true) :
    c=6 ∧ d=9 ∧ k=1 := by
  have h4 : (d+k)/10≤1 := by omega
  have h3 : (c+(d+k)/10)/10≤1 := by omega
  have h2 : (b+(c+(d+k)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(c+(d+k)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ := coordinates44 a b c d k [9,7,7,16] he
  change 9=a%10+(3+(a+(b+(c+(d+k)/10)/10)/10)/10)%10 at e0
  change 7=(b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10 at e1
  change 7=(c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10 at e2
  change 16=(d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 at e3
  have ha' : a=6 ∨ a=15 := by
    have bits : (a+(b+(c+(d+k)/10)/10)/10)/10=0 ∨
        (a+(b+(c+(d+k)/10)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp only [bit] at e0 <;> omega
  have hb' : b=1 ∨ b=10 := by
    have bits : (b+(c+(d+k)/10)/10)/10=0 ∨
        (b+(c+(d+k)/10)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases bits with bit | bit <;>
      simp only [bit] at e1 <;> omega
  have hc' : c=6 ∨ c=15 := by
    have bits : (c+(d+k)/10)/10=0 ∨ (c+(d+k)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases bits with bit | bit <;> simp only [bit] at e2 <;> omega
  have hlow2 : a/10≤1 := by omega
  have hlow3 : (b+a/10)/10≤1 := by omega
  rcases hc' with rfl | rfl
  · have hlow4 : (6+(b+a/10)/10)/10=0 := by omega
    rw [hlow4] at e3
    have bits : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
    rcases bits with bit | bit <;> simp only [bit] at e3 <;>
      exact ⟨rfl,by omega,by omega⟩
  · have hhi : (15+(d+k)/10)%10≤6 := by omega
    have hlo : (d+(15+(b+a/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),take_succ_getD Q 2 (by omega),
    take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

/-- Three exact original45 prefix/inlet alternatives remain under B14.
The fourth algebraic inverse is excluded by the accepted moving-nine dual
on the SAME full original44 edge. No condition on actual49 or53 is assumed. -/
theorem caps_phase48_b_fourteen_head_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    (((rows.getD (b+45) []).take 4=[9,7,3,2]) ∧
      highCarry (b+45) (rows.getD (b+45) []) 4=0) ∨
    (((rows.getD (b+45) []).take 4=[9,7,3,6]) ∧
      highCarry (b+45) (rows.getD (b+45) []) 4=1) ∨
    (((rows.getD (b+45) []).take 4=[9,7,7,12]) ∧
      highCarry (b+45) (rows.getD (b+45) []) 4=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let k44 := highCarry (b+44) (Q 44) 5
  let k45 := highCarry (b+45) (Q 45) 4
  change ((Q 45).take 4=[9,7,3,2] ∧ k45=0) ∨
    ((Q 45).take 4=[9,7,3,6] ∧ k45=1) ∨
    ((Q 45).take 4=[9,7,7,12] ∧ k45=0)
  obtain ⟨hw6,_,_,h46a,h46z,h46x,_,_⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  change (Q 46).getD 1 0=15 at h46a
  change (Q 46).getD 2 0=6 ∨ (Q 46).getD 2 0=15 at h46z
  change (Q 46).getD 3 0=4 ∨ (Q 46).getD 3 0=13 at h46x
  have hhead45 : (Q 45).getD 0 0=9 :=
    Terminal48B14Head.caps_phase48_b_fourteen_forces_head_nine
      width rows hc b hb h48
  have hlen (s : Nat) (hs : s≤48) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p45 := four_prefix (Q 45) (by have := hlen 45 (by decide); omega)
  have p46 := four_prefix (Q 46) (by have := hlen 46 (by decide); omega)
  have hhead46 : (Q 46).getD 0 0=9 := by
    have h := caps_head_bulk_except45 width rows hc (b+46) (by omega) (by omega)
    have hp : (leftRow (b+46)).getD (cut (b+46)%20) 0=9 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,Q,hp] using h
  have e45 := caps_window_partial_edge width rows hc b hb
    45 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 45 ((Q 45).take 4) ((Q 46).take 4) k45=true at e45
  rw [p45,p46,hhead45,hhead46,h46a] at e45
  have g45 := partial_bounds 45 _ _ _ e45
  obtain ⟨ha,hcases⟩ := phase45_head_nine_predecessor
    ((Q 45).getD 1 0) ((Q 45).getD 2 0) ((Q 45).getD 3 0) k45
    ((Q 46).getD 2 0) ((Q 46).getD 3 0)
    (g45.1 _ (by simp)) (g45.1 _ (by simp)) (g45.1 _ (by simp))
    g45.2 h46z h46x e45
  rcases hcases with ⟨hz,hx,hk⟩ | ⟨hz,hx,hk⟩ |
    ⟨hz,hx,hk⟩ | ⟨hz,hx,hk⟩
  · refine Or.inl ⟨?_,hk⟩
    rw [p45,hhead45,ha,hz,hx]
  · refine Or.inr (Or.inl ⟨?_,hk⟩)
    rw [p45,hhead45,ha,hz,hx]
  · refine Or.inr (Or.inr ⟨?_,hk⟩)
    rw [p45,hhead45,ha,hz,hx]
  · exfalso
    have h45 : (Q 45).take 4=[9,7,7,16] := by
      rw [p45,hhead45,ha,hz,hx]
    have p44 := five_prefix (Q 44) (by have := hlen 44 (by decide); omega)
    have hhead44 : (Q 44).getD 0 0=3 := by
      have h := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
      have hp : (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      simpa only [headDigit,Q,hp] using h
    have e44 := caps_window_partial_edge width rows hc b hb
      44 (by decide) 5 (by decide) (by omega)
    change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) k44=true at e44
    rw [p44,hhead44,h45] at e44
    have g44 := partial_bounds 44 _ _ _ e44
    obtain ⟨h6,h9,hk1⟩ := phase44_sixteen_forces_dual_nine
      ((Q 44).getD 1 0) ((Q 44).getD 2 0) ((Q 44).getD 3 0)
      ((Q 44).getD 4 0) k44
      (g44.1 _ (by simp)) (g44.1 _ (by simp))
      (g44.1 _ (by simp)) (g44.1 _ (by simp)) g44.2 e44
    have hp : clock (b+44)=1 ∧ advance (b+44)=1 ∧
        leftLow (b+44) (cut (b+44))=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have hlow : lowCarry (b+44) (Q 44) 5=0 := by
      unfold lowCarry
      rw [p44,hhead44,h6,h9,hp.2.2]
      change (9+(6+((Q 44).getD 2 0+(Q 44).getD 1 0/10)/10)/10)/10=0
      have ha44 : (Q 44).getD 1 0≤18 := g44.1 _ (by simp)
      have hb44 : (Q 44).getD 2 0≤18 := g44.1 _ (by simp)
      have hlow2 : (Q 44).getD 1 0/10≤1 := by omega
      have hlow3 : ((Q 44).getD 2 0+(Q 44).getD 1 0/10)/10≤1 := by omega
      have hlow4 : (6+((Q 44).getD 2 0+(Q 44).getD 1 0/10)/10)/10=0 := by omega
      rw [hlow4] <;> rfl
    have he := caps_edge_at width rows hc (b+44) (by omega)
    have hn : (b+44+1)%240=b+45 := by omega
    rw [hn] at he
    change edgeB width (b+44) (Q 44) (Q 45)=true at he
    exact MovingNineTail.moving_nine_tail_dual_impossible
      width (b+44) (b+45) (Q 44) (Q 45) 5 he hp.1 hp.2.1
      (by decide) (by omega) h9 hlow hk1 hk

#print axioms caps_phase48_b_fourteen_head_nine_profile
end W20ScalarT240.Terminal48B14HeadProfile
