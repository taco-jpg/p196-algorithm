import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.Terminal44B14Boundary
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.HeadDomains

/-!
An actual B14 prefix at48 forces the earlier original45 head to be9.
The already saved B14Back history supplies the SAME original46 row.
The head4 inverse has four branches. The prior44 boundary excludes one;
the genuine moving44 equations exclude the two third17 branches; the
remaining branch contradicts the accepted MovingNineTail zero case.

Only known ports are transported. Every unknown row and every omitted
suffix carry retains its original time. No cap witness or P196 verdict
is asserted. B14Back and Terminal44B14Boundary remain pending imports.

Private list/guard/caps projections follow the unchanged existing
B14Back, PrefixWindowCaps and Terminal44B14Boundary proof bodies.
SOURCE ONLY: compilation, official replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal48B14Head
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

private theorem coordinates45four (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 45 [4,a,z,x] dst c = true) :
    dst.getD 0 0 = 5+(4+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 1 0 = a%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0 = (z+a/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 45 [4,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The actual suffix inlet is retained in all four inverse branches. -/
private theorem phase45_head_four_predecessor
    (a z x c u v : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (hu : u=6 ∨ u=15) (hv : v=4 ∨ v=13)
    (he : partialEdgeB 45 [4,a,z,x] [9,15,u,v] c = true) :
    a=7 ∧
      ((z=13 ∧ x=1 ∧ c=1) ∨
       (z=13 ∧ x=6 ∧ c=0) ∨
       (z=17 ∧ x=11 ∧ c=1) ∨
       (z=17 ∧ x=16 ∧ c=0)) := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ := coordinates45four a z x c [9,15,u,v] he
  change 9 = 5+(4+(a+(z+(x+c)/10)/10)/10)%10 at e0
  change 15 = a%10+(a+(z+(x+c)/10)/10)%10 at e1
  change u = (z+a/10)%10+(z+(x+c)/10)%10 at e2
  change v = (x+(z+a/10)/10)%10+(x+c)%10 at e3
  have h1zero : (a+(z+(x+c)/10)/10)/10=0 := by omega
  have ha7 : a=7 := by omega
  subst a
  have h2one : (z+(x+c)/10)/10=1 := by omega
  change u = z%10+(z+(x+c)/10)%10 at e2
  have hz' : (z=13 ∧ (x+c)/10=0) ∨
      (z=17 ∧ (x+c)/10=1) := by
    rcases hu with rfl | rfl
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  refine ⟨rfl,?_⟩
  rcases hz' with ⟨rfl,hx0⟩ | ⟨rfl,hx1⟩
  · change v = (x+1)%10+(x+c)%10 at e3
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)
  · change v = (x+1)%10+(x+c)%10 at e3
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))

/-- Exact copy of the prior44 coordinate projection; no new normalization
or complete-edge theorem is introduced. -/
private theorem coordinates44 (a b c d k : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,a,b,c,d] dst k = true) :
    dst.getD 0 0 = a%10+(3+(a+(b+(c+(d+k)/10)/10)/10)/10)%10 ∧
    dst.getD 1 0 = (b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10 ∧
    dst.getD 3 0 = (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 := by
  have hout := moving_output 44 [3,a,b,c,d] dst k (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase44_four_seven_third_bound (a b c d k z w : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (he : partialEdgeB 44 [3,a,b,c,d] [4,7,z,w] k = true) :
    z≤16 := by
  have h4 : (d+k)/10≤1 := by omega
  have h3 : (c+(d+k)/10)/10≤1 := by omega
  have h2 : (b+(c+(d+k)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(c+(d+k)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,_⟩ := coordinates44 a b c d k [4,7,z,w] he
  change 4=a%10+(3+(a+(b+(c+(d+k)/10)/10)/10)/10)%10 at e0
  change 7=(b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10 at e1
  change z=(c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10 at e2
  have ha' : a=1 ∨ a=10 := by
    have bits : (a+(b+(c+(d+k)/10)/10)/10)/10=0 ∨
        (a+(b+(c+(d+k)/10)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp only [bit] at e0 <;> omega
  have hb' : b=6 ∨ b=15 := by
    have bits : (b+(c+(d+k)/10)/10)/10=0 ∨
        (b+(c+(d+k)/10)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases bits with bit | bit <;>
      simp only [bit] at e1 <;> omega
  have hlo : (c+(b+a/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhi : (b+(c+(d+k)/10)/10)%10≤7 := by
    have bits : (c+(d+k)/10)/10=0 ∨ (c+(d+k)/10)/10=1 := by omega
    rcases hb' with rfl | rfl <;> rcases bits with bit | bit <;>
      simp only [bit] <;> omega
  omega

private theorem phase44_six_forces_nine (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (he : partialEdgeB 44 [3,a,b,c,d] [4,7,13,6] k = true) :
    c=16 ∧ d=9 ∧ k=0 := by
  obtain ⟨_,_,hcs,_⟩ :=
    Terminal44B14Boundary.phase44_four_seven_thirteen_bound
      a b c d k 6 ha hb hc hd hk he
  have h4 : (d+k)/10≤1 := by omega
  obtain ⟨_,_,_,e3⟩ := coordinates44 a b c d k [4,7,13,6] he
  change 6=(d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 at e3
  rcases hcs with rfl | rfl
  · have hhigh : 7≤(7+(d+k)/10)%10 := by omega
    omega
  · have hlow2 : a/10≤1 := by omega
    have hlow3 : (b+a/10)/10≤1 := by omega
    have hlow4 : (16+(b+a/10)/10)/10=1 := by omega
    rw [hlow4] at e3
    have hd9 : d=9 := by
      have bits : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
      rcases bits with bit | bit <;> simp only [bit] at e3 <;> omega
    have hk0 : k=0 := by omega
    exact ⟨rfl,hd9,hk0⟩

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

/-- Under the original cap predicate, the B14 prefix at48 forces head9
at45 in each independent lap. No condition on actual49 or53 is required. -/
theorem caps_phase48_b_fourteen_forces_head_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    (rows.getD (b+45) []).getD 0 0=9 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let k44 := highCarry (b+44) (Q 44) 5
  let k45 := highCarry (b+45) (Q 45) 4
  obtain ⟨hw6,_,_,h46a,h46z,h46x,_,_⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  change (Q 46).getD 1 0=15 at h46a
  change (Q 46).getD 2 0=6 ∨ (Q 46).getD 2 0=15 at h46z
  change (Q 46).getD 3 0=4 ∨ (Q 46).getD 3 0=13 at h46x
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤48) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p44 := five_prefix (Q 44) (by have := hlen 44 (by decide); omega)
  have p45 := four_prefix (Q 45) (by have := hlen 45 (by decide); omega)
  have p46 := four_prefix (Q 46) (by have := hlen 46 (by decide); omega)
  have hhead44 : (Q 44).getD 0 0=3 := by
    have h := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
    have hp : (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,Q,hp] using h
  have hhead46 : (Q 46).getD 0 0=9 := by
    have h := caps_head_bulk_except45 width rows hc (b+46) (by omega) (by omega)
    have hp : (leftRow (b+46)).getD (cut (b+46)%20) 0=9 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,Q,hp] using h
  have hheads : (Q 45).getD 0 0=4 ∨ (Q 45).getD 0 0=9 := by
    have h := caps_head_domain width rows hc (b+45) (by omega)
    have hm : (b+45)%80=45 := by omega
    simpa [Q,headDigit,headDomain,hm] using h
  rcases hheads with hfour | hnine
  · exfalso
    have e45 := caps_window_partial_edge width rows hc b hb
      45 (by decide) 4 (by decide) (by omega)
    change partialEdgeB 45 ((Q 45).take 4) ((Q 46).take 4) k45=true at e45
    rw [p45,p46,hfour,hhead46,h46a] at e45
    have g45 := partial_bounds 45 _ _ _ e45
    obtain ⟨ha,hcases⟩ := phase45_head_four_predecessor
      ((Q 45).getD 1 0) ((Q 45).getD 2 0) ((Q 45).getD 3 0) k45
      ((Q 46).getD 2 0) ((Q 46).getD 3 0)
      (g45.1 _ (by simp)) (g45.1 _ (by simp)) (g45.1 _ (by simp))
      g45.2 h46z h46x e45
    have e44 := caps_window_partial_edge width rows hc b hb
      44 (by decide) 5 (by decide) hw5
    change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) k44=true at e44
    rw [p44,hhead44] at e44
    have g44 := partial_bounds 44 _ _ _ e44
    have h17 (w : Nat) (h45 : (Q 45).take 4=[4,7,17,w]) : False := by
      have ee := e44
      rw [h45] at ee
      have hbound := phase44_four_seven_third_bound
        ((Q 44).getD 1 0) ((Q 44).getD 2 0) ((Q 44).getD 3 0)
        ((Q 44).getD 4 0) k44 17 w
        (g44.1 _ (by simp)) (g44.1 _ (by simp))
        (g44.1 _ (by simp)) (g44.1 _ (by simp)) g44.2 ee
      omega
    rcases hcases with ⟨hz,hx,hk⟩ | ⟨hz,hx,hk⟩ |
      ⟨hz,hx,hk⟩ | ⟨hz,hx,hk⟩
    · apply Terminal44B14Boundary.caps_phase45_four_seven_thirteen_one_excluded
        width rows hc b hb
      change (Q 45).take 4=[4,7,13,1]
      rw [p45,hfour,ha,hz,hx]
    · have h45 : (Q 45).take 4=[4,7,13,6] := by
        rw [p45,hfour,ha,hz,hx]
      have ee := e44
      rw [h45] at ee
      obtain ⟨h16,h9,hk0⟩ := phase44_six_forces_nine
        ((Q 44).getD 1 0) ((Q 44).getD 2 0) ((Q 44).getD 3 0)
        ((Q 44).getD 4 0) k44
        (g44.1 _ (by simp)) (g44.1 _ (by simp))
        (g44.1 _ (by simp)) (g44.1 _ (by simp)) g44.2 ee
      have hp : clock (b+44)=1 ∧ advance (b+44)=1 ∧
          leftLow (b+44) (cut (b+44))=1 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      have hlow : lowCarry (b+44) (Q 44) 5=1 := by
        unfold lowCarry
        rw [p44,hhead44,h16,h9,hp.2.2]
        change (9+(16+((Q 44).getD 2 0+(Q 44).getD 1 0/10)/10)/10)/10=1
        have ha44 : (Q 44).getD 1 0≤18 := g44.1 _ (by simp)
        have hb44 : (Q 44).getD 2 0≤18 := g44.1 _ (by simp)
        have hlow2 : (Q 44).getD 1 0/10≤1 := by omega
        have hlow3 : ((Q 44).getD 2 0+(Q 44).getD 1 0/10)/10≤1 := by omega
        have hlow4 : (16+((Q 44).getD 2 0+(Q 44).getD 1 0/10)/10)/10=1 := by omega
        rw [hlow4] <;> rfl
      have he := caps_edge_at width rows hc (b+44) (by omega)
      have hn : (b+44+1)%240=b+45 := by omega
      rw [hn] at he
      change edgeB width (b+44) (Q 44) (Q 45)=true at he
      exact MovingNineTail.moving_nine_tail_impossible
        width (b+44) (b+45) (Q 44) (Q 45) 5 he hp.1 hp.2.1
        (by decide) (by omega) h9 hlow hk0 hk
    · apply h17 11
      rw [p45,hfour,ha,hz,hx]
    · apply h17 16
      rw [p45,hfour,ha,hz,hx]
  · exact hnine

#print axioms caps_phase48_b_fourteen_forces_head_nine
end W20ScalarT240.Terminal48B14Head
