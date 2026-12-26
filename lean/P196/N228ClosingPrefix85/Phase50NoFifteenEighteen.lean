import P196.N228ClosingPrefix85.Phase50ThreePairSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem phase50_1518_third_formula (c g : Nat) (A B : List Nat)
    (h50 : Accept closing50 (15::18::c::A) (7::15::g::B)) :
    (c+1)%10+8+(c+exitCarry A.reverse 1)/10=g := by
  have hc : c≤18 := h50.1 c (by simp)
  have bA : bounded A := fun x hx => h50.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry A.reverse 1)/10=0 ∨
      (c+exitCarry A.reverse 1)/10=1 := by omega
  have hp := take_window_prefix closing50 [15,18,c] A
  have hw := h50.2.2.1
  change frameWindow closing50 ([15,18,c]++A)=[]++(7::15::g::B)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing50 [15,18,c] (exitCarry A.reverse 1)=[7,15,g] := by
    simpa [closing50] using hp.symm
  have hp1 : [7,15,(c+1)%10+8+(c+exitCarry A.reverse 1)/10]=[7,15,g] := by
    rcases hq with hq|hq
    all_goals simpa [prefixFrame,closing50,digits,exitCarry,hq,Nat.add_assoc] using hp0
  have hthird := congrArg (List.drop 2) hp1
  simpa using hthird

private theorem phase51_715_third_formula (g u : Nat) (B C : List Nat)
    (h51 : Accept closing51 (7::15::g::B) (15::10::u::C))
    (hG : exitCarry (g::B).reverse 0=0) :
    (g+1)%10+(g+exitCarry B.reverse 0)%10=u := by
  have hq : (g+exitCarry B.reverse 0)/10=0 := by
    simpa only [high_cons] using hG
  have hp := take_window_prefix closing51 [7,15,g] B
  have hw := h51.2.2.1
  change frameWindow closing51 ([7,15,g]++B)=[]++(15::10::u::C)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing51 [7,15,g] (exitCarry B.reverse 0)=[15,10,u] := by
    simpa [closing51] using hp.symm
  have hp1 : [15,10,(g+1)%10+(g+exitCarry B.reverse 0)%10]=[15,10,u] := by
    simpa [prefixFrame,closing51,digits,exitCarry,hq] using hp0
  have hthird := congrArg (List.drop 2) hp1
  simpa using hthird

private theorem phase52_1510_third_formula (u z : Nat) (C D : List Nat)
    (h52 : Accept closing52 (15::10::u::C) (9::7::z::D)) :
    (u+1)%10+(u+exitCarry C.reverse 0)/10=z := by
  have hu : u≤18 := h52.1 u (by simp)
  have bC : bounded C := fun x hx => h52.1 x (by simp [hx])
  have hk : exitCarry C.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hq : (u+exitCarry C.reverse 0)/10=0 ∨
      (u+exitCarry C.reverse 0)/10=1 := by omega
  have hp := take_window_prefix closing52 [15,10,u] C
  have hw := h52.2.2.1
  change frameWindow closing52 ([15,10,u]++C)=[]++(9::7::z::D)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing52 [15,10,u] (exitCarry C.reverse 0)=[9,7,z] := by
    simpa [closing52] using hp.symm
  have hp1 : [9,7,(u+1)%10+(u+exitCarry C.reverse 0)/10]=[9,7,z] := by
    rcases hq with hq|hq
    all_goals simpa [prefixFrame,closing52,digits,exitCarry,hq] using hp0
  have hthird := congrArg (List.drop 2) hp1
  simpa using hthird

private theorem phase1518_third_scalar (c g u z k l m : Nat)
    (hl : l≤1) (hm : m≤1) (hG : (g+l)/10=0)
    (h50 : (c+1)%10+8+(c+k)/10=g)
    (h51 : (g+1)%10+(g+l)%10=u)
    (h52 : (u+1)%10+(u+m)/10=z) :
    z=0 ∨ z=1 ∨ z=9 ∨ z=10 := by
  have hgl : g+l<10 := by omega
  have hgc : g=8 ∨ g=9 := by omega
  rcases hgc with rfl|rfl
  · have hmod : (8+l)%10=8+l := Nat.mod_eq_of_lt hgl
    rw [hmod] at h51
    have huc : u=17 ∨ u=18 := by omega
    rcases huc with hu|hu
    · have hq : (17+m)/10=1 := by omega
      have hz : z=9 := by simpa [hu,hq] using h52.symm
      exact Or.inr (Or.inr (Or.inl hz))
    · have hq : (18+m)/10=1 := by omega
      have hz : z=10 := by simpa [hu,hq] using h52.symm
      exact Or.inr (Or.inr (Or.inr hz))
  · have hl0 : l=0 := by omega
    have hu : u=9 := by simpa [hl0] using h51.symm
    have he : (9+m)/10=z := by simpa [hu] using h52
    have hz : z=0 ∨ z=1 := by omega
    rcases hz with hz|hz
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)

/-- Three complete actual edges and the actual phase51 suffix carry
restrict the third phase53 coefficient to0,1,9,10. The target has three
cells, so each predecessor remainder is nonempty by accepted length;
the width-three boundary is included. All tails are finite and remain
the same physical words across the three edges. -/
theorem phases50_to52_prefix1518_third_restriction
    (A0 B0 C0 D : List Nat) (z : Nat)
    (h50 : Accept closing50 (15::18::A0) (7::15::B0))
    (h51 : Accept closing51 (7::15::B0) (15::10::C0))
    (h52 : Accept closing52 (15::10::C0) (9::7::z::D))
    (hG : exitCarry B0.reverse 0=0) :
    z=0 ∨ z=1 ∨ z=9 ∨ z=10 := by
  obtain ⟨u,C,rfl⟩ : ∃ u C, C0=u::C := by
    have hn := accepted_length closing52 (15::10::C0) (9::7::z::D) (by decide) h52
    cases C0 with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hn
      omega
    | cons u C => exact ⟨u,C,rfl⟩
  obtain ⟨g,B,rfl⟩ : ∃ g B, B0=g::B := by
    have hn := accepted_length closing51 (7::15::B0) (15::10::u::C) (by decide) h51
    cases B0 with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hn
      omega
    | cons g B => exact ⟨g,B,rfl⟩
  obtain ⟨c,A,rfl⟩ : ∃ c A, A0=c::A := by
    have hn := accepted_length closing50 (15::18::A0) (7::15::g::B) (by decide) h50
    cases A0 with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hn
      omega
    | cons c A => exact ⟨c,A,rfl⟩
  have bB : bounded B := fun x hx => h51.1 x (by simp [hx])
  have bC : bounded C := fun x hx => h52.1 x (by simp [hx])
  have hl : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have hm : exitCarry C.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hq : (g+exitCarry B.reverse 0)/10=0 := by
    simpa only [high_cons] using hG
  exact phase1518_third_scalar c g u z (exitCarry A.reverse 1)
    (exitCarry B.reverse 0) (exitCarry C.reverse 0) hl hm hq
    (phase50_1518_third_formula c g A B h50)
    (phase51_715_third_formula g u B C h51 hG)
    (phase52_1510_third_formula u z C D h52)

/-- An original phase53 prefix9,7,z with z in3,4,7,8 cannot have an
actual phase50 predecessor prefix15,18. Each Fin3 lap uses its own
three complete transitions; no equality between laps is assumed. -/
theorem first228_phase53_restricted_third_no_phase50_prefix1518
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (D : List Nat) (z : Nat)
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8)
    (h53 : Q ((76*k.val+205)%228)=9::7::z::D)
    (A : List Nat) :
    Q ((76*k.val+202)%228)≠15::18::A := by
  intro h50
  obtain ⟨F,G,H,a,b,bF,bG,bH,hword,hcases⟩ :=
    first228_phase53_prefix97_phase50_sources Q h k (z::D) h53
  have hab : a=15 ∧ b=18 := by
    have hw := hword.symm.trans h50
    simp only [List.cons.injEq] at hw
    exact ⟨hw.1,hw.2.1⟩
  rcases hcases with ⟨h52,h51,hcarry,ha,hb⟩|
      ⟨h52,h51,hcarry,ha,hb⟩|⟨h52,h51,hcarry,hpair⟩
  · omega
  · omega
  · let s : Nat := (76*k.val+202)%228
    have hk : k.val<3 := k.isLt
    have hs : s<228 := Nat.mod_lt _ (by decide)
    have hs1 : s+1<228 := by dsimp [s]; omega
    have hs2 : s+2<228 := by dsimp [s]; omega
    have hs3 : s+3<228 := by dsimp [s]; omega
    have hm0 : s%76=50 := by dsimp [s]; omega
    have hm1 : (s+1)%76=51 := by dsimp [s]; omega
    have hm2 : (s+2)%76=52 := by dsimp [s]; omega
    have hr1 : (76*k.val+203)%228=s+1 := by dsimp [s]; omega
    have hr2 : (76*k.val+204)%228=s+2 := by dsimp [s]; omega
    have hr3 : (76*k.val+205)%228=s+3 := by dsimp [s]; omega
    have hn1 : s+1+1=s+2 := by omega
    have hn2 : s+2+1=s+3 := by omega
    have hl := (literal_first228_iff_original Q).mpr h
    have he50 : Accept closing50 (Q s) (Q (s+1)) := by
      simpa only [hm0,table50,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
        using hl s hs
    have he51 : Accept closing51 (Q (s+1)) (Q (s+2)) := by
      simpa only [hm1,table51,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
        using hl (s+1) hs1
    have he52 : Accept closing52 (Q (s+2)) (Q (s+3)) := by
      simpa only [hm2,table52,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
        using hl (s+2) hs2
    have ht50 : Q s=15::18::A := by simpa only [s] using h50
    have ht51 : Q (s+1)=7::15::G := by simpa only [hr1] using h51
    have ht52 : Q (s+2)=15::10::F := by simpa only [hr2] using h52
    have ht53 : Q (s+3)=9::7::z::D := by simpa only [hr3] using h53
    have hedge50 : Accept closing50 (15::18::A) (7::15::G) := by
      simpa only [ht50,ht51] using he50
    have hedge51 : Accept closing51 (7::15::G) (15::10::F) := by
      simpa only [ht51,ht52] using he51
    have hedge52 : Accept closing52 (15::10::F) (9::7::z::D) := by
      simpa only [ht52,ht53] using he52
    have hzbad := phases50_to52_prefix1518_third_restriction
      A G F D z hedge50 hedge51 hedge52 hcarry
    omega

/-- On the original phase59 prefix9,11 route, phase50 prefix15,18
is excluded. This is conditional on the actual phase59 word; it is
not an unconditional exclusion of every phase50 word15,18. -/
theorem first228_phase59_prefix911_no_phase50_prefix1518
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T A : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    Q ((76*k.val+202)%228)≠15::18::A := by
  obtain ⟨u,v,z,J,D,bJ,bD,h55,h54,h53,hcases,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  have hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8 := by omega
  exact first228_phase53_restricted_third_no_phase50_prefix1518
    Q h k D z hz h53 A

#print axioms phases50_to52_prefix1518_third_restriction
#print axioms first228_phase53_restricted_third_no_phase50_prefix1518
#print axioms first228_phase59_prefix911_no_phase50_prefix1518
end N228ClosingPrefix85
