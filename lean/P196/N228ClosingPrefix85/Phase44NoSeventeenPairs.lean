import P196.N228ClosingPrefix85.Phase44EarlierSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem earlier14_phase44_88_third_scalar
    (a b c k z : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(4+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=8)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=z) :
    z≤15 := by
  have hrC : (c+k)/10≤1 := by omega
  have hrB : (b+(c+k)/10)/10≤1 := by omega
  have hrA : (a+(b+(c+k)/10)/10)/10≤1 := by omega
  have hlA : (a+1)/10≤1 := by omega
  have hlB : (b+(a+1)/10)/10≤1 := by omega
  have la : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have ra : (a+(b+(c+k)/10)/10)/10=0 ∨ (a+(b+(c+k)/10)/10)/10=1 := by omega
  have lb : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have rb : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have rc : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have haCases : a=3 ∨ a=12 := by
    have da := Nat.mod_add_div (a+1) 10
    have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
    rcases la with la|la <;> rcases ra with ra|ra
    all_goals simp only [la,ra,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at da ea h0
    all_goals omega
  have hbCases : b=5 ∨ b=14 := by
    have db := Nat.mod_add_div (b+(a+1)/10) 10
    have eb := Nat.mod_add_div (b+(c+k)/10) 10
    rcases haCases with rfl|rfl <;> rcases lb with lb|lb <;> rcases rb with rb|rb
    all_goals simp only [lb,rb,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at db eb h1
    all_goals omega
  have hmod : (c+(b+(a+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hbCases with rfl|rfl <;> rcases rc with rc|rc
  all_goals simp only [rc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h2
  all_goals omega


private theorem earlier14_phase44_prefix88_third_upper
    (A T : List Nat) (z : Nat)
    (h44 : Accept closing44 A (8::8::z::T)) : z≤15 := by
  have hn := accepted_length closing44 A (8::8::z::T) (by decide) h44
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h44.1 a (by simp)
  have hb : b≤18 := h44.1 b (by simp)
  have hc : c≤18 := h44.1 c (by simp)
  have bF : bounded F := fun x hx => h44.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hrC : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hrB : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing44 [a,b,c] F
  have hw := h44.2.2.1
  change frameWindow closing44 ([a,b,c]++F)=[]++(8::8::z::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing44 [a,b,c] (exitCarry F.reverse 1)=[8,8,z] := by
    simpa [closing44] using hp.symm
  have hp1 :
      [(a+1)%10+(4+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10]=[8,8,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact earlier14_phase44_88_third_scalar a b c (exitCarry F.reverse 1) z
    ha hb hc hk hp1.1 hp1.2.1 hp1.2.2.1

private theorem earlier14_phase45_prefix17_twelve_sixteen_predecessor
    (B T : List Nat) (y z : Nat)
    (h45 : Accept closing45 B (17::y::z::T))
    (hy : y=12 ∨ y=16) :
    ∃ c F, B=8::8::c::F ∧ 16≤c := by
  have hn := accepted_length closing45 B (17::y::z::T) (by decide) h45
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, B=a::b::c::F := by
    cases B with
    | nil => simp at hn
    | cons a B =>
      cases B with
      | nil => simp at hn
      | cons b B =>
        cases B with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have bF : bounded F := fun x hx => h45.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · exact hz
    · have hg := h45.2.1
      change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c] F
  have hw := h45.2.2.1
  change frameWindow closing45 ([a,b,c]++F)=[16]++(17::y::z::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c] (exitCarry F.reverse 0)=[16,17,y] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[16,17,y] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  have h0 := hp1.1
  have h1 := hp1.2.1
  have h2 := hp1.2.2.1
  have hrC : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hrB : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have hal : a/10=0 := by omega
  have da := Nat.mod_add_div a 10
  have ea := Nat.mod_add_div (a+(b+(c+exitCarry F.reverse 0)/10)/10) 10
  rw [hal] at da
  rw [hq] at ea
  have ha8 : a=8 := by omega
  have hrB0 : (b+(c+exitCarry F.reverse 0)/10)/10=0 := by omega
  subst a
  have hbl : b/10=0 := by omega
  have db := Nat.mod_add_div b 10
  have eb := Nat.mod_add_div (b+(c+exitCarry F.reverse 0)/10) 10
  rw [hbl] at db
  rw [hrB0] at eb
  simp only [Nat.reduceDiv,Nat.add_zero] at h1 h2
  have hb8 : b=8 := by omega
  have hrC1 : (c+exitCarry F.reverse 0)/10=1 := by omega
  subst b
  simp only [Nat.reduceDiv,Nat.add_zero] at h2
  have dc := Nat.mod_add_div c 10
  have ec := Nat.mod_add_div (c+exitCarry F.reverse 0) 10
  rw [hrC1] at ec
  have hcq : c/10=0 ∨ c/10=1 := by omega
  have hclower : 16≤c := by
    rcases hy with hy|hy <;> rcases hcq with hcq|hcq
    all_goals rw [hcq] at dc
    all_goals omega
  exact ⟨c,F,rfl,hclower⟩

/-- At physical width at least three as supplied by the target itself,
complete phases44/45 exclude phase46 pairs17,12 and17,16. -/
theorem phases44_45_no_prefix17_twelve_or_sixteen
    (A B T : List Nat) (y z : Nat)
    (h44 : Accept closing44 A B)
    (h45 : Accept closing45 B (17::y::z::T))
    (hy : y=12 ∨ y=16) : False := by
  obtain ⟨c,F,rfl,hlo⟩ :=
    earlier14_phase45_prefix17_twelve_sixteen_predecessor B T y z h45 hy
  have hhi := earlier14_phase44_prefix88_third_upper A F c h44
  omega

/-- The same original Q is used on each independent lap. -/
theorem first228_phase46_no_prefix17_twelve_or_sixteen
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (y z : Nat)
    (ht : Q ((76*k.val+198)%228)=17::y::z::T)
    (hy : y=12 ∨ y=16) : False := by
  let s : Nat := (76*k.val+196)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=44 := by dsimp [s]; omega
  have hm1 : (s+1)%76=45 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr : (76*k.val+198)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h44 : Accept closing44 (Q s) (Q (s+1)) := by
    simpa only [hm0,table44,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h45 : Accept closing45 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table45,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht' : Q (s+2)=17::y::z::T := by simpa only [hr] using ht
  rw [ht'] at h45
  exact phases44_45_no_prefix17_twelve_or_sixteen (Q s) (Q (s+1)) T y z h44 h45 hy

#print axioms phases44_45_no_prefix17_twelve_or_sixteen
#print axioms first228_phase46_no_prefix17_twelve_or_sixteen
end N228ClosingPrefix85
