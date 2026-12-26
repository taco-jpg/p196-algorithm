import P196.N228ClosingPrefix85.Phase44EarlierSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem earlier14_phase44_848_fourth_scalar
    (a b c d k z : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+(4+(a+(b+(c+(d+k)/10)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=8)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=z) :
    6≤z := by
  have hrD : (d+k)/10≤1 := by omega
  have hrC : (c+(d+k)/10)/10≤1 := by omega
  have hrB : (b+(c+(d+k)/10)/10)/10≤1 := by omega
  have hrA : (a+(b+(c+(d+k)/10)/10)/10)/10≤1 := by omega
  have hlA : (a+1)/10≤1 := by omega
  have hlB : (b+(a+1)/10)/10≤1 := by omega
  have hlC : (c+(b+(a+1)/10)/10)/10≤1 := by omega
  have la : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have ra : (a+(b+(c+(d+k)/10)/10)/10)/10=0 ∨ (a+(b+(c+(d+k)/10)/10)/10)/10=1 := by omega
  have lb : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have rb : (b+(c+(d+k)/10)/10)/10=0 ∨ (b+(c+(d+k)/10)/10)/10=1 := by omega
  have rc : (c+(d+k)/10)/10=0 ∨ (c+(d+k)/10)/10=1 := by omega
  have lc : (c+(b+(a+1)/10)/10)/10=0 ∨ (c+(b+(a+1)/10)/10)/10=1 := by omega
  have rd : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have haCases : a=3 ∨ a=12 := by
    have da := Nat.mod_add_div (a+1) 10
    have ea := Nat.mod_add_div (a+(b+(c+(d+k)/10)/10)/10) 10
    rcases la with la|la <;> rcases ra with ra|ra
    all_goals simp only [la,ra,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at da ea h0
    all_goals omega
  have hbCases : b=1 ∨ b=10 := by
    have db := Nat.mod_add_div (b+(a+1)/10) 10
    have eb := Nat.mod_add_div (b+(c+(d+k)/10)/10) 10
    rcases haCases with rfl|rfl <;> rcases lb with lb|lb <;> rcases rb with rb|rb
    all_goals simp only [lb,rb,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at db eb h1
    all_goals omega
  have hcCases : c=7 ∨ c=16 := by
    have dc := Nat.mod_add_div (c+(b+(a+1)/10)/10) 10
    have ec := Nat.mod_add_div (c+(d+k)/10) 10
    rcases haCases with rfl|rfl <;> rcases hbCases with rfl|rfl <;>
      rcases lc with lc|lc <;> rcases rc with rc|rc
    all_goals simp only [lc,rc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at dc ec h2
    all_goals omega
  have hmod : (d+(c+(b+(a+1)/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hcCases with rfl|rfl <;> rcases rd with rd|rd
  all_goals simp only [rd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h3
  all_goals omega


private theorem earlier14_phase44_848_fourth_lower
    (A T : List Nat) (z : Nat)
    (h44 : Accept closing44 A (8::4::8::z::T)) : 6≤z := by
  have hn := accepted_length closing44 A (8::4::8::z::T) (by decide) h44
  obtain ⟨a,b,c,d,F,rfl⟩ : ∃ a b c d F, A=a::b::c::d::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c A =>
          cases A with
          | nil => simp at hn
          | cons d F => exact ⟨a,b,c,d,F,rfl⟩
  have ha : a≤18 := h44.1 a (by simp)
  have hb : b≤18 := h44.1 b (by simp)
  have hc : c≤18 := h44.1 c (by simp)
  have hd : d≤18 := h44.1 d (by simp)
  have bF : bounded F := fun x hx => h44.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hrD : (d+exitCarry F.reverse 1)/10≤1 := by omega
  have hrC : (c+(d+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have hrB : (b+(c+(d+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have he : (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing44 [a,b,c,d] F
  have hw := h44.2.2.1
  change frameWindow closing44 ([a,b,c,d]++F)=[]++(8::4::8::z::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing44 [a,b,c,d] (exitCarry F.reverse 1)=[8,4,8,z] := by
    simpa [closing44] using hp.symm
  have hp1 :
      [(a+1)%10+(4+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry F.reverse 1)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry F.reverse 1)/10)%10]=
      [8,4,8,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact earlier14_phase44_848_fourth_scalar a b c d (exitCarry F.reverse 1) z
    ha hb hc hd hk hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1

private theorem earlier14_phase45_prefix8164_predecessor
    (B T : List Nat) (h45 : Accept closing45 B (8::16::4::T)) :
    ∃ D, B=8::4::8::2::D := by
  have hn := accepted_length closing45 B (8::16::4::T) (by decide) h45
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
  change frameWindow closing45 ([a,b,c]++F)=[16]++(8::16::4::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c] (exitCarry F.reverse 0)=[16,8,16] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[16,8,16] := by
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
  have hb4 : b=4 := by omega
  have hrC0 : (c+exitCarry F.reverse 0)/10=0 := by omega
  subst b
  have hcl : c/10=0 := by omega
  have dc := Nat.mod_add_div c 10
  have ec := Nat.mod_add_div (c+exitCarry F.reverse 0) 10
  rw [hcl] at dc
  rw [hrC0] at ec
  simp only [Nat.reduceDiv,Nat.add_zero] at h2
  have hc8 : c=8 := by omega
  have hFzero : exitCarry F.reverse 0=0 := by omega
  subst c
  obtain ⟨d,D,rfl⟩ : ∃ d D, F=d::D := by
    cases F with
    | nil =>
      have hw0 := h45.2.2.1
      simp [frameWindow,closing45,window,digits,exitCarry] at hw0
    | cons d D => exact ⟨d,D,rfl⟩
  have hd : d≤18 := bF d (by simp)
  have bD : bounded D := fun x hx => bF x (by simp [hx])
  have hkd : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have hrD0 : (d+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hFzero
  have hp4 := take_window_prefix closing45 [8,4,8,d] D
  have hw4 := h45.2.2.1
  change frameWindow closing45 ([8,4,8,d]++D)=[16]++(8::16::4::T)++[] at hw4
  rw [hw4] at hp4
  have hp40 : prefixFrame closing45 [8,4,8,d] (exitCarry D.reverse 0)=[16,8,16,4] := by
    simpa [closing45] using hp4.symm
  have hp41 : [16,8,16,d%10+(d+exitCarry D.reverse 0)%10]=[16,8,16,4] := by
    simpa [prefixFrame,closing45,digits,exitCarry,hrD0] using hp40
  have heq : d%10+(d+exitCarry D.reverse 0)%10=4 := by simpa using hp41
  have dd := Nat.mod_add_div d 10
  have ed := Nat.mod_add_div (d+exitCarry D.reverse 0) 10
  rw [hrD0] at ed
  have hdq : d/10=0 ∨ d/10=1 := by omega
  have hd2 : d=2 := by
    rcases hdq with hdq|hdq
    all_goals rw [hdq] at dd
    all_goals omega
  subst d
  exact ⟨D,rfl⟩

/-- Complete phases44 and45 cannot produce the phase46 prefix8,16,4.
The predecessor would have prefix8,4,8,2, contradicting its actual
phase44 fourth-cell lower bound. All finite suffixes are retained. -/
theorem phases44_45_no_prefix8164
    (A B T : List Nat)
    (h44 : Accept closing44 A B)
    (h45 : Accept closing45 B (8::16::4::T)) : False := by
  obtain ⟨D,rfl⟩ := earlier14_phase45_prefix8164_predecessor B T h45
  have hlower := earlier14_phase44_848_fourth_lower A D 2 h44
  omega

/-- The exclusion holds on each original independent lap, for the same Q. -/
theorem first228_phase46_no_prefix8164
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+198)%228)=8::16::4::T) : False := by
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
  have ht' : Q (s+2)=8::16::4::T := by simpa only [hr] using ht
  rw [ht'] at h45
  exact phases44_45_no_prefix8164 (Q s) (Q (s+1)) T h44 h45

#print axioms phases44_45_no_prefix8164
#print axioms first228_phase46_no_prefix8164
end N228ClosingPrefix85
