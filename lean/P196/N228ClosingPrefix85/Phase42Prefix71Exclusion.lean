import P196.N228ClosingPrefix85.Phase44EarlierSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing42 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[4],[5],[],true,true,[5],[6],[],true,true,[],[5]⟩
def closing43 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩

theorem table42 : tableFrame 42=closing42 := rfl
theorem table43 : tableFrame 43=closing43 := rfl

private theorem earlier42_phase44_three_cell_formula (A T : List Nat) (x y : Nat)
    (h44 : Accept closing44 A (8::x::y::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+(4+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10)=8 ∧
      (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10=x ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10=y := by
  have hn := accepted_length closing44 A (8::x::y::T) (by decide) h44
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
  have bF : bounded F := fun z hz => h44.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hs : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing44 [a,b,c] F
  have hw := h44.2.2.1
  change frameWindow closing44 ([a,b,c]++F)=[]++(8::x::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing44 [a,b,c] (exitCarry F.reverse 1)=[8,x,y] := by
    simpa [closing44] using hp.symm
  have hp1 :
      [(a+1)%10+(4+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10]=[8,x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem earlier42_phase45_three_cell_formula (A T : List Nat) (x y : Nat)
    (hlen : 3≤A.length) (h45 : Accept closing45 A (x::y::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=16 ∧
      (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=x ∧
      (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hlen
    | cons a A =>
      cases A with
      | nil => simp at hlen
      | cons b A =>
        cases A with
        | nil => simp at hlen
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have bF : bounded F := fun z hz => h45.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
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
  change frameWindow closing45 ([a,b,c]++F)=[16]++(x::y::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c] (exitCarry F.reverse 0)=[16,x,y] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[16,x,y] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem earlier42_phase45_prefix71_scalar (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hq : (a+(b+(c+k)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+k)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+k)/10)%10=7)
    (h2 : (c+(b+a/10)/10)%10+(c+k)%10=1) :
    a=8 ∧ b=3 ∧ c=10 ∧ k=1 := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hal : a/10=0 := by omega
  have hda := Nat.mod_add_div a 10
  have hea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hal] at hda
  rw [hq] at hea
  have ha8 : a=8 := by omega
  have hr0 : (b+(c+k)/10)/10=0 := by omega
  subst a
  simp only [Nat.reduceDiv,Nat.add_zero] at h1 h2
  have hbq : b/10=0 := by omega
  have hdb := Nat.mod_add_div b 10
  have hbr := Nat.mod_add_div (b+(c+k)/10) 10
  rw [hbq] at hdb
  rw [hr0] at hbr
  rw [hbq,Nat.add_zero] at h2
  have hb3 : b=3 := by omega
  have hs1 : (c+k)/10=1 := by omega
  have hdc := Nat.mod_add_div c 10
  have hck := Nat.mod_add_div (c+k) 10
  have hcq : c/10=0 ∨ c/10=1 := by omega
  rw [hs1] at hck
  refine ⟨rfl,hb3,?_⟩
  rcases hcq with hcq|hcq
  all_goals rw [hcq] at hdc
  all_goals omega

private theorem earlier42_tail_ten_scalar (c k : Nat)
    (hc : c≤18) (hk : k≤1)
    (he : c%10+(c+k)/10=10) : c=9 ∧ k=1 := by
  have hr : c%10<10 := Nat.mod_lt _ (by decide)
  have hq : (c+k)/10≤1 := by omega
  have hq1 : (c+k)/10=1 := by omega
  have hd := Nat.mod_add_div c 10
  have hdiv : c/10=0 ∨ c/10=1 := by omega
  rcases hdiv with hdiv|hdiv
  all_goals rw [hdiv] at hd
  all_goals omega

private theorem earlier42_phase44_prefix8310_scalar (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(4+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=3)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=10) :
    (a=3 ∨ a=12) ∧ b=0 ∧ c=9 ∧ k=1 := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have ha_cases : a=3 ∨ a=12 := by
    have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    have he : (a+(b+(c+k)/10)/10)/10=0 ∨
        (a+(b+(c+k)/10)/10)/10=1 := by omega
    have hd := Nat.mod_add_div (a+1) 10
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at h0
      omega
  rcases ha_cases with rfl|rfl
  · have hm : (3+(b+(c+k)/10)/10)%10=3+(b+(c+k)/10)/10 := by omega
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h1 h2
    rw [hm] at h1
    have hr0 : (b+(c+k)/10)/10=0 := by omega
    have hbq : b/10=0 := by omega
    have hdb := Nat.mod_add_div b 10
    rw [hbq] at hdb
    have hb0 : b=0 := by omega
    subst b
    have hqm : ((c+k)/10)%10=(c+k)/10 := Nat.mod_eq_of_lt (by omega)
    have he : c%10+(c+k)/10=10 := by
      simpa only [Nat.reduceDiv,Nat.add_zero,Nat.zero_add,hqm] using h2
    have hck := earlier42_tail_ten_scalar c k hc hk he
    exact ⟨Or.inl rfl,rfl,hck⟩
  · have hm : (12+(b+(c+k)/10)/10)%10=2+(b+(c+k)/10)/10 := by omega
    simp only [Nat.reduceAdd,Nat.reduceDiv] at h1 h2
    rw [hm] at h1
    have hb_cases : b=0 ∨ (b=9 ∧ (c+k)/10=1) := by
      have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
      have hrq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have hdb := Nat.mod_add_div (b+1) 10
      have hbr := Nat.mod_add_div (b+(c+k)/10) 10
      rcases hbq with hbq|hbq <;> rcases hrq with hrq|hrq
      all_goals
        rw [hbq] at hdb
        rw [hrq] at hbr h1
        omega
    rcases hb_cases with rfl|⟨rfl,hq1⟩
    · have hqm : ((c+k)/10)%10=(c+k)/10 := Nat.mod_eq_of_lt (by omega)
      have he : c%10+(c+k)/10=10 := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add,hqm] using h2
      have hck := earlier42_tail_ten_scalar c k hc hk he
      exact ⟨Or.inr rfl,rfl,hck⟩
    · have hrem : (c+1)%10<10 := Nat.mod_lt _ (by decide)
      simp only [hq1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
      omega

private theorem earlier42_phase43_three_cell_formula (A T : List Nat) (x y z : Nat)
    (h43 : Accept closing43 A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=x ∧
      (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=y ∧
      (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10=z := by
  have hn := accepted_length closing43 A (x::y::z::T) (by decide) h43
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
  have ha : a≤18 := h43.1 a (by simp)
  have hb : b≤18 := h43.1 b (by simp)
  have hc : c≤18 := h43.1 c (by simp)
  have bF : bounded F := fun z hz => h43.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::c::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · exact hz
    · have hg := h43.2.1
      change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing43 [a,b,c] F
  have hw := h43.2.2.1
  change frameWindow closing43 ([a,b,c]++F)=[]++(x::y::z::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing43 [a,b,c] (exitCarry F.reverse 0)=[x,y,z] := by
    simpa [closing43] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[x,y,z] := by
    simpa [prefixFrame,closing43,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem earlier42_phase42_three_cell_formula (A T : List Nat) (x y z : Nat)
    (h42 : Accept closing42 A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      a%10+(5+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10)=x ∧
      (b+a/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=y ∧
      (c+(b+a/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=z := by
  have hn := accepted_length closing42 A (x::y::z::T) (by decide) h42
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
  have ha : a≤18 := h42.1 a (by simp)
  have hb : b≤18 := h42.1 b (by simp)
  have hc : c≤18 := h42.1 c (by simp)
  have bF : bounded F := fun z hz => h42.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hs : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing42 [a,b,c] F
  have hw := h42.2.2.1
  change frameWindow closing42 ([a,b,c]++F)=[]++(x::y::z::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing42 [a,b,c] (exitCarry F.reverse 0)=[x,y,z] := by
    simpa [closing42] using hp.symm
  have hp1 :
      [a%10+(5+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[x,y,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing42,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem earlier42_phase43_sources_scalar (a b c k x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : x=3 ∨ x=12)
    (hq : (a+(b+(c+k)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+k)/10)/10)%10=x)
    (h1 : (b+a/10)%10+(b+(c+k)/10)%10=0)
    (h2 : (c+(b+a/10)/10)%10+(c+k)%10=9) :
    a=1 ∨ (a=6 ∧ b=0 ∧ c=4 ∧ k=1) := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hal : a/10=0 := by omega
  have hda := Nat.mod_add_div a 10
  have hea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hal] at hda
  rw [hq] at hea
  rcases hx with hx|hx
  · left
    omega
  · have ha6 : a=6 := by omega
    have hr0 : (b+(c+k)/10)/10=0 := by omega
    have hbq : b/10=0 := by omega
    have hdb := Nat.mod_add_div b 10
    have hbr := Nat.mod_add_div (b+(c+k)/10) 10
    rw [hbq] at hdb
    rw [hr0] at hbr
    rw [hal,Nat.add_zero] at h1 h2
    have hb0 : b=0 := by omega
    have hs0 : (c+k)/10=0 := by omega
    rw [hbq,Nat.add_zero] at h2
    have hdc := Nat.mod_add_div c 10
    have hck := Nat.mod_add_div (c+k) 10
    have hcq : c/10=0 := by omega
    rw [hcq] at hdc
    rw [hs0] at hck
    right
    omega

private theorem earlier42_phase42_no604_scalar (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : a%10+(5+(a+(b+(c+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(c+k)/10)/10)%10=0)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=4) : False := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hac : a=1 ∨ a=10 := by
    have hl : a/10=0 ∨ a/10=1 := by omega
    have he : (a+(b+(c+k)/10)/10)/10=0 ∨
        (a+(b+(c+k)/10)/10)/10=1 := by omega
    have hd := Nat.mod_add_div a 10
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at h0
      omega
  rcases hac with rfl|rfl
  · have hm : (1+(b+(c+k)/10)/10)%10=1+(b+(c+k)/10)/10 := by omega
    simp only [Nat.reduceDiv,Nat.add_zero] at h1
    rw [hm] at h1
    omega
  · have hm : (10+(b+(c+k)/10)/10)%10=(b+(c+k)/10)/10 := by omega
    simp only [Nat.reduceDiv] at h1 h2
    rw [hm] at h1
    have hr0 : (b+(c+k)/10)/10=0 := by omega
    have hb9 : b=9 := by
      have hbq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
      have hd := Nat.mod_add_div (b+1) 10
      rcases hbq with hbq|hbq
      all_goals rw [hbq] at hd
      all_goals omega
    have hs0 : (c+k)/10=0 := by omega
    subst b
    simp only [hs0,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h2
    omega

/-- The two possible phase44 triples that feed phase45 prefix8,3,10
have no complete pair of phase42/43 predecessors. -/
theorem phases42_43_no_prefix309_or1209 (A B T : List Nat) (x : Nat)
    (hx : x=3 ∨ x=12)
    (h42 : Accept closing42 A B)
    (h43 : Accept closing43 B (x::0::9::T)) : False := by
  obtain ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,h0,h1,h2⟩ :=
    earlier42_phase43_three_cell_formula B T x 0 9 h43
  have hcases := earlier42_phase43_sources_scalar a b c (exitCarry F.reverse 0)
    x ha hb hc hk hx hq h0 h1 h2
  rcases hcases with ha1|⟨ha6,hb0,hc4,_⟩
  · subst a
    obtain ⟨d,e,f,G,hG,bG,hd,he,hf,hkg,hhead,_,_⟩ :=
      earlier42_phase42_three_cell_formula A F 1 b c h42
    omega
  · subst a
    subst b
    subst c
    obtain ⟨d,e,f,G,hG,bG,hd,he,hf,hkg,hhead,hsecond,hthird⟩ :=
      earlier42_phase42_three_cell_formula A F 6 0 4 h42
    exact earlier42_phase42_no604_scalar d e f (exitCarry G.reverse 0)
      hd he hf hkg hhead hsecond hthird

/-- Four full actual predecessor edges exclude phase46 prefix7,1.
The length premise is supplied by later actual carries in the original wrapper. -/
theorem phases42_43_44_45_no_prefix71 (A B C D T : List Nat)
    (hlen : 3≤D.length)
    (h42 : Accept closing42 A B) (h43 : Accept closing43 B C)
    (h44 : Accept closing44 C D) (h45 : Accept closing45 D (7::1::T)) : False := by
  obtain ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,h0,h1,h2⟩ :=
    earlier42_phase45_three_cell_formula D T 7 1 hlen h45
  obtain ⟨ha8,hb3,hc10,_⟩ := earlier42_phase45_prefix71_scalar
    a b c (exitCarry F.reverse 0) ha hb hc hk hq h0 h1 h2
  subst a
  subst b
  subst c
  obtain ⟨d,e,f,G,rfl,bG,hd,he,hf,hkg,hhead,hsecond,hthird⟩ :=
    earlier42_phase44_three_cell_formula C F 3 10 h44
  obtain ⟨hdcase,he0,hf9,_⟩ := earlier42_phase44_prefix8310_scalar
    d e f (exitCarry G.reverse 1) hd he hf hkg hhead hsecond hthird
  subst e
  subst f
  exact phases42_43_no_prefix309_or1209 A B G d hdcase h42 h43

/-- The exclusion uses each of the three original independent laps. -/
theorem first228_phase46_no_prefix71
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (hlen : 3≤(Q ((76*k.val+198)%228)).length)
    (ht : Q ((76*k.val+198)%228)=7::1::T) : False := by
  let s := (76*k.val+194)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm0 : s%76=42 := by dsimp [s]; omega
  have hm1 : (s+1)%76=43 := by dsimp [s]; omega
  have hm2 : (s+2)%76=44 := by dsimp [s]; omega
  have hm3 : (s+3)%76=45 := by dsimp [s]; omega
  have hr : s+4=(76*k.val+198)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h42 : Accept closing42 (Q s) (Q (s+1)) := by
    simpa only [hm0,table42,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h43 : Accept closing43 (Q (s+1)) (Q (s+2)) := by
    have hn : s+1+1=s+2 := by omega
    simpa only [hm1,table43,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have h44 : Accept closing44 (Q (s+2)) (Q (s+3)) := by
    have hn : s+2+1=s+3 := by omega
    simpa only [hm2,table44,hn,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have h45 : Accept closing45 (Q (s+3)) (Q (s+4)) := by
    have hn : s+3+1=s+4 := by omega
    simpa only [hm3,table45,hn,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4] using hl (s+3) hs3
  have hn := accepted_length closing45 (Q (s+3)) (Q (s+4)) (by decide) h45
  have hlen' : 3≤(Q (s+3)).length := by rw [←hr] at hlen; omega
  have ht' : Q (s+4)=7::1::T := by rw [hr]; exact ht
  rw [ht'] at h45
  exact phases42_43_44_45_no_prefix71
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T hlen' h42 h43 h44 h45

/-- Original phase50 prefix6,9 has a unique phase46 two-cell prefix.
Every intermediate word, full Accept edge and actual suffix carry is retained. -/
theorem first228_phase50_prefix69_phase46_prefix1610
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T) :
    ∃ H J F G,
      bounded H ∧ bounded J ∧ bounded F ∧ bounded G ∧
      Q ((76*k.val+198)%228)=16::10::H ∧
      Q ((76*k.val+199)%228)=14::8::J ∧
      Q ((76*k.val+200)%228)=9::18::F ∧
      Q ((76*k.val+201)%228)=2::9::G ∧
      exitCarry J.reverse 0=1 ∧ exitCarry G.reverse 0=1 ∧
      Accept closing46 (16::10::H) (14::8::J) ∧
      Accept closing47 (14::8::J) (9::18::F) ∧
      Accept closing48 (9::18::F) (2::9::G) ∧
      Accept closing49 (2::9::G) (6::9::T) := by
  obtain ⟨a,b,H,J,F,G,bH,bJ,bF,bG,hH,hJ,hF,hG,hJcarry,hGcarry,e46,e47,e48,e49,hcases⟩ :=
    first228_phase50_prefix69_phase46_two_sources Q h k T h50
  have hJlen : 1≤J.length := by
    cases J with
    | nil => simp [exitCarry] at hJcarry
    | cons j J => simp
  have hn46 := accepted_length closing46 (a::b::H) (14::8::J) (by decide) e46
  simp only [List.length_cons] at hn46
  have hlen : 3≤(Q ((76*k.val+198)%228)).length := by
    rw [hH]
    simp only [List.length_cons]
    omega
  rcases hcases with ⟨ha7,hb1⟩|⟨ha16,hb10⟩
  · have hbad : Q ((76*k.val+198)%228)=7::1::H := by
      simpa only [ha7,hb1] using hH
    exact False.elim (first228_phase46_no_prefix71 Q h k H hlen hbad)
  · have hgood : Q ((76*k.val+198)%228)=16::10::H := by
      simpa only [ha16,hb10] using hH
    have e46' : Accept closing46 (16::10::H) (14::8::J) := by
      simpa only [ha16,hb10] using e46
    exact ⟨H,J,F,G,bH,bJ,bF,bG,hgood,hJ,hF,hG,hJcarry,hGcarry,e46',e47,e48,e49⟩

#print axioms phases42_43_no_prefix309_or1209
#print axioms phases42_43_44_45_no_prefix71
#print axioms first228_phase46_no_prefix71
#print axioms first228_phase50_prefix69_phase46_prefix1610
end N228ClosingPrefix85
