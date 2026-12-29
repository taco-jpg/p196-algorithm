import P196.N228ClosingPrefix85.Phase46PairExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing44 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[4],[],true,true,[1],[5],[],true,true,[],[5]⟩
def closing45 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],false,true,[16],[]⟩

theorem table44 : tableFrame 44=closing44 := rfl
theorem table45 : tableFrame 45=closing45 := rfl

private theorem phase44_three_cell_formula (A T : List Nat) (x y : Nat)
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

private theorem phase44_prefix8_bounds_scalar (a b c k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(4+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=x)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=y) :
    (x=3 → y≤10) ∧ (x=8 → 4≤y) := by
  have hs : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have hm : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hbr := Nat.mod_add_div (b+(c+k)/10) 10
  have hcm : (c+(b+(a+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  constructor
  all_goals intro hx
  all_goals
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hm with hm|hm
  all_goals
    rw [hl] at hda
    rw [he] at hea
    rw [hm] at hdb
    rw [hr] at hbr
    omega

private theorem phase44_prefix8_bounds (A T : List Nat) (x y : Nat)
    (h44 : Accept closing44 A (8::x::y::T)) :
    (x=3 → y≤10) ∧ (x=8 → 4≤y) := by
  obtain ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,h0,h1,h2⟩ :=
    phase44_three_cell_formula A T x y h44
  exact phase44_prefix8_bounds_scalar a b c (exitCarry F.reverse 1) x y
    ha hb hc hk h0 h1 h2

private theorem phase45_three_cell_formula (A T : List Nat) (x y : Nat)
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

private theorem phase45_bad_pair_sources_scalar (a b c k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hq : (a+(b+(c+k)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+k)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+k)/10)%10=x)
    (h2 : (c+(b+a/10)/10)%10+(c+k)%10=y)
    (hbad : (x=7 ∧ y=10) ∨ (x=16 ∧ y=1)) :
    a=8 ∧ ((x=7 ∧ y=10 ∧ b=3 ∧ c=15 ∧ k=0) ∨
      (x=16 ∧ y=1 ∧ b=8 ∧ c=0 ∧ k=1)) := by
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
  have hdc := Nat.mod_add_div c 10
  have hck := Nat.mod_add_div (c+k) 10
  have hcq : c/10=0 ∨ c/10=1 := by omega
  refine ⟨rfl,?_⟩
  rcases hbad with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hb3 : b=3 := by omega
    have hs1 : (c+k)/10=1 := by omega
    rw [hs1] at hck
    rcases hcq with hcq|hcq
    all_goals rw [hcq] at hdc
    all_goals omega
  · have hb8 : b=8 := by omega
    have hs0 : (c+k)/10=0 := by omega
    rw [hs0] at hck
    rcases hcq with hcq|hcq
    all_goals rw [hcq] at hdc
    all_goals omega

/-- Two phase46 pairs have incompatible phase45 triples at physical width at
least three. Both actual preceding edges, including their borders, are used. -/
theorem phases44_45_no_two_pairs (A B T : List Nat) (x y : Nat)
    (hlen : 3≤B.length) (h44 : Accept closing44 A B)
    (h45 : Accept closing45 B (x::y::T))
    (hbad : (x=7 ∧ y=10) ∨ (x=16 ∧ y=1)) : False := by
  obtain ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,h0,h1,h2⟩ :=
    phase45_three_cell_formula B T x y hlen h45
  obtain ⟨ha8,hs⟩ := phase45_bad_pair_sources_scalar a b c
    (exitCarry F.reverse 0) x y ha hb hc hk hq h0 h1 h2 hbad
  subst a
  have hbounds := phase44_prefix8_bounds A F b c h44
  rcases hs with ⟨_,_,hb3,hc15,_⟩|⟨_,_,hb8,hc0,_⟩
  · have hn := hbounds.1 hb3
    omega
  · have hn := hbounds.2 hb8
    omega

/-- The exclusion is transported on each original independent lap. -/
theorem first228_phase46_no_two_pairs
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x y : Nat)
    (hlen : 3≤(Q ((76*k.val+198)%228)).length)
    (ht : Q ((76*k.val+198)%228)=x::y::T)
    (hbad : (x=7 ∧ y=10) ∨ (x=16 ∧ y=1)) : False := by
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
  have hlength := accepted_length closing45 (Q (s+1)) (Q (s+2)) (by decide) h45
  have hb : 3≤(Q (s+1)).length := by rw [hr] at hlen; omega
  have ht' : Q (s+2)=x::y::T := by simpa only [hr] using ht
  rw [ht'] at h45
  exact phases44_45_no_two_pairs (Q s) (Q (s+1)) T x y hb h44 h45 hbad

private theorem earlier44_phase46_two_cell_formula (A T : List Nat) (x y : Nat)
    (h46 : Accept closing46 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+1)%10+(6+(a+(b+exitCarry F.reverse 0)/10)/10)=x ∧
      (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 0)/10)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing46 A (x::y::T) (by decide) h46
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have bF : bounded F := fun z hz => h46.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 0)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 0)/10)/10=1 := by omega
  have hp := take_window_prefix closing46 [a,b] F
  have hw := h46.2.2.1
  change frameWindow closing46 ([a,b]++F)=[]++(x::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing46 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing46] using hp.symm
  have hp1 :
      [(a+1)%10+(6+(a+(b+exitCarry F.reverse 0)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 0)/10)%10]=[x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hp1.1,hp1.2.1⟩

private theorem earlier44_phase47_two_cell_formula (A T : List Nat) (x y : Nat)
    (h47 : Accept closing47 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+(b+exitCarry F.reverse 0)/10)/10=1 ∧
      (a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10=x ∧
      (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    have hn := accepted_length closing47 A (x::y::T) (by decide) h47
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have bF : bounded F := fun z hz => h47.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have he : exitCarry (a::b::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => h47.1 z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::F).reverse 0=1 := by
    have hg := h47.2.1
    change (if exitCarry (a::b::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hq : (a+(b+exitCarry F.reverse 0)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing47 [a,b] F
  have hw := h47.2.2.1
  change frameWindow closing47 ([a,b]++F)=[]++(x::y::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing47 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing47,f1] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10]=[x,y] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hq,hp1.1,hp1.2.1⟩

private theorem phase47_prefix918_sources_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+k)/10)%10=9)
    (h1 : (b+(a+1)/10)%10+(b+k)%10=18) :
    a=14 ∧ b=8 ∧ k=1 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rw [hq] at hea
  rcases hl with hl|hl <;> rcases hr with hr|hr <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [hr] at hdk
    rw [hbq] at hdb
    omega

private theorem phase46_prefix148_sources_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(6+(a+(b+k)/10)/10)=14)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=8) :
    (a=7 ∨ a=16) ∧ (b=1 ∨ b=10) := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hbq : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have hda := Nat.mod_add_div (a+1) 10
  have hea := Nat.mod_add_div (a+(b+k)/10) 10
  have hdb := Nat.mod_add_div (b+(a+1)/10) 10
  have hdk := Nat.mod_add_div (b+k) 10
  rcases hl with hl|hl <;> rcases hr with hr|hr <;>
    rcases he with he|he <;> rcases hbq with hbq|hbq
  all_goals
    rw [hl] at hda
    rw [he] at hea
    rw [hr] at hdk
    rw [hbq] at hdb
    omega

/-- The actual phase50 prefix6,9 now has only two phase46 prefixes. The
nonzero carry of the actual phase49 remainder supplies the required width;
no extra width premise or identification of the three laps is introduced. -/
theorem first228_phase50_prefix69_phase46_two_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T) :
    ∃ a b H J F G,
      bounded H ∧ bounded J ∧ bounded F ∧ bounded G ∧
      Q ((76*k.val+198)%228)=a::b::H ∧
      Q ((76*k.val+199)%228)=14::8::J ∧
      Q ((76*k.val+200)%228)=9::18::F ∧
      Q ((76*k.val+201)%228)=2::9::G ∧
      exitCarry J.reverse 0=1 ∧ exitCarry G.reverse 0=1 ∧
      Accept closing46 (a::b::H) (14::8::J) ∧
      Accept closing47 (14::8::J) (9::18::F) ∧
      Accept closing48 (9::18::F) (2::9::G) ∧
      Accept closing49 (2::9::G) (6::9::T) ∧
      ((a=7 ∧ b=1) ∨ (a=16 ∧ b=10)) := by
  obtain ⟨F,G,bF,bG,hF,hG,hGcarry,e48,e49⟩ :=
    first228_phase50_prefix69_earlier_source Q h k T h50
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr1 : s+1=(76*k.val+199)%228 := by dsimp [s]; omega
  have hr2 : s+2=(76*k.val+200)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have hF' : Q (s+2)=9::18::F := by rw [hr2]; exact hF
  rw [hF'] at h47
  obtain ⟨a,b,J,hJ,bJ,ha,hb,hkc,hq,h0,h1⟩ :=
    earlier44_phase47_two_cell_formula (Q (s+1)) F 9 18 h47
  obtain ⟨ha14,hb8,hJcarry⟩ :=
    phase47_prefix918_sources_scalar a b (exitCarry J.reverse 0) ha hb hkc hq h0 h1
  have hJ' : Q (s+1)=14::8::J := by simpa only [ha14,hb8] using hJ
  have e47 : Accept closing47 (14::8::J) (9::18::F) := by
    simpa only [hJ'] using h47
  have e46 : Accept closing46 (Q s) (14::8::J) := by
    simpa only [hJ'] using h46
  obtain ⟨c,d,H,hH,bH,hc,hd,hkc,hc0,hc1⟩ :=
    earlier44_phase46_two_cell_formula (Q s) J 14 8 e46
  have hcs := phase46_prefix148_sources_scalar c d (exitCarry H.reverse 0)
    hc hd hkc hc0 hc1
  have hGlen : 1≤G.length := by
    cases G with
    | nil => simp [exitCarry] at hGcarry
    | cons g G => simp
  have hn48 := accepted_length closing48 (9::18::F) (2::9::G) (by decide) e48
  have hn47 := accepted_length closing47 (14::8::J) (9::18::F) (by decide) e47
  have hn46 := accepted_length closing46 (Q s) (14::8::J) (by decide) e46
  simp only [List.length_cons] at hn48 hn47 hn46
  have hlen : 3≤(Q s).length := by omega
  have hlen' : 3≤(Q ((76*k.val+198)%228)).length := by simpa only [s] using hlen
  have hH' : Q ((76*k.val+198)%228)=c::d::H := by simpa only [s] using hH
  have hcases : (c=7 ∧ d=1) ∨ (c=16 ∧ d=10) := by
    rcases hcs with ⟨hc7|hc16,hd1|hd10⟩
    · exact Or.inl ⟨hc7,hd1⟩
    · have hbad : Q ((76*k.val+198)%228)=7::10::H := by
        simpa only [hc7,hd10] using hH'
      exact False.elim (first228_phase46_no_two_pairs Q h k H 7 10 hlen' hbad
        (Or.inl ⟨rfl,rfl⟩))
    · have hbad : Q ((76*k.val+198)%228)=16::1::H := by
        simpa only [hc16,hd1] using hH'
      exact False.elim (first228_phase46_no_two_pairs Q h k H 16 1 hlen' hbad
        (Or.inr ⟨rfl,rfl⟩))
    · exact Or.inr ⟨hc16,hd10⟩
  have e46' : Accept closing46 (c::d::H) (14::8::J) := by
    simpa only [hH] using e46
  exact ⟨c,d,H,J,F,G,bH,bJ,bF,bG,hH',by simpa only [hr1] using hJ',
    hF,hG,hJcarry,hGcarry,e46',e47,e48,e49,hcases⟩

#print axioms phases44_45_no_two_pairs
#print axioms first228_phase46_no_two_pairs
#print axioms first228_phase50_prefix69_phase46_two_sources
end N228ClosingPrefix85
