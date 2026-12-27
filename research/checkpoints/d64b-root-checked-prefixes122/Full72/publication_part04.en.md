> **English reading copy.** The exact frozen original remains at [publication_part04.md](publication_part04.md) (SHA-256 4efad34c0810724d61aacc13a516966bc19cd674f92cf58f988e74acfcf57b0c). This line-preserving copy translates only conversational substitutions; all proof code, logs, mathematical scope, and recorded outcomes remain unchanged.

# Full72 repair01 — exact checked source 3/3

Concatenate only the Lean blocks from parts 1–3, in order, with no added separator. Full source: `f9748c2d7fe8f5a6c0dd7a7743ba0b228bc64e0f`, SHA256 `ff59e5ee05bf76da74735cc3d8770fedd0619274d30b1a08be32d2da12c0ece9`, `110315` UTF-8 bytes. This part: SHA256 `29c09762a34f337862248ab1c86f75616e559f60ca7531e2db29be081d3d5a1d`, `30331` bytes.

The local full72 check completed with exit `0`, `34` clean audits, and `5` original-Q finals. The separate direct consumer remains pending.

```lean
    all_goals simpa using h3
  · apply (follow9_cases d k hd hk).2
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
    all_goals simpa using h3

/-- After shifted prefix8,4,8,9 the next output is positive.
When it is4, the following output is at most12. -/
theorem phase44_prefix8489_next_bounds
    (a b c d e f k j z : Nat)
    (ha : a=3 ∨ a=12) (hb : b=1 ∨ b=10)
    (hc : c=7 ∨ c=16) (hd : d=2 ∨ d=11)
    (he : e≤18) (hf : f≤18) (hk : k≤1)
    (h4 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+(f+k)/10)/10)%10=j)
    (h5 :
      (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+
        (e+(f+k)/10)%10=z) :
    1≤j ∧ (j=4 → z≤12) := by
  have rf : (f+k)/10≤1 := by omega
  have re : (e+(f+k)/10)/10≤1 := by omega
  have rfCases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have reCases : (e+(f+k)/10)/10=0 ∨ (e+(f+k)/10)/10=1 := by omega
  have z_of_e : (e=2 ∨ e=11) → z≤12 := by
    intro ee
    have hm : (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10<10 :=
      Nat.mod_lt _ (by decide)
    have hh : (e+(f+k)/10)%10≤3 := by
      rcases ee with rfl|rfl <;> rcases rfCases with h|h
      all_goals simp [h]
    omega
  rcases hd with rfl|rfl
  · have h4' : e%10+(2+(e+(f+k)/10)/10)%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
      all_goals simpa using h4
    have hh : 1≤(2+(e+(f+k)/10)/10)%10 := by
      rcases reCases with h|h
      all_goals simp [h]
    refine ⟨by omega,?_⟩
    intro hj
    apply z_of_e
    apply (follow4_cases e ((f+k)/10) he rf).1
    simpa [hj] using h4'
  · have h4' : (e+1)%10+(11+(e+(f+k)/10)/10)%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
      all_goals simpa using h4
    have hh : 1≤(11+(e+(f+k)/10)/10)%10 := by
      rcases reCases with h|h
      all_goals simp [h]
    refine ⟨by omega,?_⟩
    intro hj
    apply z_of_e
    apply (follow4_cases e ((f+k)/10) he rf).2
    simpa [hj] using h4'

/-- The other possible shifted prefix8,4,3 has third source2 or11. -/
theorem phase44_prefix843_source_heads
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+k)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=3) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧ (c=2 ∨ c=11) := by
  have kk : (c+k)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head84 a b ((c+k)/10) ha hb kk h0 h1
  refine ⟨aa,bb,?_⟩
  rcases bb with rfl|rfl
  · apply (third84_cases c k hc hk).2.2.1
    rcases aa with rfl|rfl
    all_goals simpa using h2
  · apply (third84_cases c k hc hk).2.2.2
    rcases aa with rfl|rfl
    all_goals simpa using h2

/-- Such a third source bounds the fourth output by12. -/
theorem phase44_prefix843_fourth_upper
    (a b c d k j : Nat)
    (hc : c=2 ∨ c=11) (hd : d≤18) (hk : k≤1)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=j) :
    j≤12 := by
  have q : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have hm : (d+(c+(b+(a+1)/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hh : (c+(d+k)/10)%10≤3 := by
    rcases hc with rfl|rfl <;> rcases q with h|h
    all_goals simp [h]
  omega

#print axioms phase44_prefix8489_source_heads
#print axioms phase44_prefix8489_next_bounds
#print axioms phase44_prefix843_source_heads
#print axioms phase44_prefix843_fourth_upper
#check "D64B_C14_EARLIER_SHIFTED02_COMPLETE"

end N228ClosingPrefix85.C14EarlierShifted

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem last14_six_source
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (U T : List Nat) (x y z u v w : Nat) (hg : Geometry f)
    (h : Accept f U (x::y::z::u::v::w::T)) :
    ∃ a b c d e f0 F, U=a::b::c::d::e::f0::F := by
  have hn := accepted_length f U (x::y::z::u::v::w::T) hg h
  cases U with
  | nil => simp at hn
  | cons a U =>
    cases U with
    | nil => simp at hn
    | cons b U =>
      cases U with
      | nil => simp at hn
      | cons c U =>
        cases U with
        | nil => simp at hn
        | cons d U =>
          cases U with
          | nil => simp at hn
          | cons e U =>
            cases U with
            | nil => simp at hn
            | cons f0 F => exact ⟨a,b,c,d,e,f0,F,rfl⟩

private theorem last14_prefix_six
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d e f0 x y z u v w : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::e::f0::A) (x::y::z::u::v::w::B)) :
    prefixFrame f [a,b,c,d,e,f0] (exitCarry A.reverse f.highIn)=[x,y,z,u,v,w] := by
  have hp := take_window_prefix f [a,b,c,d,e,f0] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d,e,f0]++A)=f.targetLeft++(x::y::z::u::v::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem last14_phase45_six_data
    (U T : List Nat) (x y z u v w : Nat)
    (h : Accept closing45 U (x::y::z::u::v::w::T)) :
    ∃ a b c d e f0 F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧ f0≤18 ∧
      U=a::b::c::d::e::f0::F ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)%10=16 ∧
      (b+a/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)%10=x ∧
      (c+(b+a/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)%10=y ∧
      (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)%10=z ∧
      (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 0)/10)%10=u ∧
      (f0+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f0+exitCarry F.reverse 0)%10=v := by
  obtain ⟨a,b,c,d,e,f0,F,rfl⟩ :=
    last14_six_source closing45 U T x y z u v w (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have he : e≤18 := h.1 e (by simp)
  have hf0 : f0≤18 := h.1 f0 (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::e::f0::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::e::f0::F).reverse 0=0
    · exact hz
    · have hg := h.2.1
      change (if exitCarry (a::b::c::d::e::f0::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d,e,f0] F
  have hw := h.2.2.1
  change frameWindow closing45 ([a,b,c,d,e,f0]++F)=[16]++(x::y::z::u::v::w::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c,d,e,f0] (exitCarry F.reverse 0)=[16,x,y,z,u,v] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 0)/10)%10,
       (f0+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f0+exitCarry F.reverse 0)%10]=[16,x,y,z,u,v] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,e,f0,F,bF,ha,hb,hc,hd,he,hf0,rfl,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1,hp1.2.2.2.2.1,hp1.2.2.2.2.2.1⟩

private theorem last14_phase45_five_data
    (U T : List Nat) (x y z u v : Nat)
    (h : Accept closing45 U (x::y::z::u::v::T)) :
    ∃ a b c d e F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧
      U=a::b::c::d::e::F ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)%10=16 ∧
      (b+a/10)%10+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)%10=x ∧
      (c+(b+a/10)/10)%10+(c+(d+(e+exitCarry F.reverse 0)/10)/10)%10=y ∧
      (d+(c+(b+a/10)/10)/10)%10+(d+(e+exitCarry F.reverse 0)/10)%10=z ∧
      (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+exitCarry F.reverse 0)%10=u := by
  obtain ⟨a,b,c,d,e,F,rfl⟩ :=
    last14_five_source closing45 U T x y z u v (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have he : e≤18 := h.1 e (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::e::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::e::F).reverse 0=0
    · exact hz
    · have hg := h.2.1
      change (if exitCarry (a::b::c::d::e::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d,e] F
  have hw := h.2.2.1
  change frameWindow closing45 ([a,b,c,d,e]++F)=[16]++(x::y::z::u::v::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c,d,e] (exitCarry F.reverse 0)=[16,x,y,z,u] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+(e+exitCarry F.reverse 0)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+(e+exitCarry F.reverse 0)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+exitCarry F.reverse 0)%10]=[16,x,y,z,u] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,e,F,bF,ha,hb,hc,hd,he,rfl,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1,hp1.2.2.2.2.1⟩

private theorem last14_phase44_six_data
    (U T : List Nat) (x y z u v w : Nat)
    (h : Accept closing44 U (x::y::z::u::v::w::T)) :
    ∃ a b c d e f0 F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧ f0≤18 ∧
      U=a::b::c::d::e::f0::F ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+4+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10=x ∧
      (b+(a+1)/10)%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)%10=y ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)%10=z ∧
      (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)%10=u ∧
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)%10=v ∧
      (f0+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 1)/10)%10=w := by
  obtain ⟨a,b,c,d,e,f0,F,rfl⟩ :=
    last14_six_source closing44 U T x y z u v w (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have he : e≤18 := h.1 e (by simp)
  have hf0 : f0≤18 := h.1 f0 (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have q5 : (f0+exitCarry F.reverse 1)/10≤1 := by omega
  have q4 : (e+(f0+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have q3 : (d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have q2 : (c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10≤1 := by omega
  have q1 : (b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10≤1 := by omega
  have q0 : (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10=0 ∨ (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_six closing44
    a b c d e f0 x y z u v w F T rfl h
  have hp1 :
      [(a+1)%10+4+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)%10,
       (f0+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 1)/10)%10]=[x,y,z,u,v,w] := by
    rcases q0 with q0|q0
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,q0,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,e,f0,F,bF,ha,hb,hc,hd,he,hf0,rfl,hk,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1,hp1.2.2.2.2.1,hp1.2.2.2.2.2.1⟩

private theorem last14_phase44_four_data
    (U T : List Nat) (x y z u : Nat)
    (h : Accept closing44 U (x::y::z::u::T)) :
    ∃ a b c d F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧
      U=a::b::c::d::F ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+4+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=x ∧
      (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)%10=y ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry F.reverse 1)/10)/10)%10=z ∧
      (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry F.reverse 1)/10)%10=u := by
  obtain ⟨a,b,c,d,F,rfl⟩ :=
    last14_four_source closing44 U T x y z u (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have q3 : (d+exitCarry F.reverse 1)/10≤1 := by omega
  have q2 : (c+(d+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have q1 : (b+(c+(d+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have q0 : (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=0 ∨ (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_four closing44
    a b c d x y z u F T rfl h
  have hp1 :
      [(a+1)%10+4+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry F.reverse 1)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry F.reverse 1)/10)%10]=[x,y,z,u] := by
    rcases q0 with q0|q0
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,q0,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,F,bF,ha,hb,hc,hd,rfl,hk,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1⟩


/-- A complete closing44 edge retains the fifth/sixth output bounds
for the actual prefix8,8,13,18 and its same bounded source tail. -/
theorem phase44_prefix881318_next_bounds
    (U T : List Nat) (j z : Nat)
    (h44 : Accept closing44 U (8::8::13::18::j::z::T)) :
    j≤9 ∧ (j=9 → z≤9) := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,rfl,hk,
      h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase44_six_data U T 8 8 13 18 j z h44
  have qf : (f+exitCarry F.reverse 1)/10≤1 := by omega
  have qe : (e+(f+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have qd : (d+(e+(f+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have hh := C14EarlierShifted.phase44_prefix8813_source_heads
    a b c ((d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)
    ha hb hc qd h0 h1 h2
  exact C14EarlierShifted.phase44_prefix881318_next_bounds
    a b c d e f (exitCarry F.reverse 1) j z
    hh.1 hh.2.1 hh.2.2 hd he hf hk h3 h4 h5

/-- The same complete closing44 prefix8,4,8,9 has a positive fifth
coefficient; if that coefficient is4, its sixth is at most12. -/
theorem phase44_prefix8489_next_bounds
    (U T : List Nat) (j z : Nat)
    (h44 : Accept closing44 U (8::4::8::9::j::z::T)) :
    1≤j ∧ (j=4 → z≤12) := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,rfl,hk,
      h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase44_six_data U T 8 4 8 9 j z h44
  have qf : (f+exitCarry F.reverse 1)/10≤1 := by omega
  have qe : (e+(f+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have hh := C14EarlierShifted.phase44_prefix8489_source_heads
    a b c d ((e+(f+exitCarry F.reverse 1)/10)/10)
    ha hb hc hd qe h0 h1 h2 h3
  exact C14EarlierShifted.phase44_prefix8489_next_bounds
    a b c d e f (exitCarry F.reverse 1) j z
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 he hf hk h4 h5

/-- A complete closing44 output beginning8,4,3 has fourth at most12.
The actual fourth source cell and its residual carry are retained. -/
theorem phase44_prefix843_fourth_upper
    (U T : List Nat) (j : Nat)
    (h44 : Accept closing44 U (8::4::3::j::T)) : j≤12 := by
  obtain ⟨a,b,c,d,F,bF,ha,hb,hc,hd,rfl,hk,h0,h1,h2,h3⟩ :=
    last14_phase44_four_data U T 8 4 3 j h44
  have qd : (d+exitCarry F.reverse 1)/10≤1 := by omega
  have hh := C14EarlierShifted.phase44_prefix843_source_heads
    a b c ((d+exitCarry F.reverse 1)/10) ha hb hc qd h0 h1 h2
  exact C14EarlierShifted.phase44_prefix843_fourth_upper
    a b c d (exitCarry F.reverse 1) j hh.2.2 hd hk h3

#print axioms phase44_prefix881318_next_bounds
#print axioms phase44_prefix8489_next_bounds
#print axioms phase44_prefix843_fourth_upper

/-- The checked six-cell aligned inverse and the same preceding
closing44 edge exclude17,7,18 with each retained fourth/fifth pair.
The explicit sixth target cell supplies the necessary source width. -/
theorem phases44_45_no_prefix17718_fifth
    (U V T : List Nat) (u v w : Nat)
    (h44 : Accept closing44 U V)
    (h45 : Accept closing45 V (17::7::18::u::v::w::T))
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) : False := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,hV,hk,
      hq,h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase45_six_data V T 17 7 18 u v w h45
  obtain ⟨rfl,rfl,rfl,rfl,hcases⟩ :=
    C14PreviousAligned.aligned_prefix1617718_six_source_cases
      a b c d e f (exitCarry F.reverse 0) u v
      ha hb hc hd he hf hk hq h0 h1 h2 h3 h4 h5 huv
  have e44 : Accept closing44 U (8::8::13::18::e::f::F) := by
    simpa only [hV] using h44
  have hbnd := phase44_prefix881318_next_bounds U F e f e44
  rcases hcases with ⟨hu,he9,hvs⟩|⟨hu,hv,he14,hf8,hk0⟩
  · have hfle : f≤9 := hbnd.2 he9
    rcases hvs with ⟨hv8,hf13,hk1⟩|⟨hv17,hf18,hk0⟩
    · have hbad : 13≤9 := by simpa only [hf13] using hfle
      exact (by decide : ¬(13≤9)) hbad
    · have hbad : 18≤9 := by simpa only [hf18] using hfle
      exact (by decide : ¬(18≤9)) hbad
  · have hbad : 14≤9 := by simpa only [he14] using hbnd.1
    exact (by decide : ¬(14≤9)) hbad

/-- The alternative8,16,18 is incompatible with its same actual
preceding closing44 edge for all retained fourth/fifth pairs. -/
theorem phases44_45_no_prefix81618_fifth
    (U V T : List Nat) (u v w : Nat)
    (h44 : Accept closing44 U V)
    (h45 : Accept closing45 V (8::16::18::u::v::w::T))
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) : False := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,hV,hk,
      hq,h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase45_six_data V T 8 16 18 u v w h45
  obtain ⟨rfl,rfl,rfl,rfl,hcases⟩ :=
    C14PreviousAligned.aligned_prefix1681618_six_source_cases
      a b c d e f (exitCarry F.reverse 0) u v
      ha hb hc hd he hf hk hq h0 h1 h2 h3 h4 h5 huv
  have e44 : Accept closing44 U (8::4::8::9::e::f::F) := by
    simpa only [hV] using h44
  have hbnd := phase44_prefix8489_next_bounds U F e f e44
  rcases hcases with ⟨hu,he0,hvs⟩|⟨hu,hv,he4,hf18,hk1⟩
  · have hbad : 1≤0 := by simpa only [he0] using hbnd.1
    exact (by decide : ¬(1≤0)) hbad
  · have hfle : f≤12 := hbnd.2 he4
    have hbad : 18≤12 := by simpa only [hf18] using hfle
    exact (by decide : ¬(18≤12)) hbad

/-- The surviving8,7,9,0 route has the actual preceding source
8,4,3,9,10, with reverse exit0 on the same arbitrary suffix. -/
theorem phases44_45_prefix8790_source
    (U V E : List Nat) (v : Nat)
    (h44 : Accept closing44 U V)
    (h45 : Accept closing45 V (8::7::9::0::v::E)) :
    ∃ F, bounded F ∧ V=8::4::3::9::10::F ∧
      exitCarry F.reverse 0=0 ∧
      Accept closing45 (8::4::3::9::10::F) (8::7::9::0::v::E) ∧
      F.length=E.length := by
  obtain ⟨a,b,c,d,e,F,bF,ha,hb,hc,hd,he,hV,hk,hq,h0,h1,h2,h3,h4⟩ :=
    last14_phase45_five_data V E 8 7 9 0 v h45
  obtain ⟨rfl,rfl,rfl,hcases⟩ :=
    C14PreviousAligned.aligned_prefix168790_five_source_cases
      a b c d e (exitCarry F.reverse 0)
      ha hb hc hd he hk hq h0 h1 h2 h3 h4
  have e44 : Accept closing44 U (8::4::3::d::e::F) := by
    simpa only [hV] using h44
  have hbnd := phase44_prefix843_fourth_upper U (e::F) d e44
  rcases hcases with ⟨hd9,he10,hk0⟩|⟨hd14,he9,hk1⟩
  · have hVfull : V=8::4::3::9::10::F := by
      simpa only [hd9,he10] using hV
    have e45 : Accept closing45
        (8::4::3::9::10::F) (8::7::9::0::v::E) := by
      simpa only [hVfull] using h45
    have hn := accepted_length closing45
      (8::4::3::9::10::F) (8::7::9::0::v::E) (by decide) e45
    have hFE : F.length=E.length := by simpa using hn.symm
    exact ⟨F,bF,hVfull,hk0,e45,hFE⟩
  · have hbad : 14≤12 := by simpa only [hd14] using hbnd
    exact False.elim ((by decide : ¬(14≤12)) hbad)

private theorem last14_original_closing44
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3) :
    Accept closing44 (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) := by
  let s : Nat := (76*k.val+196)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=44 := by dsimp [s]; omega
  have hr : (76*k.val+197)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing44 (Q s) (Q (s+1)) := by
    simpa only [hm,table44,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  change Accept closing44 (Q s) (Q ((76*k.val+197)%228))
  rw [hr]
  exact he

#print axioms phases44_45_no_prefix17718_fifth
#print axioms phases44_45_no_prefix81618_fifth
#print axioms phases44_45_prefix8790_source

/-- The same original-Q c14 route has actual phase46 source8,7,9,0,e
with e8 or17 and its correlated reverse carry. Its actual phase45 source
is8,4,3,9,10 with reverse exit0 on the retained arbitrary suffix.
Every earlier fifth-chain conclusion is retained, including all later
whole words, five preceding edges, residual windows and independent Fin3.
The accepted original-Q no17,16 theorem is used with this same Q and k. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_phase45_fifth_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d e E X Y Z W F,
      bounded E ∧
      bounded X ∧
      bounded Y ∧
      bounded Z ∧
      bounded W ∧
      a≤18 ∧
      b≤18 ∧
      c≤18 ∧
      d≤18 ∧
      e≤18 ∧
      Q ((76*k.val+198)%228)=a::b::c::d::e::E ∧
      Q ((76*k.val+199)%228)=15::15::16::9::8::X ∧
      Q ((76*k.val+200)%228)=12::12::13::9::18::Y ∧
      Q ((76*k.val+201)%228)=5::6::7::4::9::Z ∧
      Q ((76*k.val+202)%228)=11::12::14::9::9::W ∧
      S=9::18::Y ∧
      R=9::9::W ∧
      exitCarry E.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧
      (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1)))) ∧
      ((d=0 ∧ e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (d=0 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1) ∨
       (d=9 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      exitCarry (8::X).reverse 0=0 ∧
      exitCarry (18::Y).reverse 1=1 ∧
      exitCarry (9::Z).reverse 0=1 ∧
      Accept closing46 (a::b::c::d::e::E) (15::15::16::9::8::X) ∧
      Accept closing47 (15::15::16::9::8::X) (12::12::13::9::18::Y) ∧
      Accept closing48 (12::12::13::9::18::Y) (5::6::7::4::9::Z) ∧
      Accept closing49 (5::6::7::4::9::Z) (11::12::14::9::9::W) ∧
      exitCarry (8::X) 1=0 ∧
      18::Y=aligned (8::X) 1 0 ∧
      window (18::Y) 1 1 [exitCarry (18::Y) 1] [0] []=(9::Z)++[5] ∧
      exitCarry (9::Z) 0=0 ∧
      9::W=aligned (9::Z) 0 0 ∧
      exitCarry X 0=0 ∧
      exitCarry X.reverse 0=1 ∧
      exitCarry Z 0=0 ∧
      exitCarry Z.reverse 0=1 ∧
      Y=aligned X 0 0 ∧
      W=aligned Z 0 0 ∧
      window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] ∧
      E.length=X.length ∧
      X.length=Y.length ∧
      Y.length=Z.length ∧
      Z.length=W.length ∧
      Accept closing45 (Q ((76*k.val+197)%228)) (a::b::c::d::e::E) ∧
      ¬(a=8 ∧ b=7 ∧ c=18) ∧
      ¬(a=17 ∧ b=7 ∧ c=9 ∧ d=0) ∧
      a=8 ∧
      b=7 ∧
      c=9 ∧
      d=0 ∧
      ((e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      bounded F ∧
      Q ((76*k.val+197)%228)=8::4::3::9::10::F ∧
      Q ((76*k.val+198)%228)=8::7::9::0::e::E ∧
      exitCarry F.reverse 0=0 ∧
      Accept closing44 (Q ((76*k.val+196)%228)) (8::4::3::9::10::F) ∧
      Accept closing45 (8::4::3::9::10::F) (8::7::9::0::e::E) ∧
      F.length=E.length ∧
      E≠[] ∧
      F≠[] ∧
      X≠[] := by
  obtain ⟨a,b,c,d,e,E,X,Y,Z,W,
      bE,bX,bY,bZ,bW,ha,hb,hc,hd,he,h46word,h47word,h48full,h49word,h50full,hS,hR,hEcarry,hac,hbc,hcases,hfifth,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,lX,hX,lZ,hZ,hYX,hWZ,hnewWindow,hnEX,hnXY,hnYZ,hnZW,e45,hnot8718,hnot17790⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_phase46_fifth_restrictions
      Q h k T R S h59 h50word h48word
  have e44 := last14_original_closing44 Q h k
  have hXne : X≠[] := by
    intro hx
    simp [hx,exitCarry] at hX
  have hEne : E≠[] := by
    intro he0
    have hxlen : X.length=0 := by simpa [he0] using hnEX.symm
    exact hXne (List.length_eq_zero.mp hxlen)
  obtain ⟨t,Et,hEt⟩ : ∃ t Et, E=t::Et := by
    cases E with
    | nil => exact False.elim (hEne rfl)
    | cons t Et => exact ⟨t,Et,rfl⟩
  have hdve : (d=0 ∧ (e=8 ∨ e=17)) ∨ (d=9 ∧ e=17) := by
    rcases hfifth with ⟨hd0,he8,hq0⟩|⟨hd0,he17,hq1⟩|⟨hd9,he17,hq1⟩
    · exact Or.inl ⟨hd0,Or.inl he8⟩
    · exact Or.inl ⟨hd0,Or.inr he17⟩
    · exact Or.inr ⟨hd9,he17⟩
  have ha8 : a=8 := by
    rcases hac with ha8|ha17
    · exact ha8
    · rcases hbc with hb7|hb16
      · rcases hcases with ⟨hb7',hc9,hd0⟩|⟨hc18,hds⟩
        · exact False.elim (hnot17790 ⟨ha17,hb7,hc9,hd0⟩)
        · have e45bad : Accept closing45 (Q ((76*k.val+197)%228))
              (17::7::18::d::e::t::Et) := by
            simpa only [ha17,hb7,hc18,hEt] using e45
          exact False.elim (phases44_45_no_prefix17718_fifth
            (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) Et
            d e t e44 e45bad hdve)
      · have hbadword : Q ((76*k.val+198)%228)=17::16::c::d::e::E := by
          simpa only [ha17,hb16] using h46word
        exact False.elim (first228_phase46_no_prefix17_twelve_or_sixteen
          Q h k (d::e::E) 16 c hbadword (Or.inr rfl))
  have hb7 : b=7 := by
    rcases hbc with hb7|hb16
    · exact hb7
    · rcases hcases with ⟨hb7,hc9,hd0⟩|⟨hc18,hds⟩
      · exact hb7
      · have e45bad : Accept closing45 (Q ((76*k.val+197)%228))
            (8::16::18::d::e::t::Et) := by
          simpa only [ha8,hb16,hc18,hEt] using e45
        exact False.elim (phases44_45_no_prefix81618_fifth
          (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) Et
          d e t e44 e45bad hdve)
  have hcd : c=9 ∧ d=0 := by
    rcases hcases with ⟨hb7',hc9,hd0⟩|⟨hc18,hds⟩
    · exact ⟨hc9,hd0⟩
    · exact False.elim (hnot8718 ⟨ha8,hb7,hc18⟩)
  obtain ⟨hc9,hd0⟩ := hcd
  have hecarry :
      (e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
      (e=17 ∧ (e+exitCarry E.reverse 0)/10=1) := by
    rcases hfifth with ⟨hd0',he8,hq0⟩|⟨hd0',he17,hq1⟩|⟨hd9,he17,hq1⟩
    · exact Or.inl ⟨he8,hq0⟩
    · exact Or.inr ⟨he17,hq1⟩
    · exact Or.inr ⟨he17,hq1⟩
  have e45fixed : Accept closing45 (Q ((76*k.val+197)%228))
      (8::7::9::0::e::E) := by
    simpa only [ha8,hb7,hc9,hd0] using e45
  obtain ⟨F,bF,h45word,hFcarry,e45full,hnFE⟩ :=
    phases44_45_prefix8790_source
      (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) E e e44 e45fixed
  have h46fixed : Q ((76*k.val+198)%228)=8::7::9::0::e::E := by
    simpa only [ha8,hb7,hc9,hd0] using h46word
  have e44full : Accept closing44
      (Q ((76*k.val+196)%228)) (8::4::3::9::10::F) := by
    simpa only [h45word] using e44
  have hFne : F≠[] := by
    intro hf0
    have helen : E.length=0 := by simpa [hf0] using hnFE.symm
    exact hEne (List.length_eq_zero.mp helen)
  exact ⟨a,b,c,d,e,E,X,Y,Z,W,F,
    bE,
    bX,
    bY,
    bZ,
    bW,
    ha,
    hb,
    hc,
    hd,
    he,
    h46word,
    h47word,
    h48full,
    h49word,
    h50full,
    hS,
    hR,
    hEcarry,
    hac,
    hbc,
    hcases,
    hfifth,
    hP,
    hA,
    hB,
    e46,
    e47,
    e48,
    e49,
    hPlo,
    hPA,
    hAB,
    hBlo,
    hBC,
    lX,
    hX,
    lZ,
    hZ,
    hYX,
    hWZ,
    hnewWindow,
    hnEX,
    hnXY,
    hnYZ,
    hnZW,
    e45,
    hnot8718,
    hnot17790,
    ha8,
    hb7,
    hc9,
    hd0,
    hecarry,
    bF,
    h45word,
    h46fixed,
    hFcarry,
    e44full,
    e45full,
    hnFE,
    hEne,
    hFne,
    hXne⟩

#print axioms first228_phase59_prefix911_prefix111214_prefix121213_phase45_fifth_source
end N228ClosingPrefix85
```
