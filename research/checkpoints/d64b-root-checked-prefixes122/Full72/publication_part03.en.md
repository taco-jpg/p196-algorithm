> **English reading copy.** The exact frozen original remains at [publication_part03.md](publication_part03.md) (SHA-256 a642ee07e594e353dcdf61bf7d8d33ed78d32e44994ba1092c12049e3e34eb2d). This line-preserving copy translates only conversational substitutions; all proof code, logs, mathematical scope, and recorded outcomes remain unchanged.

# Full72 repair01 — exact checked source 2/3

Concatenate only the Lean blocks from parts 1–3, in order, with no added separator. Full source: `f9748c2d7fe8f5a6c0dd7a7743ba0b228bc64e0f`, SHA256 `ff59e5ee05bf76da74735cc3d8770fedd0619274d30b1a08be32d2da12c0ece9`, `110315` UTF-8 bytes. This part: SHA256 `b0ab5e56aafc90bf27fddc2b1f97ae58be781983b7505b1f6a023464f5b54a89`, `39988` bytes.

The local full72 check completed with exit `0`, `34` clean audits, and `5` original-Q finals. The separate direct consumer remains pending.

```lean
    2*x+k=t ∧ x<10 := by
  have hs : x+k<10 := Nat.lt_of_div_eq_zero (by decide) hq
  have hx : x<10 := by omega
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hs] at he
  omega

private theorem high_one_seven (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1)
    (he : x%10+(x+k)%10=7) : x=13 ∧ k=1 := by
  have d := Nat.mod_add_div x 10
  have e := Nat.mod_add_div (x+k) 10
  have q : x/10=0 ∨ x/10=1 := by omega
  rw [hq] at e
  rcases q with q|q
  all_goals rw [q] at d
  all_goals omega

private theorem high_one_nine (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1)
    (he : (x+1)%10+(x+k)%10=9) : x=14 ∧ k=0 := by
  have d := Nat.mod_add_div (x+1) 10
  have e := Nat.mod_add_div (x+k) 10
  have q : (x+1)/10=0 ∨ (x+1)/10=1 := by omega
  rw [hq] at e
  rcases q with q|q
  all_goals rw [q] at d
  all_goals omega

private theorem high_one_not_eighteen (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1)
    (he : x%10+(x+k)%10=18) : False := by
  have d := Nat.mod_add_div x 10
  have e := Nat.mod_add_div (x+k) 10
  have q : x/10=0 ∨ x/10=1 := by omega
  rw [hq] at e
  rcases q with q|q
  all_goals rw [q] at d
  all_goals omega

private theorem high_zero_not_zero (x k : Nat)
    (hq : (x+k)/10=0)
    (he : (x+1)%10+(x+k)%10=0) : False := by
  have hs : x+k<10 := Nat.lt_of_div_eq_zero (by decide) hq
  rw [Nat.mod_eq_of_lt hs] at he
  have hx : x=0 := by omega
  have hk : k=0 := by omega
  subst x
  subst k
  simp at he

/-- Four exact aligned outputs16,8,7,18 cannot occur with initial
low carry0 and final reverse carry0. The suffix carry k remains
independent but bounded; no full-word width bound is assumed. -/
theorem aligned_no_16_8_7_18_scalar
    (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+k)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+k)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+k)/10)/10)%10=8)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+k)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+k)%10=18) : False := by
  have kd : (d+k)/10≤1 := by omega
  have kc : (c+(d+k)/10)/10≤1 := by omega
  have kb : (b+(c+(d+k)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+k)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+k)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+k)/10)/10)%10=8 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+k)/10)/10) 8 kc qb0 h1'
  have hb4 : b=4 := by omega
  have qc0 : (c+(d+k)/10)/10=0 := by omega
  subst b
  have h2' : c%10+(c+(d+k)/10)%10=7 := by simpa using h2
  have r2 := low_zero_cell c ((d+k)/10) 7 kd qc0 h2'
  have hc3 : c=3 := by omega
  have qd1 : (d+k)/10=1 := by omega
  subst c
  have h3' : d%10+(d+k)%10=18 := by simpa using h3
  exact high_one_not_eighteen d k hd hk qd1 h3'

/-- Five exact aligned outputs16,17,7,9,0 are likewise impossible.
The proof propagates the same four carries through all five cells. -/
theorem aligned_no_16_17_7_9_0_scalar
    (a b c d e k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=17)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=9)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=0) : False := by
  have ke : (e+k)/10≤1 := by omega
  have kd : (d+(e+k)/10)/10≤1 := by omega
  have kc : (c+(d+(e+k)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+k)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+k)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+k)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+k)/10)/10)/10)%10=17 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+k)/10)/10)/10) 17 kc qb0 h1'
  have hb8 : b=8 := by omega
  have qc1 : (c+(d+(e+k)/10)/10)/10=1 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+k)/10)/10)%10=7 := by simpa using h2
  obtain ⟨rfl,qd1⟩ := high_one_seven c ((d+(e+k)/10)/10) hc kd qc1 h2'
  have h3' : (d+1)%10+(d+(e+k)/10)%10=9 := by simpa using h3
  obtain ⟨rfl,qe0⟩ := high_one_nine d ((e+k)/10) hd ke qd1 h3'
  have h4' : (e+1)%10+(e+k)%10=0 := by simpa using h4
  exact high_zero_not_zero e k qe0 h4'

#print axioms aligned_no_16_8_7_18_scalar
#print axioms aligned_no_16_17_7_9_0_scalar
#check "D64B_C14_PREVIOUS_ALIGNED01_COMPLETE"
end N228ClosingPrefix85.C14PreviousAligned

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem last14_prefix_five
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d e x y z w v : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::e::A) (x::y::z::w::v::B)) :
    prefixFrame f [a,b,c,d,e] (exitCarry A.reverse f.highIn)=[x,y,z,w,v] := by
  have hp := take_window_prefix f [a,b,c,d,e] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d,e]++A)=f.targetLeft++(x::y::z::w::v::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

/-- The actual fifth target coefficient8 refines the same closing46
source. The two carry expressions refer to the same remaining tail E:
its reverse exit and the reverse exit after its actual first cell e. -/
theorem phase46_prefix15151698_sources
    (U X : List Nat)
    (h46 : Accept closing46 U (15::15::16::9::8::X)) :
    ∃ a b c d e E, bounded E ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧
      U=a::b::c::d::e::E ∧ exitCarry E.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1)))) ∧
      ((d=0 ∧ e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (d=0 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1) ∨
       (d=9 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      Accept closing46 (a::b::c::d::e::E) (15::15::16::9::8::X) ∧
      E.length=X.length := by
  obtain ⟨a,b,c,d,D,bD,ha,hb,hc,hd,hU,hDcarry,hac,hbc,hcases,
      e46,hnDX⟩ := phase46_prefix1515169_sources U (8::X) h46
  obtain ⟨e,E,rfl⟩ : ∃ e E, D=e::E := by
    cases D with
    | nil => simp at hnDX
    | cons e E => exact ⟨e,E,rfl⟩
  have he : e≤18 := bD e (by simp)
  have bE : bounded E := fun x hx => bD x (by simp [hx])
  have hk : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have hcases' :
      (b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1))) := by
    simpa only [high_cons] using hcases
  have hp := last14_prefix_five closing46
    a b c d e 15 15 16 9 8 E X rfl e46
  have hp5 := congrArg (List.drop 4) hp
  have he5 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+exitCarry E.reverse 0)/10)%10=8 := by
    by_cases hq : (a+(b+(c+(d+(e+exitCarry E.reverse 0)/10)/10)/10)/10)/10=0
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,hq] using hp5
  have hfifth := C14PreviousFifth.phase46_prefix15151698_fifth_sources
    a b c d e (exitCarry E.reverse 0) he hk hac hbc hcases' he5
  have hn : E.length=X.length := by
    simpa using hnDX
  exact ⟨a,b,c,d,e,E,bE,ha,hb,hc,hd,he,hU,hk,hac,hbc,hcases',hfifth,e46,hn⟩

#print axioms phase46_prefix15151698_sources

/-- The same original-Q route fixes five complete cells in phases47--50.
The actual phase46 fifth source and both of its nested carry expressions
are retained. All four full edges, terminal-tail equations, mixed residual
ports and bounded arbitrary finite tails remain in the conclusion. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_fifth_chain
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d e E X Y Z W,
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
      Z.length=W.length := by
  obtain ⟨P,A,B,C,bP,bA,bB,bC,h47word,h48full,h49word,h50full,
      hS,hR,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,
      hnPA,hnAB,hnBC⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
      Q h k T R S h59 h50word h48word
  obtain ⟨X,Y,Z,W,hPX,hAY,hBZ,hCW,bX,bY,bZ,lX,hX,lZ,hZ,
      hYX,hWZ,hnewWindow,hnXY,hnYZ,hnZW⟩ :=
    C14FifthTail.full_tail_heads P A B C bP bA bB hP hA hB
      hPlo hBlo hPA hAB hBC hnPA hnAB
  have bW : bounded W := fun x hx => bC x (by simp [hCW,hx])
  have e46five : Accept closing46
      (Q ((76*k.val+198)%228)) (15::15::16::9::8::X) := by
    simpa only [hPX] using e46
  obtain ⟨a,b,c,d,e,E,bE,ha,hb,hc,hd,he,h46word,hEcarry,
      hac,hbc,hcases,hfifth,e46full,hnEX⟩ :=
    phase46_prefix15151698_sources (Q ((76*k.val+198)%228)) X e46five
  exact ⟨a,b,c,d,e,E,X,Y,Z,W,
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
    (by simpa only [hPX] using h47word),
    (by simpa only [hAY] using h48full),
    (by simpa only [hBZ] using h49word),
    (by simpa only [hCW] using h50full),
    (by simpa only [hAY] using hS),
    (by simpa only [hCW] using hR),
    hEcarry,
    hac,
    hbc,
    hcases,
    hfifth,
    (by simpa only [hPX] using hP),
    (by simpa only [hAY] using hA),
    (by simpa only [hBZ] using hB),
    e46full,
    (by simpa only [hPX,hAY] using e47),
    (by simpa only [hAY,hBZ] using e48),
    (by simpa only [hBZ,hCW] using e49),
    (by simpa only [hPX] using hPlo),
    (by simpa only [hPX,hAY] using hPA),
    (by simpa only [hAY,hBZ] using hAB),
    (by simpa only [hBZ] using hBlo),
    (by simpa only [hBZ,hCW] using hBC),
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
    hnZW⟩

#print axioms first228_phase59_prefix911_prefix111214_prefix121213_fifth_chain

/-- Four target cells supply the source width needed to retain the
closing45 left border16 and the following three target cells. -/
theorem phase45_no_prefix8718_with_fourth
    (U T : List Nat) (t : Nat)
    (h45 : Accept closing45 U (8::7::18::t::T)) : False := by
  obtain ⟨a,b,c,d,F,rfl⟩ :=
    last14_four_source closing45 U T 8 7 18 t (by decide) h45
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have hd : d≤18 := h45.1 d (by simp)
  have bF : bounded F := fun x hx => h45.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::F).reverse 0=0
    · exact hz
    · have hg := h45.2.1
      change (if exitCarry (a::b::c::d::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+(d+exitCarry F.reverse 0)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d] F
  have hw := h45.2.2.1
  change frameWindow closing45 ([a,b,c,d]++F)=[16]++(8::7::18::t::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c,d] (exitCarry F.reverse 0)=[16,8,7,18] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+exitCarry F.reverse 0)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+exitCarry F.reverse 0)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+exitCarry F.reverse 0)%10]
        =[16,8,7,18] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact C14PreviousAligned.aligned_no_16_8_7_18_scalar
    a b c d (exitCarry F.reverse 0) ha hb hc hd hk hq
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1

private theorem last14_five_source
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (U T : List Nat) (x y z w v : Nat) (hg : Geometry f)
    (h : Accept f U (x::y::z::w::v::T)) :
    ∃ a b c d e A, U=a::b::c::d::e::A := by
  have hn := accepted_length f U (x::y::z::w::v::T) hg h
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
          | cons e A => exact ⟨a,b,c,d,e,A,rfl⟩

/-- Five target cells supply the source width for the exact left border
16 and the forbidden following four cells17,7,9,0. -/
theorem phase45_no_prefix17790_with_fifth
    (U T : List Nat) (t : Nat)
    (h45 : Accept closing45 U (17::7::9::0::t::T)) : False := by
  obtain ⟨a,b,c,d,e,F,rfl⟩ :=
    last14_five_source closing45 U T 17 7 9 0 t (by decide) h45
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have hd : d≤18 := h45.1 d (by simp)
  have he : e≤18 := h45.1 e (by simp)
  have bF : bounded F := fun x hx => h45.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::e::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::e::F).reverse 0=0
    · exact hz
    · have hg := h45.2.1
      change (if exitCarry (a::b::c::d::e::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq :
      (a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d,e] F
  have hw := h45.2.2.1
  change frameWindow closing45 ([a,b,c,d,e]++F)=[16]++(17::7::9::0::t::T)++[] at hw
  rw [hw] at hp
  have hp0 :
      prefixFrame closing45 [a,b,c,d,e] (exitCarry F.reverse 0)=[16,17,7,9,0] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+(e+exitCarry F.reverse 0)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+(e+exitCarry F.reverse 0)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+exitCarry F.reverse 0)%10]
        =[16,17,7,9,0] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact C14PreviousAligned.aligned_no_16_17_7_9_0_scalar
    a b c d e (exitCarry F.reverse 0) ha hb hc hd he hk hq
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1

private theorem last14_original_closing45
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3) :
    Accept closing45 (Q ((76*k.val+197)%228)) (Q ((76*k.val+198)%228)) := by
  let s : Nat := (76*k.val+197)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=45 := by dsimp [s]; omega
  have hr : (76*k.val+198)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing45 (Q s) (Q (s+1)) := by
    simpa only [hm,table45,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  change Accept closing45 (Q s) (Q ((76*k.val+198)%228))
  rw [hr]
  exact he

#print axioms phase45_no_prefix8718_with_fourth
#print axioms phase45_no_prefix17790_with_fifth

/-- The same original-Q fifth-cell chain excludes two actual phase46
source prefixes through its complete preceding closing45 edge. No new
width premise is imposed: the already retained five cells provide it.
All original edges, arbitrary tails and mixed carry equations remain. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_phase46_fifth_restrictions
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d e E X Y Z W,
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
      ¬(a=17 ∧ b=7 ∧ c=9 ∧ d=0) := by
  obtain ⟨a,b,c,d,e,E,X,Y,Z,W,
      bE,bX,bY,bZ,bW,ha,hb,hc,hd,he,h46word,h47word,h48full,h49word,h50full,hS,hR,hEcarry,hac,hbc,hcases,hfifth,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,lX,hX,lZ,hZ,hYX,hWZ,hnewWindow,hnEX,hnXY,hnYZ,hnZW⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_fifth_chain
      Q h k T R S h59 h50word h48word
  have e45 : Accept closing45 (Q ((76*k.val+197)%228))
      (a::b::c::d::e::E) := by
    simpa only [h46word] using last14_original_closing45 Q h k
  have hnot8718 : ¬(a=8 ∧ b=7 ∧ c=18) := by
    rintro ⟨ha8,hb7,hc18⟩
    have hb45 : Accept closing45 (Q ((76*k.val+197)%228))
        (8::7::18::d::e::E) := by
      simpa only [ha8,hb7,hc18] using e45
    exact phase45_no_prefix8718_with_fourth
      (Q ((76*k.val+197)%228)) (e::E) d hb45
  have hnot17790 : ¬(a=17 ∧ b=7 ∧ c=9 ∧ d=0) := by
    rintro ⟨ha17,hb7,hc9,hd0⟩
    have hb45 : Accept closing45 (Q ((76*k.val+197)%228))
        (17::7::9::0::e::E) := by
      simpa only [ha17,hb7,hc9,hd0] using e45
    exact phase45_no_prefix17790_with_fifth
      (Q ((76*k.val+197)%228)) E e hb45
  exact ⟨a,b,c,d,e,E,X,Y,Z,W,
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
    hnot17790⟩

#print axioms first228_phase59_prefix911_prefix111214_prefix121213_phase46_fifth_restrictions
end N228ClosingPrefix85

/-! Additive preceding44/45 restrictions. All preceding40 declarations
remain exact. The added accepted no17-pairs import supplies the same-Q
17,16 exclusion; the checked scalar additions are copied without changing
their statements or proofs. The original-Q linkage below is uncompiled. -/

namespace N228ClosingPrefix85.C14PreviousAligned
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem input_one_cases (x k : Nat) (hx : x≤18) (hk : k≤1) :
    let q := (x+k)/10
    let y := (x+1)%10+(x+k)%10
    (q=1 →
      (y=0 → x=9 ∧ k=1) ∧
      (y=8 → x=13 ∧ k=1) ∧
      (y=17 → x=18 ∧ k=0) ∧
      (y=18 → x=18 ∧ k=1)) ∧
    (q=0 → y=17 → x=8 ∧ k=0) := by
  have hf : ∀ x : Fin 19, ∀ k : Fin 2,
      let q := (x.val+k.val)/10
      let y := (x.val+1)%10+(x.val+k.val)%10
      (q=1 →
        (y=0 → x.val=9 ∧ k.val=1) ∧
        (y=8 → x.val=13 ∧ k.val=1) ∧
        (y=17 → x.val=18 ∧ k.val=0) ∧
        (y=18 → x.val=18 ∧ k.val=1)) ∧
      (q=0 → y=17 → x.val=8 ∧ k.val=0) := by
    decide +kernel
  exact hf ⟨x,by omega⟩ ⟨k,by omega⟩

/-- The full six-cell inverse in the remaining target-head17 route.
Its source begins8,8,13,18. The last two source cells are either
9 followed by13/18, or14 followed by8, with all target correlations
and the actual remaining suffix carry retained. -/
theorem aligned_prefix1617718_six_source_cases
    (a b c d e f k u v : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=17)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f+k)/10)/10)%10=18)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f+k)/10)%10=u)
    (h5 : (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f+k)%10=v)
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) :
    a=8 ∧ b=8 ∧ c=13 ∧ d=18 ∧
      ((u=0 ∧ e=9 ∧
          ((v=8 ∧ f=13 ∧ k=1) ∨ (v=17 ∧ f=18 ∧ k=0))) ∨
       (u=9 ∧ v=17 ∧ e=14 ∧ f=8 ∧ k=0)) := by
  have kf : (f+k)/10≤1 := by omega
  have ke : (e+(f+k)/10)/10≤1 := by omega
  have kd : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have kc : (c+(d+(e+(f+k)/10)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=17 := by
    simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+(f+k)/10)/10)/10)/10) 17 kc qb0 h1'
  have hb8 : b=8 := by omega
  have qc1 : (c+(d+(e+(f+k)/10)/10)/10)/10=1 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7 := by simpa using h2
  obtain ⟨rfl,qd1⟩ :=
    high_one_seven c ((d+(e+(f+k)/10)/10)/10) hc kd qc1 h2'
  have h3' : (d+1)%10+(d+(e+(f+k)/10)/10)%10=18 := by simpa using h3
  obtain ⟨rfl,qe1⟩ :=
    ((input_one_cases d ((e+(f+k)/10)/10) hd ke).1 qd1).2.2.2 h3'
  have h4' : (e+1)%10+(e+(f+k)/10)%10=u := by simpa using h4
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rcases huv with ⟨rfl,hv⟩|⟨rfl,rfl⟩
  · obtain ⟨rfl,qf1⟩ := ((input_one_cases e ((f+k)/10) he kf).1 qe1).1 h4'
    have h5' : (f+1)%10+(f+k)%10=v := by simpa using h5
    rcases hv with rfl|rfl
    · obtain ⟨rfl,rfl⟩ := ((input_one_cases f k hf hk).1 qf1).2.1 h5'
      exact Or.inl ⟨rfl,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · obtain ⟨rfl,rfl⟩ := ((input_one_cases f k hf hk).1 qf1).2.2.1 h5'
      exact Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩
  · obtain ⟨rfl,qf0⟩ := high_one_nine e ((f+k)/10) he kf qe1 h4'
    have h5' : (f+1)%10+(f+k)%10=17 := by simpa using h5
    obtain ⟨rfl,rfl⟩ := (input_one_cases f k hf hk).2 qf0 h5'
    exact Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms aligned_prefix1617718_six_source_cases
#check "D64B_C14_PREVIOUS_ALIGNED02_COMPLETE"


private theorem input_zero_high_cases (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1) :
    (x%10+(x+k)%10=0 → x=10 ∧ k=0) ∧
    (x%10+(x+k)%10=9 → (x=9 ∨ x=14) ∧ k=1) ∧
    (x%10+(x+k)%10=17 → x=18 ∧ k=1) := by
  have hf : ∀ x : Fin 19, ∀ k : Fin 2,
      (x.val+k.val)/10=1 →
      (x.val%10+(x.val+k.val)%10=0 → x.val=10 ∧ k.val=0) ∧
      (x.val%10+(x.val+k.val)%10=9 → (x.val=9 ∨ x.val=14) ∧ k.val=1) ∧
      (x.val%10+(x.val+k.val)%10=17 → x.val=18 ∧ k.val=1) := by decide +kernel
  exact hf ⟨x,by omega⟩ ⟨k,by omega⟩ hq

/-- The exact five-cell inverse of16,8,7,9,0 has only two
source forms. The source with fourth cell14 can be compared to
the preceding shifted bound, retaining the same suffix carry. -/
theorem aligned_prefix168790_five_source_cases
    (a b c d e k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=8)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=9)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=0) :
    a=8 ∧ b=4 ∧ c=3 ∧
      ((d=9 ∧ e=10 ∧ k=0) ∨ (d=14 ∧ e=9 ∧ k=1)) := by
  have ke : (e+k)/10≤1 := by omega
  have kd : (d+(e+k)/10)/10≤1 := by omega
  have kc : (c+(d+(e+k)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+k)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+k)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+k)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+k)/10)/10)/10)%10=8 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+k)/10)/10)/10) 8 kc qb0 h1'
  have hb4 : b=4 := by omega
  have qc0 : (c+(d+(e+k)/10)/10)/10=0 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+k)/10)/10)%10=7 := by simpa using h2
  have r2 := low_zero_cell c ((d+(e+k)/10)/10) 7 kd qc0 h2'
  have hc3 : c=3 := by omega
  have qd1 : (d+(e+k)/10)/10=1 := by omega
  subst c
  have h3' : d%10+(d+(e+k)/10)%10=9 := by simpa using h3
  obtain ⟨dd,qe1⟩ := (input_zero_high_cases d ((e+k)/10) hd ke qd1).2.1 h3'
  refine ⟨rfl,rfl,rfl,?_⟩
  rcases dd with rfl|rfl
  · have h4' : e%10+(e+k)%10=0 := by simpa using h4
    obtain ⟨rfl,rfl⟩ := (input_zero_high_cases e k he hk qe1).1 h4'
    exact Or.inl ⟨rfl,rfl,rfl⟩
  · have h4' : (e+1)%10+(e+k)%10=0 := by simpa using h4
    obtain ⟨rfl,rfl⟩ := ((input_one_cases e k he hk).1 qe1).1 h4'
    exact Or.inr ⟨rfl,rfl,rfl⟩

#print axioms aligned_prefix168790_five_source_cases
#check "D64B_C14_PREVIOUS_ALIGNED03_COMPLETE"


/-- Exact six-cell source alternatives for aligned16,8,16,18,u,v.
The fifth source is0, or is4 followed by18, so the complete
preceding shifted edge can rule out both alternatives. -/
theorem aligned_prefix1681618_six_source_cases
    (a b c d e f k u v : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=8)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=16)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f+k)/10)/10)%10=18)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f+k)/10)%10=u)
    (h5 : (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f+k)%10=v)
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) :
    a=8 ∧ b=4 ∧ c=8 ∧ d=9 ∧
      ((u=0 ∧ e=0 ∧
         ((v=8 ∧ f=4 ∧ k=0) ∨ (v=17 ∧ f=8 ∧ k=1))) ∨
       (u=9 ∧ v=17 ∧ e=4 ∧ f=18 ∧ k=1)) := by
  have kf : (f+k)/10≤1 := by omega
  have ke : (e+(f+k)/10)/10≤1 := by omega
  have kd : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have kc : (c+(d+(e+(f+k)/10)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=8 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+(f+k)/10)/10)/10)/10) 8 kc qb0 h1'
  have hb4 : b=4 := by omega
  have qc0 : (c+(d+(e+(f+k)/10)/10)/10)/10=0 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+(f+k)/10)/10)/10)%10=16 := by simpa using h2
  have r2 := low_zero_cell c ((d+(e+(f+k)/10)/10)/10) 16 kd qc0 h2'
  have hc8 : c=8 := by omega
  have qd0 : (d+(e+(f+k)/10)/10)/10=0 := by omega
  subst c
  have h3' : d%10+(d+(e+(f+k)/10)/10)%10=18 := by simpa using h3
  have r3 := low_zero_cell d ((e+(f+k)/10)/10) 18 ke qd0 h3'
  have hd9 : d=9 := by omega
  have qe0 : (e+(f+k)/10)/10=0 := by omega
  subst d
  have h4' : e%10+(e+(f+k)/10)%10=u := by simpa using h4
  have r4 := low_zero_cell e ((f+k)/10) u kf qe0 h4'
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rcases huv with ⟨rfl,hv⟩|⟨rfl,rfl⟩
  · have he0 : e=0 := by omega
    have qf0 : (f+k)/10=0 := by omega
    subst e
    have h5' : f%10+(f+k)%10=v := by simpa using h5
    have r5 := low_zero_cell f k v hk qf0 h5'
    rcases hv with rfl|rfl
    · have ff : f=4 ∧ k=0 := by omega
      exact Or.inl ⟨rfl,rfl,Or.inl ⟨rfl,ff.1,ff.2⟩⟩
    · have ff : f=8 ∧ k=1 := by omega
      exact Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,ff.1,ff.2⟩⟩
  · have he4 : e=4 := by omega
    have qf1 : (f+k)/10=1 := by omega
    subst e
    have h5' : f%10+(f+k)%10=17 := by simpa using h5
    obtain ⟨rfl,rfl⟩ := (input_zero_high_cases f k hf hk qf1).2.2 h5'
    exact Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms aligned_prefix1681618_six_source_cases
#check "D64B_C14_PREVIOUS_ALIGNED04_COMPLETE"

end N228ClosingPrefix85.C14PreviousAligned

namespace N228ClosingPrefix85.C14EarlierShifted
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem head88 (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+k)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=8) :
    (a=3 ∨ a=12) ∧ (b=5 ∨ b=14) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+4+(a.val+(b.val+k.val)/10)/10=8 →
      (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=8 →
      (a.val=3 ∨ a.val=12) ∧ (b.val=5 ∨ b.val=14) := by
    decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem third_small (c k : Nat) (hc : c≤18) (hk : k≤1)
    (h : c%10+(5+(c+k)/10)%10=13) : c=8 ∨ c=17 := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      c.val%10+(5+(c.val+k.val)/10)%10=13 →
      c.val=8 ∨ c.val=17 := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩ h

private theorem third_large (c k : Nat) (hc : c≤18) (hk : k≤1)
    (h : (c+1)%10+(14+(c+k)/10)%10=13) : c=8 ∨ c=17 := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      (c.val+1)%10+(14+(c.val+k.val)/10)%10=13 →
      c.val=8 ∨ c.val=17 := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩ h

/-- The first three actual shifted outputs8,8,13 constrain
the same three source cells, leaving the actual suffix carry free. -/
theorem phase44_prefix8813_source_heads
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+k)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=8)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=13) :
    (a=3 ∨ a=12) ∧ (b=5 ∨ b=14) ∧ (c=8 ∨ c=17) := by
  have kk : (c+k)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head88 a b ((c+k)/10) ha hb kk h0 h1
  refine ⟨aa,bb,?_⟩
  rcases bb with rfl|rfl
  · apply third_small c k hc hk
    rcases aa with rfl|rfl
    all_goals simpa using h2
  · apply third_large c k hc hk
    rcases aa with rfl|rfl
    all_goals simpa using h2

/-- After shifted outputs8,8,13,18, the next output is at most9.
If that output is9, the following output is also at most9.
Both inequalities use the same intermediate carry exits. -/
theorem phase44_prefix881318_next_bounds
    (a b c d e f k j z : Nat)
    (ha : a=3 ∨ a=12) (hb : b=5 ∨ b=14) (hc : c=8 ∨ c=17)
    (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (h3 :
      (d+(c+(b+(a+1)/10)/10)/10)%10+
        (c+(d+(e+(f+k)/10)/10)/10)%10=18)
    (h4 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+(f+k)/10)/10)%10=j)
    (h5 :
      (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+
        (e+(f+k)/10)%10=z) :
    j≤9 ∧ (j=9 → z≤9) := by
  have rf : (f+k)/10≤1 := by omega
  have re : (e+(f+k)/10)/10≤1 := by omega
  have rd : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  rcases hc with rfl|rfl
  · have h3' : d%10+(8+(d+(e+(f+k)/10)/10)/10)%10=18 := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa using h3
    have rdCases : (d+(e+(f+k)/10)/10)/10=0 ∨
        (d+(e+(f+k)/10)/10)/10=1 := by omega
    have hsum : d%10+8+(d+(e+(f+k)/10)/10)/10=18 := by
      rcases rdCases with hh|hh
      all_goals simpa [hh,Nat.add_assoc] using h3'
    have dm : d%10<10 := Nat.mod_lt _ (by decide)
    have rd1 : (d+(e+(f+k)/10)/10)/10=1 := by omega
    have d9 : d=9 := by
      have dec := Nat.mod_add_div d 10
      have q : d/10=0 ∨ d/10=1 := by omega
      rcases q with q|q
      all_goals rw [q] at dec
      all_goals omega
    subst d
    have re1 : (e+(f+k)/10)/10=1 := by omega
    have h4' : e%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa [re1] using h4
    have em : e%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro hj9
    have e9 : e=9 := by
      have dec := Nat.mod_add_div e 10
      have q : e/10=0 ∨ e/10=1 := by omega
      rcases q with q|q
      all_goals rw [q] at dec
      all_goals omega
    subst e
    have rf1 : (f+k)/10=1 := by omega
    have h5' : f%10=z := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa [rf1] using h5
    have fm : f%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have h3' : (d+1)%10+(17+(d+(e+(f+k)/10)/10)/10)%10=18 := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa using h3
    have dm : (d+1)%10<10 := Nat.mod_lt _ (by decide)
    have rdCases : (d+(e+(f+k)/10)/10)/10=0 ∨
        (d+(e+(f+k)/10)/10)/10=1 := by omega
    rcases rdCases with hh|hh
    all_goals simp only [hh] at h3'
    all_goals omega

#print axioms phase44_prefix8813_source_heads
#print axioms phase44_prefix881318_next_bounds
#check "D64B_C14_EARLIER_SHIFTED01_COMPLETE"

private theorem head84 (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+k)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=4) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+4+(a.val+(b.val+k.val)/10)/10=8 →
      (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=4 →
      (a.val=3 ∨ a.val=12) ∧ (b.val=1 ∨ b.val=10) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem third84_cases (c k : Nat) (hc : c≤18) (hk : k≤1) :
    let q := (c+k)/10
    (c%10+(1+q)%10=8 → c=7 ∨ c=16) ∧
    ((c+1)%10+(10+q)%10=8 → c=7 ∨ c=16) ∧
    (c%10+(1+q)%10=3 → c=2 ∨ c=11) ∧
    ((c+1)%10+(10+q)%10=3 → c=2 ∨ c=11) := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      let q := (c.val+k.val)/10
      (c.val%10+(1+q)%10=8 → c.val=7 ∨ c.val=16) ∧
      ((c.val+1)%10+(10+q)%10=8 → c.val=7 ∨ c.val=16) ∧
      (c.val%10+(1+q)%10=3 → c.val=2 ∨ c.val=11) ∧
      ((c.val+1)%10+(10+q)%10=3 → c.val=2 ∨ c.val=11) := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩

private theorem follow9_cases (d k : Nat) (hd : d≤18) (hk : k≤1) :
    (d%10+(7+(d+k)/10)%10=9 → d=2 ∨ d=11) ∧
    ((d+1)%10+(16+(d+k)/10)%10=9 → d=2 ∨ d=11) := by
  have hf : ∀ d : Fin 19, ∀ k : Fin 2,
      (d.val%10+(7+(d.val+k.val)/10)%10=9 → d.val=2 ∨ d.val=11) ∧
      ((d.val+1)%10+(16+(d.val+k.val)/10)%10=9 → d.val=2 ∨ d.val=11) := by decide +kernel
  exact hf ⟨d,by omega⟩ ⟨k,by omega⟩

private theorem follow4_cases (e k : Nat) (he : e≤18) (hk : k≤1) :
    (e%10+(2+(e+k)/10)%10=4 → e=2 ∨ e=11) ∧
    ((e+1)%10+(11+(e+k)/10)%10=4 → e=2 ∨ e=11) := by
  have hf : ∀ e : Fin 19, ∀ k : Fin 2,
      (e.val%10+(2+(e.val+k.val)/10)%10=4 → e.val=2 ∨ e.val=11) ∧
      ((e.val+1)%10+(11+(e.val+k.val)/10)%10=4 → e.val=2 ∨ e.val=11) := by decide +kernel
  exact hf ⟨e,by omega⟩ ⟨k,by omega⟩

/-- Exact source heads for the competing shifted prefix8,4,8,9. -/
theorem phase44_prefix8489_source_heads
    (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+(d+k)/10)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=8)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=9) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧
      (c=7 ∨ c=16) ∧ (d=2 ∨ d=11) := by
  have kd : (d+k)/10≤1 := by omega
  have kc : (c+(d+k)/10)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head84 a b ((c+(d+k)/10)/10) ha hb kc h0 h1
  have cc : c=7 ∨ c=16 := by
    rcases bb with rfl|rfl
    · apply (third84_cases c ((d+k)/10) hc kd).1
      rcases aa with rfl|rfl
      all_goals simpa using h2
    · apply (third84_cases c ((d+k)/10) hc kd).2.1
      rcases aa with rfl|rfl
      all_goals simpa using h2
  refine ⟨aa,bb,cc,?_⟩
  rcases cc with rfl|rfl
  · apply (follow9_cases d k hd hk).1
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
```
