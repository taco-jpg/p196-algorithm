> **English reading copy.** The exact frozen original remains at [publication_part02.md](publication_part02.md) (SHA-256 c12bce7dea64c189fa4eb89dfd530eca00c770d314f57431002258df39ea55ca). This line-preserving copy translates only conversational substitutions; all proof code, logs, mathematical scope, and recorded outcomes remain unchanged.

# Full72 repair01 — exact checked source 1/3

Concatenate only the Lean blocks from parts 1–3, in order, with no added separator. Full source: `f9748c2d7fe8f5a6c0dd7a7743ba0b228bc64e0f`, SHA256 `ff59e5ee05bf76da74735cc3d8770fedd0619274d30b1a08be32d2da12c0ece9`, `110315` UTF-8 bytes. This part: SHA256 `35256f99c5eed5b13c90b986d44d0367f6f06b27b100c2e824d648bcb90b4233`, `39996` bytes.

The local full72 check completed with exit `0`, `34` clean audits, and `5` original-Q finals. The separate direct consumer remains pending.

```lean
import P196.N228ClosingPrefix85.Phase44NoSeventeenPairs
import P196.N228ClosingPrefix85.Phase50FourteenFourthSources

/-! The last c14 branch, with all four actual edges and complete tails.

The first namespace is the exact body of the previously checked
C14LastFourthScalarDiagnostic01.lean, with only its import moved to the
single dependency above. Its scalar checks are not rerun here.

The original-Q theorem below additionally uses the pending
Phase50FourteenFourthSources module. This source is a prospective
necessary-condition theorem, not a compiled acceptance or an existence
claim. Every frame uses the same Q and the same independent Fin3 lap. -/

namespace N228ClosingPrefix85.C14LastFourthDiagnostic
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

#check "D64B_C14_LAST_FOURTH_SCALAR01_BEGIN"

private theorem prefix1515_sources
    (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+k)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=15) :
    (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) := by
  have hq : (b+k)/10≤1 := by omega
  have hqc : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hac : a=8 ∨ a=17 := by
    clear h1
    have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    have hr : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
    have da := Nat.mod_add_div (a+1) 10
    have ea := Nat.mod_add_div (a+(b+k)/10) 10
    rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at da
    all_goals rw [hr] at h0 ea
    all_goals omega
  refine ⟨hac,?_⟩
  rcases hac with rfl|rfl
  · have he : b%10+8+(b+k)/10=15 := by
      rcases hqc with hqc|hqc
      all_goals simpa [hqc,Nat.add_assoc] using h1
    have db := Nat.mod_add_div b 10
    have eb := Nat.mod_add_div (b+k) 10
    have hbl : b/10=0 ∨ b/10=1 := by omega
    rcases hbl with hbl|hbl
    all_goals rw [hbl] at db
    all_goals omega
  · have he : (b+1)%10+7+(b+k)/10=15 := by
      rcases hqc with hqc|hqc
      all_goals simpa [hqc,Nat.add_assoc] using h1
    have db := Nat.mod_add_div (b+1) 10
    have eb := Nat.mod_add_div (b+k) 10
    have hbl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
    rcases hbl with hbl|hbl
    all_goals rw [hbl] at db
    all_goals omega

#check "D64B_C14_LAST_FOURTH_SCALAR01_PAIR_COMPLETE"

private theorem third_sixteen_sources
    (b l c q : Nat) (hc : c≤18) (hq : q≤1)
    (hbl : (b=7 ∧ l=0) ∨ (b=16 ∧ l=1))
    (he : (c+l)%10+(b+(c+q)/10)%10=16) :
    (c=9 ∧ q=0) ∨ c=18 := by
  have hr : (c+q)/10≤1 := by omega
  have hrc : (c+q)/10=0 ∨ (c+q)/10=1 := by omega
  rcases hbl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ht : c%10+7+(c+q)/10=16 := by
      rcases hrc with hrc|hrc
      all_goals simpa [hrc,Nat.add_assoc] using he
    have dc := Nat.mod_add_div c 10
    have ec := Nat.mod_add_div (c+q) 10
    have hcl : c/10=0 ∨ c/10=1 := by omega
    rcases hcl with hcl|hcl
    all_goals rw [hcl] at dc
    all_goals omega
  · have ht : (c+1)%10+6+(c+q)/10=16 := by
      rcases hrc with hrc|hrc
      all_goals simpa [hrc,Nat.add_assoc] using he
    have dc := Nat.mod_add_div (c+1) 10
    have ec := Nat.mod_add_div (c+q) 10
    have hcl : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
    rcases hcl with hcl|hcl
    all_goals rw [hcl] at dc
    all_goals omega

#check "D64B_C14_LAST_FOURTH_SCALAR01_THIRD_COMPLETE"

/-- The four actual scalar equations of closing46 with target prefix
15,15,16 force the next target coefficient to be at least8. -/
theorem phase46_prefix151516_fourth_lower_scalar
    (a b c d k z : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+(d+k)/10)/10)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=15)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=16)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=z) :
    8≤z := by
  have hqd : (d+k)/10≤1 := by omega
  have hqc : (c+(d+k)/10)/10≤1 := by omega
  obtain ⟨hac,hbc⟩ := prefix1515_sources a b ((c+(d+k)/10)/10)
    ha hb hqc h0 h1
  have hbl : (b=7 ∧ (b+(a+1)/10)/10=0) ∨
      (b=16 ∧ (b+(a+1)/10)/10=1) := by
    rcases hac with rfl|rfl <;> rcases hbc with rfl|rfl
    all_goals simp
  have hs := third_sixteen_sources b ((b+(a+1)/10)/10)
    c ((d+k)/10) hc hqd hbl h2
  rcases hs with ⟨rfl,hq0⟩|rfl
  · simp [hq0] at h3
    omega
  · have hqd_cases : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
    rcases hqd_cases with hqd_cases|hqd_cases
    all_goals simp [hqd_cases] at h3
    all_goals omega

#print axioms phase46_prefix151516_fourth_lower_scalar
#check "D64B_C14_LAST_FOURTH_SCALAR01_LOWER_COMPLETE"

/-- Combine the last c14 predecessor's aligned fourth cell with the
following shifted edge and the already identified future fourth cases.
This is a scalar implication; full original-Q lifting is separate. -/
theorem last_c14_fourth_chain_scalar
    (p a b kP kA : Nat)
    (hp : 8≤p) (hsmall : p+kP<10) (hkP : kP≤1) (hkA : kA≤1)
    (h47 : a=(p+1)%10+p+kP)
    (h48 : b=(a+1)%10+3+(a+kA)/10)
    (hb : b=4 ∨ b=5 ∨ b=6) :
    p=9 ∧ kP=0 ∧ a=9 ∧ b=4 ∧ kA=1 := by
  have hp_cases : p=8 ∨ p=9 := by omega
  rcases hp_cases with rfl|rfl
  · have hkP_cases : kP=0 ∨ kP=1 := by omega
    rcases hkP_cases with rfl|rfl
    all_goals simp at h47
    all_goals subst a
    all_goals simp at h48
    all_goals omega
  · have hkP0 : kP=0 := by omega
    subst kP
    have ha9 : a=9 := by simpa using h47
    subst a
    have hbform : b=3+(9+kA)/10 := by simpa using h48
    omega

#print axioms last_c14_fourth_chain_scalar
#check "D64B_C14_LAST_FOURTH_SCALAR01_COMPLETE"

/-- The target fourth coefficient9 also restricts the source cells. -/
theorem phase46_prefix1515169_source_cases_scalar
    (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+(d+k)/10)/10)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=15)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=16)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=9) :
    (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
    ((b=7 ∧ c=9 ∧ d=0) ∨
      (c=18 ∧ (d=0 ∨ (d=9 ∧ k=1)))) := by
  have hqd : (d+k)/10≤1 := by omega
  have hqc : (c+(d+k)/10)/10≤1 := by omega
  obtain ⟨hac,hbc⟩ := prefix1515_sources a b ((c+(d+k)/10)/10)
    ha hb hqc h0 h1
  have hbl : (b=7 ∧ (b+(a+1)/10)/10=0) ∨
      (b=16 ∧ (b+(a+1)/10)/10=1) := by
    rcases hac with rfl|rfl <;> rcases hbc with rfl|rfl
    all_goals simp
  have hs := third_sixteen_sources b ((b+(a+1)/10)/10)
    c ((d+k)/10) hc hqd hbl h2
  refine ⟨hac,hbc,?_⟩
  rcases hs with ⟨rfl,hq0⟩|rfl
  · rcases hbl with ⟨hb7,hl0⟩|⟨hb16,hl1⟩
    · have hsmall : d+k<10 := Nat.lt_of_div_eq_zero (by decide) hq0
      have hdsmall : d<10 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right d k) hsmall
      have hz : d=0 := by
        simpa [hl0,hq0,Nat.mod_eq_of_lt hdsmall] using h3
      exact Or.inl ⟨hb7,rfl,hz⟩
    · rw [hl1,hq0,hb16] at h2
      simp at h2
  · have hl : (18+(b+(a+1)/10)/10)/10=1 := by
      rcases hbl with ⟨_,h⟩|⟨_,h⟩ <;> simp [h]
    rw [hl] at h3
    clear h0 h1 h2 ha hb hqc hac hbc hbl
    have hqd_cases : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
    refine Or.inr ⟨rfl,?_⟩
    rcases hqd_cases with hq0|hq1
    · have hsmall : d+k<10 := Nat.lt_of_div_eq_zero (by decide) hq0
      have hz : (d+1)%10=1 := by simpa [hq0] using h3
      left
      omega
    · have hz : (d+1)%10=0 := by simpa [hq1] using h3
      right
      omega

#print axioms phase46_prefix1515169_source_cases_scalar

end N228ClosingPrefix85.C14LastFourthDiagnostic

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- These three extraction helpers are name-only copies from the exact
-- pending Phase50FourteenFourthSources source.
private theorem last14_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem last14_prefix_four
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::A) (x::y::z::w::B)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[x,y,z,w] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem last14_predecessor_fourth
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z w : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::c::A) (x::y::z::w::B)) :
    ∃ d D, A=d::D := by
  have hn := accepted_length f (a::b::c::A) (x::y::z::w::B) hg h
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons d D => exact ⟨d,D,rfl⟩

private theorem last14_four_source
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (U T : List Nat) (x y z w : Nat) (hg : Geometry f)
    (h : Accept f U (x::y::z::w::T)) :
    ∃ a b c d A, U=a::b::c::d::A := by
  have hn := accepted_length f U (x::y::z::w::T) hg h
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
        | cons d A => exact ⟨a,b,c,d,A,rfl⟩

private theorem last14_aligned_twelve_inverse
    (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hhi : (a+k)/10=1)
    (he : (a+1)%10+(a+k)%10=12) :
    a=15 ∧ k=1 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+k) 10
  have dm : (a+1)%10<10 := Nat.mod_lt _ (by decide)
  have em : (a+k)%10<10 := Nat.mod_lt _ (by decide)
  rw [hhi] at ea
  rcases hl with hl|hl
  all_goals rw [hl] at da
  all_goals omega

private theorem last14_aligned_thirteen_inverse
    (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hhi : (a+k)/10=1)
    (he : (a+1)%10+(a+k)%10=13) :
    a=16 ∧ k=0 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+k) 10
  have dm : (a+1)%10<10 := Nat.mod_lt _ (by decide)
  have em : (a+k)%10<10 := Nat.mod_lt _ (by decide)
  rw [hhi] at ea
  rcases hl with hl|hl
  all_goals rw [hl] at da
  all_goals omega

/-- The full guarded closing47 inverse fixes all three leading source
cells. The fourth source and its actual reverse tail carry are retained. -/
private theorem last14_phase47_prefix121213_source
    (V A : List Nat) (a4 : Nat)
    (h47 : Accept closing47 V (12::12::13::a4::A)) :
    ∃ p P, V=15::15::16::p::P ∧ bounded P ∧
      p+exitCarry P.reverse 0<10 ∧
      a4=(p+1)%10+p+exitCarry P.reverse 0 := by
  obtain ⟨a,b,c,p,P,rfl⟩ :=
    last14_four_source closing47 V A 12 12 13 a4 (by decide) h47
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have hc : c≤18 := h47.1 c (by simp)
  have bP : bounded P := fun x hx => h47.1 x (by simp [hx])
  have bPP : bounded (p::P) := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry (p::P).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bPP x (List.mem_reverse.mp hx))
  have hqC : (c+exitCarry (p::P).reverse 0)/10≤1 := by omega
  have hqB : (b+(c+exitCarry (p::P).reverse 0)/10)/10≤1 := by omega
  have h47f : Accept f1 (a::b::c::p::P) (12::12::13::a4::A) := by
    simpa only [closing47] using h47
  have hguard := ((accept1 _ _).mp h47f).2.1
  have hhi :
      (a+(b+(c+exitCarry (p::P).reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hguard
  have hp := last14_prefix_three closing47
    a b c 12 12 13 (p::P) (a4::A) rfl h47
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry (p::P).reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry (p::P).reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry (p::P).reverse 0)%10]
        =[12,12,13] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨rfl,hqB1⟩ := last14_aligned_twelve_inverse
    a ((b+(c+exitCarry (p::P).reverse 0)/10)/10) ha hqB hhi hp1.1
  have hb12 :
      (b+1)%10+(b+(c+exitCarry (p::P).reverse 0)/10)%10=12 := by
    simpa using hp1.2.1
  obtain ⟨rfl,hqC1⟩ := last14_aligned_twelve_inverse
    b ((c+exitCarry (p::P).reverse 0)/10) hb hqC hqB1 hb12
  have hc13 :
      (c+1)%10+(c+exitCarry (p::P).reverse 0)%10=13 := by
    simpa using hp1.2.2.1
  obtain ⟨rfl,hk0⟩ := last14_aligned_thirteen_inverse
    c (exitCarry (p::P).reverse 0) hc hk hqC1 hc13
  have hsmall : p+exitCarry P.reverse 0<10 := by
    have hz : (p+exitCarry P.reverse 0)/10=0 := by
      simpa only [high_cons] using hk0
    omega
  have hp4 := last14_prefix_four closing47
    15 15 16 p 12 12 13 a4 P A rfl h47
  have hd := congrArg (List.drop 3) hp4
  have he : (p+1)%10+(p+exitCarry P.reverse 0)%10=a4 := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hd
  rw [Nat.mod_eq_of_lt hsmall] at he
  exact ⟨p,P,rfl,bP,hsmall,by omega⟩

private theorem last14_phase48_fourth
    (a b : Nat) (A B : List Nat)
    (h48 : Accept closing48 (12::12::13::a::A) (5::6::7::b::B)) :
    b=(a+1)%10+3+(a+exitCarry A.reverse 1)/10 := by
  have ha : a≤18 := h48.1 a (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a+exitCarry A.reverse 1)/10=0 ∨
      (a+exitCarry A.reverse 1)/10=1 := by omega
  have hp := last14_prefix_four closing48
    12 12 13 a 5 6 7 b A B rfl h48
  have hd := congrArg (List.drop 3) hp
  have he : (a+1)%10+3+(a+exitCarry A.reverse 1)/10=b := by
    rcases hq with hq|hq
    all_goals
      simpa [prefixFrame,closing48,digits,exitCarry,hq,Nat.add_assoc] using hd
  exact he.symm

private theorem last14_odd_complete
    (U V : List Nat)
    (hw : window U 1 0 [5+exitCarry U 1] [] [5]=V++[10]) :
    aligned U 1 0=V ∧ exitCarry U 1=0 := by
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp at hlast
  have hz : exitCarry U 1=0 := by omega
  refine ⟨?_,hz⟩
  have he : aligned U 1 0++[10]=V++[10] := by simpa [hz] using hw
  exact List.append_cancel_right he

/-- Every actual closing46 edge with target prefix15,15,16 and a
fourth cell has that fourth cell at least8. No tail is enumerated. -/
theorem phase46_prefix151516_fourth_lower
    (U P : List Nat) (p : Nat)
    (h46 : Accept closing46 U (15::15::16::p::P)) :
    8≤p := by
  obtain ⟨a,b,c,d,A,rfl⟩ :=
    last14_four_source closing46 U P 15 15 16 p (by decide) h46
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have hd : d≤18 := h46.1 d (by simp)
  have bA : bounded A := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry A.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have qD : (d+exitCarry A.reverse 0)/10≤1 := by omega
  have qC : (c+(d+exitCarry A.reverse 0)/10)/10≤1 := by omega
  have qB : (b+(c+(d+exitCarry A.reverse 0)/10)/10)/10≤1 := by omega
  have qA :
      (a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_four closing46
    a b c d 15 15 16 p A P rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry A.reverse 0)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry A.reverse 0)/10)%10]
        =[15,15,16,p] := by
    rcases qA with qA|qA
    all_goals
      simpa [prefixFrame,closing46,digits,exitCarry,qA,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact C14LastFourthDiagnostic.phase46_prefix151516_fourth_lower_scalar
    a b c d (exitCarry A.reverse 0) p ha hb hc hd hk
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1

/-- Three actual preceding edges select the only fourth-cell branch
compatible with the already established phase49 fourth alternatives.
All source cells and both reverse tail carries refer to these same words. -/
theorem phases46_48_prefix121213_fourth_chain
    (U V : List Nat) (a b : Nat) (A B : List Nat)
    (h46 : Accept closing46 U V)
    (h47 : Accept closing47 V (12::12::13::a::A))
    (h48 : Accept closing48 (12::12::13::a::A) (5::6::7::b::B))
    (hb : b=4 ∨ b=5 ∨ b=6) :
    ∃ P, bounded P ∧ V=15::15::16::9::P ∧ a=9 ∧ b=4 ∧
      exitCarry P.reverse 0=0 ∧ exitCarry A.reverse 1=1 := by
  obtain ⟨p,P,rfl,bP,hsmall,he47⟩ :=
    last14_phase47_prefix121213_source V A a h47
  have hp := phase46_prefix151516_fourth_lower U P p h46
  have he48 := last14_phase48_fourth a b A B h48
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hkP : exitCarry P.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bP x (List.mem_reverse.mp hx))
  have hkA : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have result := C14LastFourthDiagnostic.last_c14_fourth_chain_scalar
    p a b (exitCarry P.reverse 0) (exitCarry A.reverse 1)
    hp hsmall hkP hkA he47 he48 hb
  rcases result with ⟨rfl,hP,rfl,rfl,hA⟩
  exact ⟨P,bP,rfl,rfl,rfl,hP,hA⟩

/-- These are complete finite-tail equations, including both odd terminal
borders and the shifted closing48 terminal border. They are not a prefix
projection or a fresh choice of carry bits. -/
private theorem last14_full_tail_conditions
    (P A B C : List Nat)
    (hP : exitCarry P.reverse 0=0)
    (hA : exitCarry A.reverse 1=1)
    (hB : exitCarry B.reverse 0=1)
    (h47 : Accept closing47 (15::15::16::9::P) (12::12::13::9::A))
    (h48 : Accept closing48 (12::12::13::9::A) (5::6::7::4::B))
    (h49 : Accept closing49 (5::6::7::4::B) (11::12::14::9::C)) :
    exitCarry P 1=0 ∧ A=aligned P 1 0 ∧
      window A 1 1 [exitCarry A 1] [0] []=B++[5] ∧
      exitCarry B 0=0 ∧ C=aligned B 0 0 ∧
      P.length=A.length ∧ A.length=B.length ∧ B.length=C.length := by
  have h47f : Accept f1 (15::15::16::9::P) (12::12::13::9::A) := by
    simpa only [closing47] using h47
  obtain ⟨he47,hl47⟩ := last14_odd_complete _ _ ((accept1 _ _).mp h47f).2.2
  have hPlo : exitCarry P 1=0 := by
    simpa [exitCarry] using hl47
  have hPA : A=aligned P 1 0 := by
    have hd := congrArg (List.drop 4) he47
    simpa [aligned_cons,high_cons,hP] using hd.symm
  have h49f : Accept f5 (5::6::7::4::B) (11::12::14::9::C) := by
    simpa only [closing49] using h49
  obtain ⟨he49,hl49⟩ := last14_odd_complete _ _ ((accept5 _ _).mp h49f).2.2
  have hBlo : exitCarry B 0=0 := by
    simpa [exitCarry] using hl49
  have hBC : C=aligned B 0 0 := by
    have hd := congrArg (List.drop 4) he49
    simpa [aligned_cons,high_cons,hB] using hd.symm
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hlBound : exitCarry A 1≤1 := exit_bound A 1 (by decide) bA
  have hlCases : exitCarry A 1=0 ∨ exitCarry A 1=1 := by omega
  have hw0 := h48.2.2.1
  have h48high : exitCarry (12::12::13::9::A).reverse 1=1 := by
    simp only [high_cons,hA,Nat.reduceAdd,Nat.reduceDiv]
  dsimp only [frameWindow,closing48] at hw0
  rw [h48high] at hw0
  have hw :
      window (12::12::13::9::A) 1 1 [exitCarry A 1] [2] []=
        (5::6::7::4::B)++[5] := by
    rcases hlCases with hl|hl
    all_goals
      simpa [frameWindow,closing48,high_cons,hA,exitCarry,hl] using hw0
  have hAB : window A 1 1 [exitCarry A 1] [0] []=B++[5] := by
    have hd := congrArg (List.drop 4) hw
    simpa [window_cons,high_cons,hA] using hd
  have hn47 := accepted_length closing47
    (15::15::16::9::P) (12::12::13::9::A) (by decide) h47
  have hn48 := accepted_length closing48
    (12::12::13::9::A) (5::6::7::4::B) (by decide) h48
  have hn49 := accepted_length closing49
    (5::6::7::4::B) (11::12::14::9::C) (by decide) h49
  simp only [List.length_cons] at hn47 hn48 hn49
  exact ⟨hPlo,hPA,hAB,hBlo,hBC,by omega,by omega,by omega⟩

/-- On each independent original Fin3 lap, the simultaneous phase59
9,11 route, phase50 11,12,14 route and phase48 12,12,13 route force
the correlated fourth cells9,9,4,9. The complete words, four actual
edges, reverse tail carries0,1,1 and full terminal-tail equations remain
in the conclusion. No leading85 or additional width premise is used. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ P A B C, bounded P ∧ bounded A ∧ bounded B ∧ bounded C ∧
      Q ((76*k.val+199)%228)=15::15::16::9::P ∧
      Q ((76*k.val+200)%228)=12::12::13::9::A ∧
      Q ((76*k.val+201)%228)=5::6::7::4::B ∧
      Q ((76*k.val+202)%228)=11::12::14::9::C ∧
      S=9::A ∧ R=9::C ∧
      exitCarry P.reverse 0=0 ∧ exitCarry A.reverse 1=1 ∧
      exitCarry B.reverse 0=1 ∧
      Accept closing46 (Q ((76*k.val+198)%228)) (15::15::16::9::P) ∧
      Accept closing47 (15::15::16::9::P) (12::12::13::9::A) ∧
      Accept closing48 (12::12::13::9::A) (5::6::7::4::B) ∧
      Accept closing49 (5::6::7::4::B) (11::12::14::9::C) ∧
      exitCarry P 1=0 ∧ A=aligned P 1 0 ∧
      window A 1 1 [exitCarry A 1] [0] []=B++[5] ∧
      exitCarry B 0=0 ∧ C=aligned B 0 0 ∧
      P.length=A.length ∧ A.length=B.length ∧ B.length=C.length := by
  obtain ⟨b,c,B,C,bB,bC,h49word,h50full,hR,hcases⟩ :=
    first228_phase59_prefix911_prefix111214_fourth_sources
      Q h k T R h59 h50word
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hm2 : (s+2)%76=48 := by dsimp [s]; omega
  have hm3 : (s+3)%76=49 := by dsimp [s]; omega
  have hr1 : (76*k.val+199)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+201)%228=s+3 := by dsimp [s]; omega
  have hr4 : (76*k.val+202)%228=s+4 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hn3 : s+3+1=s+4 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have he48 : Accept closing48 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table48,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have he49 : Accept closing49 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table49,hn3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4]
      using hl (s+3) hs3
  have ht48 : Q (s+2)=12::12::13::S := by
    simpa only [hr2] using h48word
  have ht49 : Q (s+3)=5::6::7::b::B := by
    simpa only [hr3] using h49word
  have ht50 : Q (s+4)=11::12::14::c::C := by
    simpa only [hr4] using h50full
  have e48 : Accept closing48 (12::12::13::S) (5::6::7::b::B) := by
    simpa only [ht48,ht49] using he48
  obtain ⟨a,A,rfl⟩ := last14_predecessor_fourth
    closing48 12 12 13 5 6 7 b S B (by decide) e48
  have e47 : Accept closing47 (Q (s+1)) (12::12::13::a::A) := by
    simpa only [ht48] using he47
  have hbCases : b=4 ∨ b=5 ∨ b=6 := by omega
  obtain ⟨P,bP,h47full,ha,hb,hP,hA⟩ :=
    phases46_48_prefix121213_fourth_chain
      (Q s) (Q (s+1)) a b A B he46 e47 e48 hbCases
  rcases ha with rfl
  rcases hb with rfl
  have hBc : exitCarry B.reverse 0=1 ∧ c=9 := by omega
  rcases hBc with ⟨hB,rfl⟩
  have bA : bounded A := fun x hx => e48.1 x (by simp [hx])
  have e46full : Accept closing46 (Q s) (15::15::16::9::P) := by
    simpa only [h47full] using he46
  have e47full : Accept closing47 (15::15::16::9::P) (12::12::13::9::A) := by
    simpa only [h47full] using e47
  have e49full : Accept closing49 (5::6::7::4::B) (11::12::14::9::C) := by
    simpa only [ht49,ht50] using he49
  have h47word : Q ((76*k.val+199)%228)=15::15::16::9::P := by
    simpa only [hr1] using h47full
  have htail := last14_full_tail_conditions P A B C hP hA hB
    e47full e48 e49full
  exact ⟨P,A,B,C,bP,bA,bB,bC,h47word,h48word,h49word,h50full,rfl,hR,
    hP,hA,hB,e46full,e47full,e48,e49full,htail⟩

/-- The actual closing46 preimage of prefix15,15,16,9 has four bounded
source cells. Its fourth-cell alternatives retain the reverse carry of
the same arbitrary tail; the complete edge and tail length remain. -/
theorem phase46_prefix1515169_sources
    (U P : List Nat)
    (h46 : Accept closing46 U (15::15::16::9::P)) :
    ∃ a b c d D, bounded D ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ U=a::b::c::d::D ∧
      exitCarry D.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ exitCarry D.reverse 0=1)))) ∧
      Accept closing46 (a::b::c::d::D) (15::15::16::9::P) ∧
      D.length=P.length := by
  obtain ⟨a,b,c,d,D,rfl⟩ :=
    last14_four_source closing46 U P 15 15 16 9 (by decide) h46
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have hd : d≤18 := h46.1 d (by simp)
  have bD : bounded D := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have qD : (d+exitCarry D.reverse 0)/10≤1 := by omega
  have qC : (c+(d+exitCarry D.reverse 0)/10)/10≤1 := by omega
  have qB : (b+(c+(d+exitCarry D.reverse 0)/10)/10)/10≤1 := by omega
  have qA :
      (a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_four closing46
    a b c d 15 15 16 9 D P rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry D.reverse 0)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry D.reverse 0)/10)%10]
        =[15,15,16,9] := by
    rcases qA with qA|qA
    all_goals
      simpa [prefixFrame,closing46,digits,exitCarry,qA,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  have result := C14LastFourthDiagnostic.phase46_prefix1515169_source_cases_scalar
    a b c d (exitCarry D.reverse 0) ha hb hc hd hk
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1
  have hn := accepted_length closing46
    (a::b::c::d::D) (15::15::16::9::P) (by decide) h46
  simp only [List.length_cons] at hn
  exact ⟨a,b,c,d,D,bD,ha,hb,hc,hd,rfl,hk,
    result.1,result.2.1,result.2.2,h46,by omega⟩

/-- The same original-Q c14 route also restricts its actual phase46
source. The inherited four-edge chain and complete tail equations are
retained, together with the bounded source tail and its own reverse carry.
These are necessary alternatives, not assertions of realizability. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_phase46_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d D P A B C,
      bounded D ∧ bounded P ∧ bounded A ∧ bounded B ∧ bounded C ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧
      Q ((76*k.val+198)%228)=a::b::c::d::D ∧
      Q ((76*k.val+199)%228)=15::15::16::9::P ∧
      Q ((76*k.val+200)%228)=12::12::13::9::A ∧
      Q ((76*k.val+201)%228)=5::6::7::4::B ∧
      Q ((76*k.val+202)%228)=11::12::14::9::C ∧
      S=9::A ∧ R=9::C ∧
      exitCarry D.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ exitCarry D.reverse 0=1)))) ∧
      exitCarry P.reverse 0=0 ∧ exitCarry A.reverse 1=1 ∧
      exitCarry B.reverse 0=1 ∧
      Accept closing46 (a::b::c::d::D) (15::15::16::9::P) ∧
      Accept closing47 (15::15::16::9::P) (12::12::13::9::A) ∧
      Accept closing48 (12::12::13::9::A) (5::6::7::4::B) ∧
      Accept closing49 (5::6::7::4::B) (11::12::14::9::C) ∧
      exitCarry P 1=0 ∧ A=aligned P 1 0 ∧
      window A 1 1 [exitCarry A 1] [0] []=B++[5] ∧
      exitCarry B 0=0 ∧ C=aligned B 0 0 ∧
      D.length=P.length ∧ P.length=A.length ∧
      A.length=B.length ∧ B.length=C.length := by
  obtain ⟨P,A,B,C,bP,bA,bB,bC,h47word,h48full,h49word,h50full,
    hS,hR,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,
    hnPA,hnAB,hnBC⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
      Q h k T R S h59 h50word h48word
  obtain ⟨a,b,c,d,D,bD,ha,hb,hc,hd,h46word,hk,hac,hbc,hcases,
    e46full,hnDP⟩ :=
    phase46_prefix1515169_sources (Q ((76*k.val+198)%228)) P e46
  exact ⟨a,b,c,d,D,P,A,B,C,bD,bP,bA,bB,bC,ha,hb,hc,hd,
    h46word,h47word,h48full,h49word,h50full,hS,hR,hk,hac,hbc,hcases,
    hP,hA,hB,e46full,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,
    hnDP,hnPA,hnAB,hnBC⟩

#print axioms phase46_prefix1515169_sources
#print axioms first228_phase59_prefix911_prefix111214_prefix121213_phase46_sources

#print axioms phase46_prefix151516_fourth_lower
#print axioms phases46_48_prefix121213_fourth_chain
#print axioms first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
end N228ClosingPrefix85

/-! Additive fifth-cell lift. The preceding20 declarations remain exact.
The following three namespaces retain the checked generic/scalar bodies,
with only their leading imports relocated to the existing dependency.
The new original-Q linkage below is uncompiled and its imported source17
still requires exact artifact acceptance. All finite tails are retained. -/

namespace N228ClosingPrefix85.C14FifthTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.NeutralEvenBarrier
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The first coefficients of the three remaining tails are forced by
their actual aligned/shifted equations and reverse carry exits. -/
theorem fifth_cell_scalar
    (p a b kP kA kB : Nat)
    (ha : a≤18) (hkP : kP≤1) (hkA : kA≤1) (hkB : kB≤1)
    (hP : p+kP<10) (hA : 10≤a+kA) (hB : 10≤b+kB)
    (ea : a=(p+1)%10+p+kP)
    (eb : b=(a+1)%10) :
    p=8 ∧ kP=1 ∧ a=18 ∧ b=9 ∧ kB=1 := by
  have hbsmall : b<10 := by
    rw [eb]
    exact Nat.mod_lt _ (by decide)
  have hb9 : b=9 := by omega
  have hkB1 : kB=1 := by omega
  have ha18 : a=18 := by
    have dec := Nat.mod_add_div (a+1) 10
    have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    rcases hq with hq|hq
    all_goals rw [hq] at dec
    all_goals omega
  have hp8 : p=8 := by
    have dec := Nat.mod_add_div (p+1) 10
    have hq : (p+1)/10=0 ∨ (p+1)/10=1 := by omega
    rcases hq with hq|hq
    all_goals rw [hq] at dec
    all_goals omega
  have hkP1 : kP=1 := by
    have ep : 18=17+kP := by simpa [hp8,ha18] using ea
    omega
  exact ⟨hp8,hkP1,ha18,hb9,hkB1⟩

#print axioms fifth_cell_scalar
#check "D64B_C14_FIFTH_TAIL02_SCALAR_COMPLETE"

/-- An exact conditional tail implication. Both remaining source and
target tails retain forward carry0 and reverse carry1; all complete
window equations and arbitrary finite tails are preserved. -/
theorem full_tail_heads
    (P A B C : List Nat)
    (bP : ∀ x ∈ P, x≤18) (bA : ∀ x ∈ A, x≤18)
    (bB : ∀ x ∈ B, x≤18)
    (hP : exitCarry P.reverse 0=0)
    (hA : exitCarry A.reverse 1=1)
    (hB : exitCarry B.reverse 0=1)
    (lP : exitCarry P 1=0)
    (lB : exitCarry B 0=0)
    (ha : A=aligned P 1 0)
    (hw : window A 1 1 [exitCarry A 1] [0] []=B++[5])
    (hc : C=aligned B 0 0)
    (lenPA : P.length=A.length) (lenAB : A.length=B.length) :
    ∃ X Y Z W,
      P=8::X ∧ A=18::Y ∧ B=9::Z ∧ C=9::W ∧
      (∀ x ∈ X, x≤18) ∧ (∀ x ∈ Y, x≤18) ∧ (∀ x ∈ Z, x≤18) ∧
      exitCarry X 0=0 ∧ exitCarry X.reverse 0=1 ∧
      exitCarry Z 0=0 ∧ exitCarry Z.reverse 0=1 ∧
      Y=aligned X 0 0 ∧ W=aligned Z 0 0 ∧
      window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] ∧
      X.length=Y.length ∧ Y.length=Z.length ∧ Z.length=W.length := by
  have bnon : B≠[] := by
    intro e
    simp [e,exitCarry] at hB
  have pnon : P≠[] := by
    intro e
    have eb : B.length=0 := by simp [e] at lenPA; omega
    exact bnon (List.length_eq_zero.mp eb)
  have anon : A≠[] := by
    intro e
    have eb : B.length=0 := by simp [e] at lenAB; omega
    exact bnon (List.length_eq_zero.mp eb)
  cases P with
  | nil => exact False.elim (pnon rfl)
  | cons p X =>
    cases A with
    | nil => exact False.elim (anon rfl)
    | cons a Y =>
      cases B with
      | nil => exact False.elim (bnon rfl)
      | cons b Z =>
        have bX : ∀ x ∈ X, x≤18 := fun x hx => bP x (by simp [hx])
        have bY : ∀ x ∈ Y, x≤18 := fun x hx => bA x (by simp [hx])
        have bZ : ∀ x ∈ Z, x≤18 := fun x hx => bB x (by simp [hx])
        have ba : a≤18 := bA a (by simp)
        have kp : exitCarry X.reverse 0≤1 :=
          exit_bound _ 0 (by decide) (fun x hx => bX x (List.mem_reverse.mp hx))
        have ka : exitCarry Y.reverse 1≤1 :=
          exit_bound _ 1 (by decide) (fun x hx => bY x (List.mem_reverse.mp hx))
        have kb : exitCarry Z.reverse 0≤1 :=
          exit_bound _ 0 (by decide) (fun x hx => bZ x (List.mem_reverse.mp hx))
        have ep : (p+exitCarry X.reverse 0)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hP
        have ea : (a+exitCarry Y.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hA
        have eb : (b+exitCarry Z.reverse 0)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hB
        have sp : p+exitCarry X.reverse 0<10 :=
          Nat.lt_of_div_eq_zero (by decide) ep
        have sa : 10≤a+exitCarry Y.reverse 1 := by omega
        have sb : 10≤b+exitCarry Z.reverse 0 := by omega
        have eahead : a=(p+1)%10+p+exitCarry X.reverse 0 := by
          have eh := congrArg (fun L : List Nat => L.headD 0) ha
          simpa [aligned_cons,Nat.mod_eq_of_lt sp,Nat.add_assoc] using eh
        have ebhead : b=(a+1)%10 := by
          have eh := congrArg (fun L : List Nat => L.headD 0) hw
          simpa [window_cons] using eh.symm
        obtain ⟨rfl,kp1,rfl,rfl,kb1⟩ :=
          fifth_cell_scalar p a b
            (exitCarry X.reverse 0) (exitCarry Y.reverse 1) (exitCarry Z.reverse 0)
            ba kp ka kb sp sa sb eahead ebhead
        have eloX : exitCarry X 0=0 := by simpa [exitCarry] using lP
        have eloZ : exitCarry Z 0=0 := by simpa [exitCarry] using lB
        have hXY : Y=aligned X 0 0 := by
          have et := congrArg List.tail ha
          simpa [aligned_cons] using et
        have hCZ : C=9::aligned Z 0 0 := by
          simpa [aligned_cons,kb1] using hc
        have hwindow :
            window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] := by
          have et := congrArg List.tail hw
          have casesKA : exitCarry Y.reverse 1=0 ∨ exitCarry Y.reverse 1=1 := by omega
          rcases casesKA with he|he
          all_goals simpa [window_cons,exitCarry,he] using et
        refine ⟨X,Y,Z,aligned Z 0 0,rfl,rfl,rfl,hCZ,bX,bY,bZ,
          eloX,kp1,eloZ,kb1,hXY,rfl,hwindow,?_,?_,?_⟩
        · simpa using lenPA
        · simpa using lenAB
        · simp [NeutralRunInverse.aligned,digits_length]

#print axioms full_tail_heads
#check "D64B_C14_FIFTH_TAIL02_COMPLETE"
end N228ClosingPrefix85.C14FifthTail

namespace N228ClosingPrefix85.C14PreviousFifth
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem digit_plus_carry_eight
    (e k : Nat) (he : e≤18) (hk : k≤1)
    (h : e%10+(e+k)/10=8) :
    (e=8 ∧ (e+k)/10=0) ∨ (e=17 ∧ (e+k)/10=1) := by
  have de := Nat.mod_add_div e 10
  have qe : e/10=0 ∨ e/10=1 := by omega
  have qk : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
  rcases qe with qe|qe <;> rcases qk with qk|qk
  all_goals rw [qe] at de
  all_goals rw [qk] at h
  all_goals omega

private theorem next_digit_eight_high
    (e k : Nat) (he : e≤18) (hk : k≤1)
    (hq : (e+k)/10=1) (h : (e+1)%10=8) : e=17 := by
  have de := Nat.mod_add_div (e+1) 10
  have qe : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  rcases qe with qe|qe
  all_goals rw [qe] at de
  all_goals omega

/-- The fifth closing46 target cell8 restricts the fourth/fifth
source pair to (0,8), (0,17), or (9,17). The carry of the actual
remaining source tail is retained in every branch. -/
theorem phase46_prefix15151698_fifth_sources
    (a b c d e k : Nat) (he : e≤18) (hk : k≤1)
    (ha : a=8 ∨ a=17) (hb : b=7 ∨ b=16)
    (hcases :
      (b=7 ∧ c=9 ∧ d=0) ∨
      (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+k)/10=1))))
    (h5 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+k)/10)%10=8) :
    (d=0 ∧ e=8 ∧ (e+k)/10=0) ∨
      (d=0 ∧ e=17 ∧ (e+k)/10=1) ∨
      (d=9 ∧ e=17 ∧ (e+k)/10=1) := by
  have qsmall : (e+k)/10<10 := by omega
  have qmod : ((e+k)/10)%10=(e+k)/10 := Nat.mod_eq_of_lt qsmall
  rcases hcases with ⟨rfl,rfl,rfl⟩|⟨rfl,hd⟩
  · have h : e%10+(e+k)/10=8 := by
      rcases ha with rfl|rfl
      all_goals simpa [qmod] using h5
    rcases digit_plus_carry_eight e k he hk h with ⟨he8,hq⟩|⟨he17,hq⟩
    · exact Or.inl ⟨rfl,he8,hq⟩
    · exact Or.inr (Or.inl ⟨rfl,he17,hq⟩)
  · rcases hd with rfl|⟨rfl,hq⟩
    · have h : e%10+(e+k)/10=8 := by
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        all_goals simpa [qmod] using h5
      rcases digit_plus_carry_eight e k he hk h with ⟨he8,hq⟩|⟨he17,hq⟩
      · exact Or.inl ⟨rfl,he8,hq⟩
      · exact Or.inr (Or.inl ⟨rfl,he17,hq⟩)
    · have h : (e+1)%10=8 := by
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        all_goals simpa [hq] using h5
      exact Or.inr (Or.inr ⟨rfl,next_digit_eight_high e k he hk hq h,hq⟩)

#print axioms phase46_prefix15151698_fifth_sources
#check "D64B_C14_PREVIOUS_FIFTH01_COMPLETE"
end N228ClosingPrefix85.C14PreviousFifth

namespace N228ClosingPrefix85.C14PreviousAligned
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem low_zero_cell (x k t : Nat) (hk : k≤1)
    (hq : (x+k)/10=0)
    (he : x%10+(x+k)%10=t) :
```
