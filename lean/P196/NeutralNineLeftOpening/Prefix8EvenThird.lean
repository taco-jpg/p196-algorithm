import P196.NeutralNineLeftOpening.Prefix17413EvenStrict
import P196.N228ClosingPrefix.Core
import Lean

/-!
Adjacent bound after an actual neutral head eight and an even second
coefficient. The same incoming prefix and true reverse suffix inlet are
retained. Equality forces the accepted complementary zero latch with both
actual forward exits. The free width and tail are arbitrary.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem third8_geometry :
    ∀ C : Nat, Geometry (leftFrameAt 74 C) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_geometry
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem third8_prefix :
    ∀ (A B Z : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) (A++B) Z →
      prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
        (Z++[9]).take A.length := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_prefix
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem third8_cut :
    ∀ (Q Z : List Nat) (C : Nat), C≤1 →
      Accept (leftFrameAt 75 C) Q Z →
      ∃ A, Q=6::A ∧ bounded A ∧ exitCarry A.reverse (1-C)=0 ∧
        Z=NeutralRunInverse.aligned A 0 (1-C)++[9] := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral75_cut
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem third8_head_preimage :
    ∀ (a k : Nat), a≤18 → k≤1 →
      prefixFrame closingEven [a] k=[6] → a=1 ∨ a=10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.Core
      `N228ClosingPrefix174.head_preimage
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem third8_four_formula (a b d e k : Nat) :
    (prefixFrame closingEven [a,b,d,e] k).drop 1 =
      [(b+a/10)%10+(a+(b+(d+(e+k)/10)/10)/10)%10,
       (d+(b+a/10)/10)%10+(b+(d+(e+k)/10)/10)%10,
       (e+(d+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10] := by
  by_cases hg : (a+(b+(d+(e+k)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

-- Symbolic bounded quotient identities; no new finite table.
private theorem third8_middle_preimages (a b d k v : Nat)
    (ha : a=1 ∨ a=10) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (hv : 3≤v) (hv9 : v≤9)
    (h1 : (b+a/10)%10+(a+(b+(d+k)/10)/10)%10=4)
    (h2 : (d+(b+a/10)/10)%10+(b+(d+k)/10)%10=v) :
    (b=3 ∨ b=12) ∧ (d+3=v ∨ d=v+6) := by
  have ha10 : a≤10 := by rcases ha with ha|ha <;> omega
  have he : (d+k)/10≤1 := by omega
  have hq : (b+(d+k)/10)/10≤1 := by omega
  have hbcase : b=3 ∨ b=12 := by
    clear h2
    rcases ha with rfl|rfl
    · simp only [Nat.reduceDiv,Nat.add_zero] at h1
      have hr : (1+(b+(d+k)/10)/10)%10=1+(b+(d+k)/10)/10 := by omega
      rw [hr] at h1
      by_cases hb10 : b<10
      · have hrb : b%10=b := Nat.mod_eq_of_lt hb10
        rw [hrb] at h1
        have hb3 : b≤3 := by omega
        have hq0 : (b+(d+k)/10)/10=0 := by omega
        rw [hq0] at h1
        exact Or.inl (by omega)
      · have hq1 : (b+(d+k)/10)/10=1 := by omega
        have hrb : b%10=b-10 := by omega
        rw [hq1,hrb] at h1
        exact Or.inr (by omega)
    · simp only [Nat.reduceDiv] at h1
      have hr : (10+(b+(d+k)/10)/10)%10=(b+(d+k)/10)/10 := by omega
      rw [hr] at h1
      by_cases hb9 : b<9
      · have hrb : (b+1)%10=b+1 := by omega
        rw [hrb] at h1
        have hb3 : b≤3 := by omega
        have hq0 : (b+(d+k)/10)/10=0 := by omega
        rw [hq0] at h1
        exact Or.inl (by omega)
      · by_cases hb_eq : b=9
        · subst b
          simp only [Nat.reduceAdd,Nat.reduceMod] at h1
          omega
        · have hq1 : (b+(d+k)/10)/10=1 := by omega
          have hrb : (b+1)%10=b-9 := by omega
          rw [hq1,hrb] at h1
          exact Or.inr (by omega)
  refine ⟨hbcase,?_⟩
  rcases hbcase with rfl|rfl
  · have hl : (3+a/10)/10=0 := by omega
    have hr : (3+(d+k)/10)%10=3+(d+k)/10 := by omega
    rw [hl,hr,Nat.add_zero] at h2
    by_cases hd10 : d<10
    · have hm : d%10=d := Nat.mod_eq_of_lt hd10
      rw [hm] at h2
      left
      omega
    · have hm : d%10=d-10 := by omega
      have he1 : (d+k)/10=1 := by omega
      rw [hm,he1] at h2
      right
      omega
  · have hl : (12+a/10)/10=1 := by omega
    have hr : (12+(d+k)/10)%10=2+(d+k)/10 := by omega
    rw [hl,hr] at h2
    by_cases hd9 : d<9
    · have hm : (d+1)%10=d+1 := by omega
      have he0 : (d+k)/10=0 := by omega
      rw [hm,he0] at h2
      left
      omega
    · by_cases hdeq : d=9
      · subst d
        simp only [Nat.reduceAdd,Nat.reduceMod] at h2
        right
        omega
      · have hm : (d+1)%10=d-9 := by omega
        have he1 : (d+k)/10=1 := by omega
        rw [hm,he1] at h2
        right
        omega

private theorem third8_adjacent_lower (d e l k v s : Nat)
    (he : e≤18) (hl : l≤1) (hk : k≤1) (hv : 3≤v) (hv9 : v≤9)
    (hd : d+3=v ∨ d=v+6)
    (hs : (e+(d+l)/10)%10+(d+(e+k)/10)%10=s) : v≤s+4 := by
  have hq : (e+k)/10≤1 := by omega
  rcases hd with hd|hd
  · have hlow : (d+l)/10=0 := by omega
    have hhigh : (d+(e+k)/10)%10=d+(e+k)/10 := by omega
    rw [hlow,hhigh] at hs
    omega
  · by_cases hv3 : v=3
    · omega
    have hlow : (d+l)/10=1 := by omega
    have hhigh : (d+(e+k)/10)%10+4=v+(e+k)/10 := by omega
    rw [hlow] at hs
    omega

private theorem third8_minimal_source (d e l k v s : Nat)
    (he : e≤18) (hl : l≤1) (hk : k≤1) (hv : 3≤v) (hv9 : v≤9)
    (hd : d+3=v ∨ d=v+6)
    (hs : (e+(d+l)/10)%10+(d+(e+k)/10)%10=s)
    (hmin : s+4=v) : d=v+6 ∧ e=9 ∧ k=0 := by
  have hq : (e+k)/10≤1 := by omega
  have hv4 : 4≤v := by omega
  rcases hd with hd|hd
  · have hlow : (d+l)/10=0 := by omega
    have hhigh : (d+(e+k)/10)%10=d+(e+k)/10 := by omega
    rw [hlow,hhigh] at hs
    omega
  · have hlow : (d+l)/10=1 := by omega
    have hhigh : (d+(e+k)/10)%10+4=v+(e+k)/10 := by omega
    rw [hlow] at hs
    have heq : (e+k)/10=0 := by omega
    have hrem : (e+1)%10=0 := by omega
    have he9 : e=9 := by omega
    exact ⟨hd,he9,by omega⟩

private theorem third8_drop_four (a b d e h L B : Nat) (A : List Nat) :
    (window (a::b::d::e::A) 0 h [L] [B] []).drop 4 =
      window A ((e+(d+(b+a/10)/10)/10)/10) h [L]
        [(e+exitCarry A.reverse h)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

private theorem neutral74_prefix64_adjacent_actual (P T : List Nat)
    (C0 C1 v s : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hv : 3≤v) (hv9 : v≤9)
    (hactual0 : exitCarry P 0=C0)
    (hactual1 : exitCarry (6::4::v::s::T) 1=C1)
    (h74 : Accept (leftFrameAt 74 C0) P (6::4::v::s::T)) :
    v≤s+4 ∧ (exitCarry T.reverse (1-C1)=0 → v<s+4) := by
  have hlen := accepted_length (leftFrameAt 74 C0) P (6::4::v::s::T)
    (third8_geometry C0) h74
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d P =>
        cases P with
        | nil => simp at hlen
        | cons e A =>
          have ha : a≤18 := h74.1 a (by simp)
          have hb : b≤18 := h74.1 b (by simp)
          have hd : d≤18 := h74.1 d (by simp)
          have he : e≤18 := h74.1 e (by simp)
          have hA : bounded A := fun x hx => h74.1 x (by simp [hx])
          have hk : exitCarry A.reverse (1-C0)≤1 :=
            exit_bound _ (1-C0) (by omega) (by simpa [bounded] using hA)
          have hk1 : exitCarry (b::d::e::A).reverse (1-C0)≤1 :=
            exit_bound _ (1-C0) (by omega)
              (fun x hx => h74.1 x (by simp [List.mem_reverse.mp hx]))
          have hp1 : prefixFrame closingEven [a]
              (exitCarry (b::d::e::A).reverse (1-C0))=[6] := by
            simpa using third8_prefix [a] (b::d::e::A) (6::4::v::s::T) C0 h74
          have hacase := third8_head_preimage a _ ha hk1 hp1
          have hp : prefixFrame closingEven [a,b,d,e]
              (exitCarry A.reverse (1-C0))=[6,4,v,s] := by
            simpa using third8_prefix [a,b,d,e] A (6::4::v::s::T) C0 h74
          have hf := third8_four_formula a b d e (exitCarry A.reverse (1-C0))
          rw [hp] at hf
          change [4,v,s] =
            [(b+a/10)%10+(a+(b+(d+(e+exitCarry A.reverse (1-C0))/10)/10)/10)%10,
             (d+(b+a/10)/10)%10+(b+(d+(e+exitCarry A.reverse (1-C0))/10)/10)%10,
             (e+(d+(b+a/10)/10)/10)%10+(d+(e+exitCarry A.reverse (1-C0))/10)%10]
            at hf
          simp only [List.cons.injEq] at hf
          obtain ⟨_,hdcase⟩ := third8_middle_preimages a b d
            ((e+exitCarry A.reverse (1-C0))/10) v hacase hb hd (by omega)
            hv hv9 hf.1.symm hf.2.1.symm
          have hlow : (b+a/10)/10≤1 := by omega
          have hweak := third8_adjacent_lower d e ((b+a/10)/10)
            (exitCarry A.reverse (1-C0)) v s he hlow hk hv hv9 hdcase hf.2.2.1.symm
          refine ⟨hweak,?_⟩
          intro hT
          by_cases hgood : v<s+4
          · exact hgood
          apply False.elim
          have hmin : s+4=v := by omega
          obtain ⟨hdv,he9,hk0⟩ := third8_minimal_source d e ((b+a/10)/10)
            (exitCarry A.reverse (1-C0)) v s he hlow hk hv hv9 hdcase hf.2.2.1.symm hmin
          have hdcarry : (d+(b+a/10)/10)/10=1 := by omega
          let B : Nat := if exitCarry (a::b::d::e::A).reverse (1-C0)=0
            then 5 else 6
          have hsingleton (n : Nat) :
              (if n=0 then ([5] : List Nat) else [6]) =
                [if n=0 then 5 else 6] := by
            by_cases hn : n=0 <;> simp [hn]
          have hwin : window (a::b::d::e::A) 0 (1-C0)
              [9*(1-C0)] [B] [] = (6::4::v::s::T)++[9] := by
            have hw := h74.2.2.1
            by_cases hg : exitCarry (a::b::d::e::A).reverse (1-C0)=0
            all_goals simpa [leftFrameAt,table74,frameWindow,
              PeriodicCapGluing.leftFrame,closingEven,B,hg,hsingleton] using hw
          have hdrop := congrArg (fun W : List Nat => W.drop 4) hwin
          change (window (a::b::d::e::A) 0 (1-C0)
            [9*(1-C0)] [B] []).drop 4 = ((6::4::v::s::T)++[9]).drop 4 at hdrop
          rw [third8_drop_four] at hdrop
          simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
          rw [hdcarry,he9,hk0] at hdrop
          simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
          have hsource : exitCarry A 1=C0 := by
            simpa only [exitCarry,Nat.add_zero,hdcarry,he9,
              Nat.reduceAdd,Nat.reduceDiv] using hactual0
          have hvdiv : v/10=0 := by omega
          have hsdiv : s/10=0 := by omega
          have htarget : exitCarry T 0=C1 := by
            simpa only [exitCarry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
              hvdiv,hsdiv] using hactual1
          apply neutral_actual_zero_latch_impossible A C0 C1 hC0 hC1 hA hsource
          · rw [hdrop,exit_append,htarget]
            simp only [exitCarry]
            omega
          · exact hk0
          · rw [hdrop,List.reverse_append,exit_append]
            have hnine : (9+(1-C1))/10=1-C1 := by omega
            simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
              exitCarry,hnine] using hT

/-- The adjacent bound uses one incoming prefix and its true suffix port.
The fourth returned cell is explicit, including the actual padded case. -/
theorem neutral_closing_head8_even_third (P Z T : List Nat)
    (C0 C1 v w u : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hv : 3≤v) (hv9 : v≤9)
    (hactual0 : exitCarry P 0=C0) (hactual1 : exitCarry Z 1=C1)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (8::(2*v)::w::u::T)) :
    2*v<w+8 := by
  obtain ⟨A,rfl,b,g,z⟩ := third8_cut Z (8::(2*v)::w::u::T) C1 hC1 h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits] at z
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse (1-C1) (by omega) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at z
    simp only [List.cons_append,List.cons.injEq] at z
    have ha : a=4 := by omega
    have hgA : exitCarry A.reverse (1-C1)=0 := by omega
    subst a
    have zA : (2*v)::w::u::T=NeutralRunInverse.aligned A 0 (1-C1)++[9] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using z.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits] at zA
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun x hx => bA x (by simp [hx])
      have hC := exit_bound C.reverse (1-C1) (by omega) (by simpa [bounded] using bC)
      rw [high_cons] at hgA
      rw [aligned_cons] at zA
      simp only [List.cons_append,List.cons.injEq] at zA
      have hc : c=v := by omega
      have hgC : exitCarry C.reverse (1-C1)=0 := by omega
      subst c
      have hvdiv : v/10=0 := by omega
      have zC : w::u::T=NeutralRunInverse.aligned C 0 (1-C1)++[9] := by
        simpa only [exitCarry,Nat.add_zero,hvdiv] using zA.2
      cases C with
      | nil => simp [NeutralRunInverse.aligned,digits] at zC
      | cons f F =>
        have bf := bC f (by simp)
        have bF : bounded F := fun x hx => bC x (by simp [hx])
        have hF := exit_bound F.reverse (1-C1) (by omega) (by simpa [bounded] using bF)
        have hadj := neutral74_prefix64_adjacent_actual P F C0 C1 v f
          hC0 hC1 hv hv9 hactual0 hactual1 h74
        have hweak : v≤f+4 := hadj.1
        rw [high_cons] at hgC
        rw [aligned_cons] at zC
        simp only [List.cons_append,List.cons.injEq] at zC
        by_cases hgood : 2*v<w+8
        · exact hgood
        have hgF : exitCarry F.reverse (1-C1)=0 := by omega
        have hstrict := hadj.2 hgF
        omega

/-- At independent actual roots0/76/152, [8,2*v,w] forces 2*v<w+8.
There is no fixed width, tail, carry schedule or old closing-border premise. -/
theorem leftCaps228_head8_even_third (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (v w : Nat) (T : List Nat)
    (hv : 3≤v) (hv9 : v≤9)
    (hroot : P (76*k.val)=[8,2*v,w]++T) : 2*v<w+8 := by
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hL s hs
  have he1 := hL (s+1) hs1
  have hC0 : leftCarry (P s) s≤1 :=
    exit_bound _ _ (low_in_bound s) he0.1
  have hC1 : leftCarry (P (s+1)) (s+1)≤1 :=
    exit_bound _ _ (low_in_bound (s+1)) he1.1
  have hactual0 : exitCarry (P s++[9,9]) 0=leftCarry (P s) s := by
    simp only [leftCarry,hm,table74,closingEven]
  have hactual1 : exitCarry (P (s+1)++[9,9]) 1=
      leftCarry (P (s+1)) (s+1) := by
    simp only [leftCarry,hm1,table75,closingOdd]
  have h74 : Accept (leftFrameAt 74 (leftCarry (P s) s))
      (P s++[9,9]) (P (s+1)++[9,9]) := by
    simpa only [leftFrameAt,hm,Nat.reduceMod,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (P (76*k.val)++[9,9]) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [leftFrameAt,hm1,Nat.reduceMod,ha,hz] using he1
  rw [hroot] at h75
  have h75' : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (8::(2*v)::w::(T++[9,9])) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h75
  obtain ⟨u,U,hTail⟩ : ∃ (u : Nat) (U : List Nat), T++[9,9]=u::U := by
    cases T with
    | nil => exact ⟨9,[9],rfl⟩
    | cons u U => exact ⟨u,U++[9,9],rfl⟩
  rw [hTail] at h75'
  exact neutral_closing_head8_even_third (P s++[9,9])
    (P (s+1)++[9,9]) U (leftCarry (P s) s)
    (leftCarry (P (s+1)) (s+1)) v w u hC0 hC1 hv hv9 hactual0 hactual1 h74 h75'

#print axioms neutral_closing_head8_even_third
#print axioms leftCaps228_head8_even_third
end NeutralNineLeftOpening



