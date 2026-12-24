import P196.NeutralNineLeftOpening.Prefix174135Boundary
import Lean

/-!
The remaining actual neutral1741353 prefix is incompatible with its two
incoming physical edges. The maximal prefix forces a dual nine latch.
Both genuine forward carry equations are retained in that latch, so its
finite terminus is impossible without a width or carry-schedule premise.
No original finite query or new scalar certificate is evaluated here.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem actual_three_geometry :
    ∀ C : Nat, Geometry (leftFrameAt 74 C) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_geometry
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem actual_three_prefix :
    ∀ (A B Z : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) (A++B) Z →
      prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
        (Z++[9]).take A.length := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_prefix
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem actual_three_source :
    ∀ (P T : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) P (6::8::12::T) →
      ∃ a b c A, P=a::b::c::A ∧
        (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral74_source_three
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem actual_three_odd_cut :
    ∀ (Z T : List Nat) (C : Nat), C≤1 →
      Accept (leftFrameAt 75 C) Z (17::4::13::T) →
      ∃ D, Z=6::8::12::6::D ∧ bounded D ∧
        exitCarry D.reverse (1-C)=0 ∧
        T=NeutralRunInverse.aligned D 0 (1-C)++[9] := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral75_prefix17413_cut
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem actual_three_maximal_source :
    ∀ (c d e f k v s : Nat),
      (c=5 ∨ c=14) → d≤18 → e≤18 → f≤18 → k≤1 → 2≤v → v≤9 →
      (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=6 →
      (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v →
      (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=s →
      s=v+9 → e+1=v ∧ f=9 ∧ k=1 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.OddStrict
      `N228ClosingPrefix174.odd_maximal_source
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem actual_three_six_formula :
    ∀ (a b c d e f k : Nat),
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.OddNext
      `N228ClosingPrefix174.odd_six_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem actual_three_no_left_nine :
    ∀ (W : Nat → List Nat) (C : Nat → Nat) (T : List Nat),
      W 0=[17,4,13,5,9]++T →
      (∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) →
      False := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineLeftOpening.Prefix1741359
      `NeutralNineLeftOpening.no_left1741359
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- The synthetic low border is a digit. The ordinary window recursion
therefore retains the original18 coefficient bound, including its terminus. -/
private theorem neutral_latch_window_bound (A : List Nat) (l h L b : Nat)
    (hL : L≤9) (hb : b≤9) :
    ∀ x ∈ window A l h [L] [b] [], x≤18 := by
  induction A generalizing l b with
  | nil =>
    intro x hx
    have hx' : x=L+b := by simpa [window,digits] using hx
    omega
  | cons q A ih =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have hm : (q+l)%10<10 := Nat.mod_lt _ (by decide)
      omega
    · apply ih ((q+l)/10) ((q+exitCarry A.reverse h)%10) ?_ x hx
      have hm : (q+exitCarry A.reverse h)%10<10 := Nat.mod_lt _ (by decide)
      omega

/-- A dual reverse-carry latch cannot cross a finite actual neutral even
suffix when both physical forward carry equations are retained. No relation
between the two carries is assumed in advance. -/
theorem neutral_actual_dual_latch_impossible (A : List Nat) :
    ∀ C0 C1 : Nat, C0≤1 → C1≤1 → bounded A →
      exitCarry A 0=C0 →
      exitCarry (window A 0 (1-C0) [9*(1-C0)] [0] []) 1=C1 →
      exitCarry A.reverse (1-C0)=1 →
      exitCarry (window A 0 (1-C0) [9*(1-C0)] [0] []).reverse (1-C1)=1 →
      False := by
  induction A with
  | nil =>
    intro C0 C1 hC0 hC1 hA hlo hzo hhi hzi
    have hc0 : C0=0 := by simpa only [exitCarry] using hlo.symm
    subst C0
    have hc1 : C1=1 := by simpa [window,digits,exitCarry] using hzo.symm
    subst C1
    simp [window,digits,exitCarry] at hzi
  | cons q A ih =>
    intro C0 C1 hC0 hC1 hA hlo hzo hhi hzi
    have hqbound : q≤18 := hA q (by simp)
    have hAbound : bounded A := fun a ha => hA a (by simp [ha])
    have hkbound : exitCarry A.reverse (1-C0)≤1 :=
      exit_bound _ (1-C0) (by omega) (by simpa [bounded] using hAbound)
    have hL : 9*(1-C0)≤9 := by omega
    have hwindow := neutral_latch_window_bound A (q/10) (1-C0)
      (9*(1-C0)) ((q+exitCarry A.reverse (1-C0))%10) hL (by
        have hm : (q+exitCarry A.reverse (1-C0))%10<10 :=
          Nat.mod_lt _ (by decide)
        omega)
    have hout := exit_bound
      (window A (q/10) (1-C0) [9*(1-C0)]
        [(q+exitCarry A.reverse (1-C0))%10] []).reverse (1-C1)
      (by omega) (by simpa using hwindow)
    rw [high_cons] at hhi
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,high_cons] at hzi
    simp only [Nat.add_zero] at hzi
    have hq : q=9 := by omega
    have hk : exitCarry A.reverse (1-C0)=1 := by omega
    subst q
    have hresthi :
        exitCarry (window A 0 (1-C0) [9*(1-C0)] [0] []).reverse (1-C1)=1 := by
      simp only [hk,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hzi hout
      omega
    have hrestlo : exitCarry A 0=C0 := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hlo
    have hrestout :
        exitCarry (window A 0 (1-C0) [9*(1-C0)] [0] []) 1=C1 := by
      rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at hzo
      simpa only [hk,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,exitCarry] using hzo
    exact ih C0 C1 hC0 hC1 hAbound hrestlo hrestout hk hresthi

private theorem neutral_drop_six (a b c d e f h L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 h [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) h [L]
        [(f+exitCarry F.reverse h)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

/-- The maximal prefix condition is joined to the true carry of BOTH
physical words; the original fixed-border latch is not applied here. -/
private theorem neutral74_maximal_actual_impossible (P T : List Nat)
    (C0 C1 : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hactual0 : exitCarry P 0=C0)
    (hactual1 : exitCarry (6::8::12::6::2::11::T) 1=C1)
    (hT : exitCarry T.reverse (1-C1)=1)
    (h74 : Accept (leftFrameAt 74 C0) P (6::8::12::6::2::11::T)) :
    False := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ :=
    actual_three_source P (6::2::11::T) C0 h74
  have hlen := accepted_length (leftFrameAt 74 C0) (a::b::c::A)
    (6::8::12::6::2::11::T) (actual_three_geometry C0) h74
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        have ha : a≤18 := h74.1 a (by simp)
        have hb : b≤18 := h74.1 b (by simp)
        have hd : d≤18 := h74.1 d (by simp)
        have he : e≤18 := h74.1 e (by simp)
        have hf : f≤18 := h74.1 f (by simp)
        have hF : bounded F := fun x hx => h74.1 x (by simp [hx])
        have hk : exitCarry F.reverse (1-C0)≤1 :=
          exit_bound _ (1-C0) (by omega) (by simpa [bounded] using hF)
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hp : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse (1-C0))=[6,8,12,6,2,11] := by
          simpa using actual_three_prefix [a,b,c,d,e,f] F
            (6::8::12::6::2::11::T) C0 h74
        have hform := actual_three_six_formula a b c d e f
          (exitCarry F.reverse (1-C0))
        rw [hp,hlow] at hform
        change [6,2,11] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse (1-C0))/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse (1-C0))/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse (1-C0))/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hev,hf9,hk1⟩ := actual_three_maximal_source c d e f
          (exitCarry F.reverse (1-C0)) 2 11
          hc hd he hf hk (by decide) (by decide) hform.1.symm hform.2.1.symm
          hform.2.2.1.symm (by decide)
        have hecarry : (e+(d+c/10)/10)/10=0 := by omega
        let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse (1-C0)=0
          then 5 else 6
        have hsingleton (n : Nat) :
            (if n=0 then ([5] : List Nat) else [6]) =
              [if n=0 then 5 else 6] := by
          by_cases hn : n=0 <;> simp [hn]
        have hwin : window (a::b::c::d::e::f::F) 0 (1-C0)
            [9*(1-C0)] [B] [] = (6::8::12::6::2::11::T)++[9] := by
          have hw := h74.2.2.1
          by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse (1-C0)=0
          all_goals simpa [leftFrameAt,table74,frameWindow,
            PeriodicCapGluing.leftFrame,closingEven,B,hg,hsingleton] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
        change (window (a::b::c::d::e::f::F) 0 (1-C0)
          [9*(1-C0)] [B] []).drop 6 = ((6::8::12::6::2::11::T)++[9]).drop 6 at hdrop
        rw [neutral_drop_six] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow,hecarry,hf9,hk1] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        have hsource : exitCarry F 0=C0 := by
          simpa only [exitCarry,Nat.add_zero,hlow,hecarry,hf9,
            Nat.reduceAdd,Nat.reduceDiv] using hactual0
        have htarget : exitCarry T 1=C1 := by
          simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hactual1
        apply neutral_actual_dual_latch_impossible F C0 C1 hC0 hC1 hF hsource
        · rw [hdrop,exit_append,htarget]
          simp only [exitCarry]
          omega
        · exact hk1
        · rw [hdrop,List.reverse_append,exit_append]
          have hnine : (9+(1-C1))/10=1-C1 := by omega
          simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
            exitCarry,hnine] using hT

private theorem neutral_closing1741353_impossible (P Z T : List Nat)
    (C0 C1 : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hactual0 : exitCarry P 0=C0) (hactual1 : exitCarry Z 1=C1)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (17::4::13::5::3::T)) :
    False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ :=
    actual_three_odd_cut Z (5::3::T) C1 hC1 h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse (1-C1) (by omega) (by simpa [bounded] using bE)
    rw [high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=2 := by omega
    have hgE : exitCarry E.reverse (1-C1)=1 := by omega
    subst e
    have wE : 3::T=NeutralRunInverse.aligned E 0 (1-C1)++[9] := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse (1-C1) (by omega) (by simpa [bounded] using bF)
      rw [high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hf : f=11 := by omega
      have hgF : exitCarry F.reverse (1-C1)=1 := by omega
      subst f
      exact neutral74_maximal_actual_impossible P F C0 C1 hC0 hC1
        hactual0 hactual1 hgF h74

/-- The exact remaining fifth3 branch is impossible under the same actual
LeftCaps228 hypothesis, without width or tail restrictions. -/
theorem leftCaps228_no_prefix174135_three (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (T : List Nat)
    (hroot : P (76*k.val)=[17,4,13,5,3]++T) : False := by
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
      (P (s+1)++[9,9]) (17::4::13::5::3::(T++[9,9])) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h75
  exact neutral_closing1741353_impossible (P s++[9,9])
    (P (s+1)++[9,9]) (T++[9,9]) (leftCarry (P s) s)
    (leftCarry (P (s+1)) (s+1)) hC0 hC1 hactual0 hactual1 h74 h75'

/-- Every fifth coefficient is eliminated using the separately checked
boundary necessity and the exact-three physical latch. -/
theorem leftCaps228_no_prefix174135_fifth (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (w : Nat) (T : List Nat)
    (hroot : P (76*k.val)=[17,4,13,5,w]++T) : False := by
  have hw := leftCaps228_prefix174135_fifth_eq_three P hL k w T hroot
  subst w
  exact leftCaps228_no_prefix174135_three P hL k T hroot

/-- Full fourth5 exclusion. A free word ending immediately after5 has a
synthetic next9 and is already covered by the accepted nine opening chain.
Every nonempty free tail is covered by the exact-three closing argument. -/
theorem leftCaps228_no_prefix174135 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (T : List Nat)
    (hroot : P (76*k.val)=[17,4,13,5]++T) : False := by
  cases T with
  | nil =>
    apply actual_three_no_left_nine (lapWord P k) (lapCarry P k) [9]
    · simpa only [lapWord,Nat.add_zero,List.append_assoc,List.append_nil,
        List.cons_append,List.nil_append] using
        congrArg (fun Q : List Nat => Q++[9,9]) hroot
    · intro t ht
      exact lap_accept P hL k t (by omega)
  | cons w U =>
    exact leftCaps228_no_prefix174135_fifth P hL k w U
      (by simpa only [List.cons_append,List.nil_append] using hroot)

theorem leftCaps228_take4_ne_prefix174135 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) :
    (P (76*k.val)).take 4 ≠ [17,4,13,5] := by
  intro he
  apply leftCaps228_no_prefix174135 P hL k ((P (76*k.val)).drop 4)
  simpa only [he] using (List.take_append_drop 4 (P (76*k.val))).symm

#print axioms neutral_actual_dual_latch_impossible
#print axioms leftCaps228_no_prefix174135_three
#print axioms leftCaps228_no_prefix174135_fifth
#print axioms leftCaps228_no_prefix174135
#print axioms leftCaps228_take4_ne_prefix174135
end NeutralNineLeftOpening

