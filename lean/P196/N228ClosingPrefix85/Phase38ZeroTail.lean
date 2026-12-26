import P196.N228ClosingPrefix85.Phase38SixLower

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem source_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (x y z : Nat)
    (gf : Geometry f) (h : Accept f P (x::y::z::T)) :
    ∃ a b c A, P=a::b::c::A := by
  have hn := accepted_length f P (x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c A => exact ⟨a,b,c,A,rfl⟩

private theorem prefix_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (a b c x y z : Nat) (A T : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula61_three (a b c k : Nat) :
    prefixFrame closing61 [a,b,c] k =
      [a%10+(a+(b+(c+k)/10)/10)%10,
       (b+a/10)%10+(b+(c+k)/10)%10,
       (c+(b+a/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing61,closing71,digits,exitCarry]

private theorem head61_six (a q : Nat)
    (ha : a≤18) (hq : q≤1) (hgate : (a+q)/10=1)
    (hs : a%10+(a+q)%10=6) : a=13 ∧ q=0 := by
  have hd := Nat.mod_add_div a 10
  have he := Nat.mod_add_div (a+q) 10
  rw [hgate] at he
  have hqa : a/10=0 ∨ a/10=1 := by omega
  rcases hqa with hqa|hqa <;> rw [hqa] at hd <;> omega

private theorem head38_thirteen (a p : Nat)
    (ha : a≤18) (hp : p≤1)
    (h0 : (a+1)%10+(7+(a+p)/10)=13) : a=5 ∨ a=14 := by
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  have hl := Nat.mod_add_div (a+1) 10
  have hr := Nat.mod_add_div (a+p) 10
  rcases hq with hq|hq
  all_goals rcases hg with hg|hg
  all_goals rw [hq] at hl
  all_goals rw [hg] at hr h0
  all_goals omega

private theorem formula38_three (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing38 [a,b,c] k =
      [(a+1)%10+(7+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have haq : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing38,digits,exitCarry,haq]

/-- A shifted9 cannot keep both actual high carries zero across a finite tail. -/
private theorem shifted_nine_zero_tail (A T : List Nat) (L z : Nat)
    (hlen : T.length=A.length)
    (hA : exitCarry A.reverse 1=0)
    (hw : window A 1 1 [L] [9] []=T++[z]) :
    exitCarry T.reverse 0≠0 := by
  induction A generalizing T with
  | nil => simp [exitCarry] at hA
  | cons a A ih =>
    cases T with
    | nil => simp at hlen
    | cons t T =>
      rw [high_cons] at hA
      rw [window_cons] at hw
      simp only [List.cons_append,List.cons.injEq] at hw
      have hfirst := hw.1
      have hrest := hw.2
      have hlen' : T.length=A.length := by simpa using hlen
      intro hz
      rw [high_cons] at hz
      by_cases ha9 : a=9
      · subst a
        have hh : exitCarry A.reverse 1=0 := by omega
        have ht : t=9 := by simpa using hfirst.symm
        have htzero : exitCarry T.reverse 0=0 := by omega
        have hw' : window A 1 1 [L] [9] []=T++[z] := by
          simpa [hh] using hrest
        exact ih T hlen' hh hw' htzero
      · have ha8 : a≤8 := by omega
        have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hfirst
        omega

private theorem closing38_exact (Q Z : List Nat) :
    Accept closing38 Q Z ↔ bounded Q ∧
      window Q 1 1 [exitCarry Q 1] [7+exitCarry Q.reverse 1] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have h := exit_bound Q.reverse 1 (by decide)
      (by simpa [bounded] using b)
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    have hh : exitCarry Q.reverse 1=0 ∨ exitCarry Q.reverse 1=1 := by omega
    rcases ll with l|l
    all_goals rcases hh with h|h
    all_goals simp [Accept,frameWindow,closing38,b,l,h]
  · simp [Accept,b]

private theorem second_third38_six_zero (a b c k : Nat)
    (ha : a=5 ∨ a=14) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=6)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=0) :
    b=10 ∧ c=9 ∧ k=0 := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hp : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have hbzero : (b+(c+k)/10)%10=0 := by omega
  have hbdec := Nat.mod_add_div (b+(c+k)/10) 10
  rw [hbzero] at hbdec
  have hb_cases : b=0 ∨ b=9 ∨ b=10 := by
    rcases hq with hq|hq
    all_goals rcases hp with hp|hp
    all_goals rw [hp,hq] at hbdec
    all_goals omega
  have hbten : b=10 := by
    rcases hb_cases with hb0|hb9|hb10
    · subst b
      rcases ha with rfl|rfl
      all_goals rcases hq with hq|hq
      all_goals simp [hq] at h1
    · subst b
      rcases ha with rfl|rfl
      all_goals rcases hq with hq|hq
      all_goals simp [hq] at h1
    · exact hb10
  subst b
  have hqzero : (c+k)/10=0 := by
    rcases hq with hq|hq
    · exact hq
    · simp [hq] at hbzero
  have hsmall : c+k<10 := by omega
  have hcmod : (c+1)%10=0 := by
    rcases ha with rfl|rfl
    all_goals simpa [hqzero] using h2
  have hcq : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  have hcdec := Nat.mod_add_div (c+1) 10
  rw [hcmod] at hcdec
  rcases hcq with hcq|hcq
  all_goals rw [hcq] at hcdec
  all_goals omega

/-- An actual phase38 output13,6,0 has nonzero high carry on its remaining tail. -/
theorem phase38_prefix1360_tail_nonzero (P T : List Nat)
    (h38 : Accept closing38 P (13::6::0::T)) :
    exitCarry T.reverse 0≠0 := by
  obtain ⟨a,b,c,A,rfl⟩ :=
    source_three closing38 P T 13 6 0 (by decide) h38
  have ha : a≤18 := h38.1 a (by simp)
  have hb : b≤18 := h38.1 b (by simp)
  have hc : c≤18 := h38.1 c (by simp)
  have bA : bounded A := fun v hv => h38.1 v (by simp [hv])
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => bA v (List.mem_reverse.mp hv))
  have hp := prefix_three closing38 a b c 13 6 0 A T rfl h38
  change prefixFrame closing38 [a,b,c] (exitCarry A.reverse 1)=[13,6,0] at hp
  rw [formula38_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbp : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have haa := head38_thirteen a ((b+(c+exitCarry A.reverse 1)/10)/10)
    ha hbp hp.1
  obtain ⟨rfl,rfl,hk0⟩ :=
    second_third38_six_zero a b c _ haa hb hc hk hp.2.1 hp.2.2.1
  have hlen : T.length=A.length := by
    have hh := accepted_length closing38 (a::10::9::A) (13::6::0::T)
      (by decide) h38
    simpa using hh
  have hw := ((closing38_exact (a::10::9::A) (13::6::0::T)).mp h38).2
  have hdrop := congrArg (List.drop 3) hw
  have hw' : window A 1 1 [exitCarry A 1] [9] []=T++[5] := by
    rcases haa with rfl|rfl
    all_goals simpa [window_cons,high_cons,hk0,exitCarry] using hdrop
  exact shifted_nine_zero_tail A T (exitCarry A 1) 5 hlen hk0 hw'

private theorem phase39_prefix6130_data (P T : List Nat)
    (h39 : Accept closing61 P (6::13::0::T)) :
    ∃ F, P=13::6::0::F ∧ bounded F ∧ exitCarry F.reverse 0=0 := by
  obtain ⟨a,b,c,F,rfl⟩ :=
    source_three closing61 P T 6 13 0 (by decide) h39
  have ha : a≤18 := h39.1 a (by simp)
  have hb : b≤18 := h39.1 b (by simp)
  have hc : c≤18 := h39.1 c (by simp)
  have bF : bounded F := fun v hv => h39.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hfull := exit_bound (a::b::c::F).reverse 0 (by decide)
    (fun v hv => h39.1 v (List.mem_reverse.mp hv))
  have hne : exitCarry (a::b::c::F).reverse 0≠0 := by
    intro hz
    have hg := h39.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::c::F).reverse 0=1 := by omega
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three closing61 a b c 6 13 0 F T rfl h39
  change prefixFrame closing61 [a,b,c] (exitCarry F.reverse 0)=[6,13,0] at hp
  rw [formula61_three] at hp
  simp only [List.cons.injEq] at hp
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbp : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp0⟩ :=
    head61_six a ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbp hg hp.1
  have hsecond : (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=13 := by
    simpa using hp.2.1
  have hbq : b=6 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    have hd := Nat.mod_add_div (b+(c+exitCarry F.reverse 0)/10) 10
    have he := Nat.mod_add_div (b+1) 10
    rw [hbp0] at hd
    omega
  obtain ⟨rfl,hq0⟩ := hbq
  have hthird : c%10+(c+exitCarry F.reverse 0)%10=0 := by
    simpa using hp.2.2.1
  have hd := Nat.mod_add_div (c+exitCarry F.reverse 0) 10
  rw [hq0] at hd
  have hc0 : c=0 := by omega
  have hk0 : exitCarry F.reverse 0=0 := by omega
  subst c
  exact ⟨F,rfl,bF,hk0⟩

/-- Consecutive actual phases38/39 exclude6,13,0 at every finite width. -/
theorem phases38_39_no_prefix6130 (P R T : List Nat)
    (h38 : Accept (tableFrame 38) P R)
    (h39 : Accept (tableFrame 39) R (6::13::0::T)) : False := by
  have hf : tableFrame 39=closing61 := rfl
  have he39 : Accept closing61 R (6::13::0::T) := by
    simpa only [hf] using h39
  obtain ⟨F,hR,bF,hzero⟩ := phase39_prefix6130_data R T he39
  have he38 : Accept closing38 P (13::6::0::F) := by
    simpa only [table38,hR] using h38
  exact phase38_prefix1360_tail_nonzero P F he38 hzero

/-- The finite-tail obstruction applies to each independent original lap.
No width, nonempty-tail, leading85 or equal-lap hypothesis is introduced. -/
theorem first228_phase40_no_prefix6130
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+192)%228)≠6::13::0::T := by
  intro h40
  let s : Nat := (76*k.val+190)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm : s%76=38 := by dsimp [s]; omega
  have hm1 : (s+1)%76=39 := by dsimp [s]; omega
  have hr : (76*k.val+192)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he38 : Accept (tableFrame 38) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he39 : Accept (tableFrame 39) (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2,Nat.add_assoc]
      using hl (s+1) hs1
  have ht : Q (s+2)=6::13::0::T := by simpa only [hr] using h40
  rw [ht] at he39
  exact phases38_39_no_prefix6130 (Q s) (Q (s+1)) T he38 he39

#print axioms phase38_prefix1360_tail_nonzero
#print axioms phases38_39_no_prefix6130
#print axioms first228_phase40_no_prefix6130
end N228ClosingPrefix85
