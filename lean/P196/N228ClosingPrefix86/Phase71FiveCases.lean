import P196.N228ClosingPrefix86.Phase71SevenCases
import P196.N228ClosingPrefix856EightEdges.Core

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem five_source_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y : Nat) (gf : Geometry f)
    (h : Accept f P (x::y::T)) : ∃ a b A, P=a::b::A := by
  have hn := accepted_length f P (x::y::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b A => exact ⟨a,b,A,rfl⟩

private theorem five_prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem five_formula70_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing70 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hbq : (b+k)/10≤1 := by omega
  have haq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing70,digits,exitCarry,haq]

private theorem five_formula69_two (a b k : Nat) :
    prefixFrame f3 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,f3,digits,exitCarry]

private theorem five_formula68_two (a b k : Nat)
    (hg : (a+(b+k)/10)/10=0) :
    prefixFrame closing68 [a,b] k =
      [(a+1)%10+9,
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  simp [prefixFrame,closing68,digits,exitCarry,hg]

private theorem five_head70_fifteen (a e : Nat)
    (ha : a≤18) (he : e≤1)
    (h : (a+1)%10+(5+(a+e)/10)=15) : a=18 := by
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+e)/10=0 ∨ (a+e)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  rcases hq with hq | hq
  all_goals rcases hg with hg | hg
  all_goals rw [hq] at hd
  all_goals rw [hg] at h
  all_goals omega

private theorem five_head69_eighteen (a e : Nat)
    (ha : a≤18) (he : e≤1) (hg : (a+e)/10=1)
    (h : (a+1)%10+(a+e)%10=18) : a=18 := by
  have he_cases : e=0 ∨ e=1 := by omega
  rcases he_cases with rfl | rfl
  · simp only [Nat.add_zero] at hg h
    have hd := Nat.mod_add_div a 10
    have hd1 := Nat.mod_add_div (a+1) 10
    rw [hg] at hd
    have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    rcases hq with hq | hq
    all_goals rw [hq] at hd1
    all_goals omega
  · have hd1 := Nat.mod_add_div (a+1) 10
    rw [hg] at hd1
    omega

/-- The complete accepted phase68 window includes its left border17.
With two physical target cells, its first target cell is at most17. -/
theorem phase68_head_le_seventeen (P T : List Nat) (x y : Nat)
    (h : Accept closing68 P (x::y::T)) : x≤17 := by
  obtain ⟨a,b,A,rfl⟩ := five_source_two closing68 P T x y (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hg : exitCarry (a::b::A).reverse 1=0 := by
    have hh := h.2.1
    change (if exitCarry (a::b::A).reverse 1=0 then true else false)=true at hh
    by_cases hz : exitCarry (a::b::A).reverse 1=0
    · exact hz
    · rw [if_neg hz] at hh
      cases hh
  rw [high_cons,high_cons] at hg
  have hp := take_window_prefix closing68 [a,b] A
  have hw := h.2.2.1
  change frameWindow closing68 ([a,b]++A)=[17]++(x::y::T)++[] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing68 [a,b] (exitCarry A.reverse 1)=[17,x] := by
    simpa using hp.symm
  rw [five_formula68_two a b _ hg] at hp'
  simp only [List.cons.injEq] at hp'
  have he : (b+exitCarry A.reverse 1)/10≤1 := by omega
  have ha7 := N228ClosingPrefix856EightEdges.Finite.head68 a _ ha he hg hp'.1
  subst a
  have hx := hp'.2.1
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at hx
  have hlt : 7+(b+exitCarry A.reverse 1)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hx
  have hrem : b%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem five_phases68_69_no_prefix18 (P R T : List Nat) (y : Nat)
    (h68 : Accept closing68 P R)
    (h69 : Accept f3 R (18::y::T)) : False := by
  obtain ⟨a,b,A,rfl⟩ := five_source_two f3 R T 18 y (by decide) h69
  have ha := h69.1 a (by simp)
  have hb := h69.1 b (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h69.1 z (by simp [List.mem_reverse.mp hz]))
  have hg := ((accept3 (a::b::A) (18::y::T)).mp h69).2.1
  rw [high_cons,high_cons] at hg
  have hp := five_prefix_two f3 a b 18 y A T rfl h69
  change prefixFrame f3 [a,b] (exitCarry A.reverse 0)=[18,y] at hp
  rw [five_formula69_two] at hp
  simp only [List.cons.injEq] at hp
  have he : (b+exitCarry A.reverse 0)/10≤1 := by omega
  have ha18 := five_head69_eighteen a _ ha he hg hp.1
  subst a
  have hbound := phase68_head_le_seventeen P A 18 b h68
  omega

/-- Three consecutive literal edges exclude target head15. The actual
intermediate words are shared, and no border or carry guard is dropped. -/
theorem phases68_69_70_no_prefix15 (P R S T : List Nat) (y : Nat)
    (h68 : Accept closing68 P R) (h69 : Accept f3 R S)
    (h70 : Accept closing70 S (15::y::T)) : False := by
  obtain ⟨a,b,A,rfl⟩ := five_source_two closing70 S T 15 y (by decide) h70
  have ha := h70.1 a (by simp)
  have hb := h70.1 b (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h70.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := five_prefix_two closing70 a b 15 y A T rfl h70
  change prefixFrame closing70 [a,b] (exitCarry A.reverse 0)=[15,y] at hp
  rw [five_formula70_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  have he : (b+exitCarry A.reverse 0)/10≤1 := by omega
  have ha18 := five_head70_fifteen a _ ha he hp.1
  subst a
  exact five_phases68_69_no_prefix18 P R A b h68 h69

/-- The exclusion applies at each independent original First228 lap,
without a leading85/86 premise or a fixed total width. -/
theorem first228_no_phase223_prefix15
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (y : Nat) (T : List Nat)
    (ht : Q ((76*k.val+223)%228)=15::y::T) : False := by
  let s := (76*k.val+220)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=68 := by dsimp [s]; omega
  have hm1 : (s+1)%76=69 := by dsimp [s]; omega
  have hm2 : (s+2)%76=70 := by dsimp [s]; omega
  have hr3 : s+3=(76*k.val+223)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h68 : Accept closing68 (Q s) (Q (s+1)) := by
    simpa only [hm0,table68,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h69 : Accept f3 (Q (s+1)) (Q (s+2)) := by
    have hadd : s+1+1=s+2 := by omega
    simpa only [hm1,table69,hadd,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have h70 : Accept closing70 (Q (s+2)) (15::y::T) := by
    have hadd : s+2+1=s+3 := by omega
    simpa only [hm2,table70,hadd,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3,Nat.mod_mod,hr3,ht]
      using hl (s+2) hs2
  exact phases68_69_70_no_prefix15 (Q s) (Q (s+1)) (Q (s+2)) T y h68 h69 h70

/-- Five necessary families preserve the accepted same-word tail/carry
correlations after eliminating only the two phase71 head15 alternatives. -/
theorem first228_prefix86_phase71_five_cases (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ A B C,
      ((Q ((76*k.val+225)%228)=10::1::0::B ∧
        exitCarry B.reverse 0=0 ∧
        Q ((76*k.val+224)%228)=1::0::0::A ∧
        Q ((76*k.val+223)%228)=10::9::9::C ∧ exitCarry C.reverse 0=1) ∨
       (Q ((76*k.val+225)%228)=10::5::10::B ∧
        exitCarry B.reverse 0=0 ∧
        ((Q ((76*k.val+224)%228)=1::4::6::A ∧
          Q ((76*k.val+223)%228)=10::11::12::C ∧ exitCarry C.reverse 0=1) ∨
         (Q ((76*k.val+224)%228)=1::4::15::A ∧
          Q ((76*k.val+223)%228)=10::11::17::C ∧ exitCarry C.reverse 0=0))) ∨
       (Q ((76*k.val+225)%228)=10::5::9::B ∧
        exitCarry B.reverse 0=1 ∧
        ((Q ((76*k.val+224)%228)=1::4::5::A ∧
          Q ((76*k.val+223)%228)=10::11::12::C ∧ exitCarry C.reverse 0=0) ∨
         (Q ((76*k.val+224)%228)=1::4::14::A ∧
          Q ((76*k.val+223)%228)=10::11::16::C ∧ exitCarry C.reverse 0=1)))) := by
  obtain ⟨A,B,C,hcases⟩ := first228_prefix86_phase71_seven_cases Q h k T hroot
  refine ⟨A,B,C,?_⟩
  rcases hcases with ⟨h73,hB,h72⟩ | hmiddle | hhigh
  · rcases h72 with hlow | ⟨_,_,h71,_⟩
    · exact Or.inl ⟨h73,hB,hlow⟩
    · rcases h71 with hfour | hnine
      · exact False.elim (first228_no_phase223_prefix15 Q h k 9 (4::C) hfour)
      · exact False.elim (first228_no_phase223_prefix15 Q h k 9 (9::C) hnine)
  · exact Or.inr (Or.inl hmiddle)
  · exact Or.inr (Or.inr hhigh)

#print axioms phase68_head_le_seventeen
#print axioms phases68_69_70_no_prefix15
#print axioms first228_no_phase223_prefix15
#print axioms first228_prefix86_phase71_five_cases
end N228ClosingPrefix86
