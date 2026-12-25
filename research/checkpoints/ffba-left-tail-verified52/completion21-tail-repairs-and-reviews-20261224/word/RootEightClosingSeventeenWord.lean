import P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
import P196.UniformCapLeftTailDynamics.ShiftedNinePrefix
import Lean.PrivateName

/-! The two physical predecessor ports of the closing fifth value eighteen
give a terminal restriction on the same aligned root prefix. The positive
nine-prefix invariant is used only in the branch whose reverse inlet is one. -/
namespace UniformCapLeftTailDynamics.ClosingSixSeventeen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open OpeningThirdInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "seventeenDropBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.drop_bound))
macro "seventeenLastBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.last_bound))
macro "seventeenShiftedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.shifted_last))
macro "seventeenAlignedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.aligned_last))

def word (P : List Nat) (r h p : Nat) : List Nat :=
  List.zipWith (·+·) (digits P 0++[r])
    (p::(digits P.reverse h).reverse)

private theorem word_append (A : List Nat) (x r h p : Nat) :
    word (A++[x]) r h p =
      word A ((x+exitCarry A 0)%10) ((x+h)/10) p++[r+(x+h)%10] := by
  have hlo : digits (A++[x]) 0 =
      digits A 0++[(x+exitCarry A 0)%10] := by
    simp only [digits_append,digits,List.append_nil]
  have hhi : (digits (A++[x]).reverse h).reverse =
      (digits A.reverse ((x+h)/10)).reverse++[(x+h)%10] := by
    simp [List.reverse_append,digits]
  have hlen : (digits A 0++[(x+exitCarry A 0)%10]).length =
      (p::(digits A.reverse ((x+h)/10)).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [r]) (l₂' := [(x+h)%10]) hlen
  unfold word
  rw [hlo,hhi]
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left] using hj

private theorem exit_last (L : List Nat) (l : Nat) (hne : L≠[]) :
    exitCarry L l=(L.getLastD 0+exitCarry L.dropLast l)/10 := by
  have he := congrArg (fun A : List Nat => exitCarry A l)
    (opening_split_last L hne)
  dsimp only at he
  rw [exit_append] at he
  exact he

private theorem zero_last_nine (x b : Nat) (hb : b≤1)
    (hout : (x+b)/10=0) (hmax : 18=9+x%10) : x=9 ∧ b=0 := by
  have hx : x≤9 := by omega
  have hm : x%10=x := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hmax
  constructor <;> omega

private theorem one_last_eighteen (x b : Nat) (hx : x≤18) (hb : b≤1)
    (hout : (x+b)/10=1) (hmax : 18=9+(x+1)%10) : x=18 := by
  have hx9 : 9≤x := by omega
  by_cases he : x=9
  · subst x
    change 18=9+0 at hmax
    omega
  · have hten : 10≤x := by omega
    have hm : (x+1)%10=x-9 := by omega
    rw [hm] at hmax
    omega

private theorem high_prefix_last (x b a : Nat)
    (hx : x≤18) (hb : b≤1) (ha : a=(x+b)/10)
    (hsmall : 8+a+(x+1)%10≤9) :
    8+a+(x+1)%10=9 ∨ (x=9 ∧ a=0) := by
  by_cases hlow : x≤8
  · have hq : (x+b)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq] at ha
    rw [ha,hm] at hsmall
    left
    rw [ha,hm]
    omega
  · by_cases hn : x=9
    · subst x
      have hab : a≤1 := by omega
      have has : a=0 ∨ a=1 := by omega
      rcases has with rfl|rfl
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl rfl
    · have hten : 10≤x := by omega
      have hq : (x+b)/10=1 := by omega
      have hm : (x+1)%10=x-9 := by omega
      rw [hq] at ha
      rw [ha,hm] at hsmall
      omega

private theorem low_predecessor_terminal
    (P S : List Nat) (p : Nat) (hP : bounded P) (hp : p≤8)
    (hzero : exitCarry P 0=0)
    (he : word P 9 0 p=(6::S)++[18])
    (hlast : (6::S).getLastD 0≤9) :
    (6::S).getLastD 0=9 := by
  have hne : P≠[] := by
    intro hnil
    have hh := congrArg (fun A : List Nat => A.getLastD 0) he
    rw [hnil] at hh
    have hc : 9+p=18 := by
      change 9+p=((6::S)++[18]).getLastD 0 at hh
      simpa only [List.getLastD_concat] using hh
    omega
  have hA : bounded P.dropLast := seventeenDropBound P hP hne
  have hb : exitCarry P.dropLast 0≤1 :=
    exit_bound P.dropLast 0 (by decide) hA
  have hout := exit_last P 0 hne
  rw [hzero] at hout
  have hmax := seventeenShiftedLast P 0 0 9 p hne
  change (word P 9 0 p).getLastD 0=9+P.getLastD 0%10 at hmax
  rw [he,List.getLastD_concat] at hmax
  obtain ⟨hx,hb0⟩ := zero_last_nine (P.getLastD 0)
    (exitCarry P.dropLast 0) hb hout.symm hmax
  have hsplit : P=P.dropLast++[9] := by
    simpa only [hx] using opening_split_last P hne
  have hfactor0 := word_append P.dropLast 9 9 0 p
  rw [hb0] at hfactor0
  change word (P.dropLast++[9]) 9 0 p=word P.dropLast 9 0 p++[18] at hfactor0
  have hfactor : word P 9 0 p=word P.dropLast 9 0 p++[18] :=
    (congrArg (fun A : List Nat => word A 9 0 p) hsplit).trans hfactor0
  have hz : word P.dropLast 9 0 p=6::S :=
    List.append_cancel_right (hfactor.symm.trans he)
  have hAne : P.dropLast≠[] := by
    intro hnil
    have hh := congrArg (fun A : List Nat => A.headD 0) hz
    rw [hnil] at hh
    have hc : 9+p=6 := by simpa [word,digits] using hh
    omega
  have hh := seventeenShiftedLast P.dropLast 0 0 9 p hAne
  change (word P.dropLast 9 0 p).getLastD 0=
    9+P.dropLast.getLastD 0%10 at hh
  rw [hz] at hh
  omega

private theorem high_predecessor_terminal
    (P S : List Nat) (p : Nat) (hP : bounded P) (hZ : bounded (6::S))
    (hone : exitCarry P 0=1)
    (he : word P 9 1 p=(6::S)++[18])
    (hlast : (6::S).getLastD 0≤9) :
    (6::S).getLastD 0=9 ∨
      ((6::S).getLastD 0=8 ∧ exitCarry (6::S).dropLast 1=1) := by
  have hne : P≠[] := by
    intro hnil
    rw [hnil] at hone
    change 0=1 at hone
    omega
  have hx : P.getLastD 0≤18 := seventeenLastBound P hP hne
  have hA : bounded P.dropLast := seventeenDropBound P hP hne
  have ha : exitCarry P.dropLast 0≤1 :=
    exit_bound P.dropLast 0 (by decide) hA
  have hout := exit_last P 0 hne
  rw [hone] at hout
  have hmax := seventeenShiftedLast P 0 1 9 p hne
  change (word P 9 1 p).getLastD 0=9+(P.getLastD 0+1)%10 at hmax
  rw [he,List.getLastD_concat] at hmax
  have hx18 := one_last_eighteen (P.getLastD 0)
    (exitCarry P.dropLast 0) hx ha hout.symm hmax
  have hsplit : P=P.dropLast++[18] := by
    simpa only [hx18] using opening_split_last P hne
  have hm : (18+exitCarry P.dropLast 0)%10=8+exitCarry P.dropLast 0 := by
    omega
  have hfactor0 := word_append P.dropLast 18 9 1 p
  rw [hm] at hfactor0
  change word (P.dropLast++[18]) 9 1 p=
    word P.dropLast (8+exitCarry P.dropLast 0) 1 p++[18] at hfactor0
  have hfactor : word P 9 1 p=
      word P.dropLast (8+exitCarry P.dropLast 0) 1 p++[18] :=
    (congrArg (fun A : List Nat => word A 9 1 p) hsplit).trans hfactor0
  have hz : word P.dropLast (8+exitCarry P.dropLast 0) 1 p=6::S :=
    List.append_cancel_right (hfactor.symm.trans he)
  have hAne : P.dropLast≠[] := by
    intro hnil
    have hh := congrArg (fun A : List Nat => A.headD 0) hz
    rw [hnil] at hh
    have hc : 8+p=6 := by simpa [word,digits,exitCarry] using hh
    omega
  have hbA : P.dropLast.getLastD 0≤18 :=
    seventeenLastBound P.dropLast hA hAne
  have hX : bounded P.dropLast.dropLast :=
    seventeenDropBound P.dropLast hA hAne
  have hb : exitCarry P.dropLast.dropLast 0≤1 :=
    exit_bound _ 0 (by decide) hX
  have haeq := exit_last P.dropLast 0 hAne
  have hwordlast := seventeenShiftedLast P.dropLast 0 1
    (8+exitCarry P.dropLast 0) p hAne
  change (word P.dropLast (8+exitCarry P.dropLast 0) 1 p).getLastD 0=
    8+exitCarry P.dropLast 0+(P.dropLast.getLastD 0+1)%10 at hwordlast
  rw [hz] at hwordlast
  have hsmall : 8+exitCarry P.dropLast 0+(P.dropLast.getLastD 0+1)%10≤9 := by
    rw [←hwordlast]
    exact hlast
  have hc := high_prefix_last (P.dropLast.getLastD 0)
    (exitCarry P.dropLast.dropLast 0) (exitCarry P.dropLast 0)
    hbA hb haeq hsmall
  rcases hc with hc|⟨hx9,ha0⟩
  · exact Or.inl (hwordlast.trans hc)
  · have hb0 : exitCarry P.dropLast.dropLast 0=0 := by
      rw [ha0,hx9] at haeq
      omega
    have hAsplit : P.dropLast=P.dropLast.dropLast++[9] := by
      simpa only [hx9] using opening_split_last P.dropLast hAne
    have hf0 := word_append P.dropLast.dropLast 9 8 1 p
    rw [hb0] at hf0
    change word (P.dropLast.dropLast++[9]) 8 1 p=
      ShiftedNinePrefix.word P.dropLast.dropLast p++[8] at hf0
    have htr := congrArg (fun A : List Nat => word A 8 1 p) hAsplit
    have hf : word P.dropLast (8+exitCarry P.dropLast 0) 1 p=
        ShiftedNinePrefix.word P.dropLast.dropLast p++[8] := by
      rw [ha0]
      exact htr.trans hf0
    have hZfactor : 6::S=ShiftedNinePrefix.word P.dropLast.dropLast p++[8] :=
      hz.symm.trans hf
    have hW : bounded (ShiftedNinePrefix.word P.dropLast.dropLast p) := by
      intro y hy
      apply hZ y
      rw [hZfactor]
      exact List.mem_append_left _ hy
    have hWexit := ShiftedNinePrefix.source_zero_target_one
      P.dropLast.dropLast p hX hb0 hW
    have hZlast : (6::S).getLastD 0=8 := by
      rw [hZfactor,List.getLastD_concat]
    have hZdrop : (6::S).dropLast=ShiftedNinePrefix.word P.dropLast.dropLast p := by
      rw [hZfactor]
      simp only [List.dropLast_append_cons,List.dropLast_single,List.append_nil]
    exact Or.inr ⟨hZlast,by rw [hZdrop]; exact hWexit⟩

/-- Each branch uses its true reverse inlet. In particular, the low-scan
zero branch is not passed to the high-inlet-one positive invariant. -/
theorem closing_seventeen_prefix_terminal
    (P S : List Nat) (p : Nat) (hP : bounded P) (hS : bounded S) (hp : p≤8)
    (hSzero : exitCarry S 0=0)
    (hports :
      (exitCarry P 0=0 ∧ word P 9 0 p=(6::S)++[18]) ∨
      (exitCarry P 0=1 ∧ word P 9 1 p=(6::S)++[18])) :
    S≠[] ∧ ((aligned S 0 1).getLastD 0=9 ∨
      (aligned S 0 1).getLastD 0=18) := by
  have hZ : bounded (6::S) := by
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl|hy
    · decide
    · exact hS y hy
  have hZzero : exitCarry (6::S) 1=0 := by
    change exitCarry S 0=0
    exact hSzero
  have hZne : (6::S : List Nat)≠[] := by simp
  have hZe := exit_last (6::S) 1 hZne
  rw [hZzero] at hZe
  have hZlast : (6::S).getLastD 0≤9 := by omega
  have hterminal : (6::S).getLastD 0=9 ∨
      ((6::S).getLastD 0=8 ∧ exitCarry (6::S).dropLast 1=1) := by
    rcases hports with ⟨hp0,he⟩|⟨hp1,he⟩
    · exact Or.inl (low_predecessor_terminal P S p hP hp hp0 he hZlast)
    · exact high_predecessor_terminal P S p hP hZ hp1 he hZlast
  have hSne : S≠[] := by
    intro hnil
    rw [hnil] at hterminal
    change (6=9) ∨ (6=8 ∧ (1 : Nat)=1) at hterminal
    omega
  have hcat : (6::S)=(6::S.dropLast)++[S.getLastD 0] :=
    congrArg (List.cons 6) (opening_split_last S hSne)
  have hlast : (6::S).getLastD 0=S.getLastD 0 := by
    rw [hcat,List.getLastD_concat]
  have hdrop : (6::S).dropLast=6::S.dropLast := by
    rw [hcat]
    simp only [List.dropLast_append_cons,List.dropLast_single,List.append_nil]
  have hb : exitCarry S.dropLast 0≤1 :=
    exit_bound S.dropLast 0 (by decide) (seventeenDropBound S hS hSne)
  have hq := exit_last S 0 hSne
  rw [hSzero] at hq
  have hal := seventeenAlignedLast S 0 1 hSne
  refine ⟨hSne,?_⟩
  rw [hlast] at hterminal
  rcases hterminal with h9|⟨h8,hpre⟩
  · have hb0 : exitCarry S.dropLast 0=0 := by
      rw [h9] at hq
      omega
    rw [h9,hb0] at hal
    change (aligned S 0 1).getLastD 0=9 at hal
    exact Or.inl hal
  · rw [hdrop] at hpre
    change exitCarry S.dropLast 0=1 at hpre
    rw [h8,hpre] at hal
    change (aligned S 0 1).getLastD 0=18 at hal
    exact Or.inr hal

#print axioms closing_seventeen_prefix_terminal
end UniformCapLeftTailDynamics.ClosingSixSeventeen
