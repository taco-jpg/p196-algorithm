import P196.NeutralNineCap.EightBulkClosingPairArithmetic
import P196.NeutralNineCap.EightBulkTail
import P196.NeutralNineCap.EightBulkWidth
import P196.NeutralNineCap.Root114Gate

/-! The original final two physical edges of a positive304*k return.
The rows at304*k-2 and304*k-1 remain independent actual rows. Their shared
middle suffix keeps its actual prefix carry. No R302 or R303 substitution
is made for k larger than1. -/
namespace NeutralNineCap.EightBulkClosingPair
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem four_suffix (X : List Nat) (hlen : 4≤X.length) :
    ∃ P a b c d, X=P++[a,b,c,d] := by
  rcases List.eq_nil_or_concat X with hz|⟨X1,d,h1⟩
  · simp only [hz,List.length_nil] at hlen
    omega
  · rw [List.concat_eq_append] at h1
    have hl1 : 3≤X1.length := by
      have hh := congrArg List.length h1
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    rcases List.eq_nil_or_concat X1 with hz|⟨X2,c,h2⟩
    · simp only [hz,List.length_nil] at hl1
      omega
    · rw [List.concat_eq_append] at h2
      have hl2 : 2≤X2.length := by
        have hh := congrArg List.length h2
        simp only [List.length_append,List.length_cons,List.length_nil] at hh
        omega
      rcases List.eq_nil_or_concat X2 with hz|⟨X3,b,h3⟩
      · simp only [hz,List.length_nil] at hl2
        omega
      · rw [List.concat_eq_append] at h3
        have hl3 : 1≤X3.length := by
          have hh := congrArg List.length h3
          simp only [List.length_append,List.length_cons,List.length_nil] at hh
          omega
        rcases List.eq_nil_or_concat X3 with hz|⟨P,a,h4⟩
        · simp only [hz,List.length_nil] at hl3
          omega
        · rw [List.concat_eq_append] at h4
          refine ⟨P,a,b,c,d,?_⟩
          simp only [h1,h2,h3,h4,List.append_assoc,List.singleton_append,
            List.cons_append,List.nil_append]

private theorem four_suffix_eq (P Q : List Nat) (a b c d x y z w : Nat)
    (h : P++[a,b,c,d]=Q++[x,y,z,w]) : [a,b,c,d]=[x,y,z,w] := by
  have hh := congrArg List.reverse h
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.append_assoc,List.cons_append,List.nil_append,List.singleton_append] at hh
  obtain ⟨hd,hh⟩ := List.cons.inj hh
  obtain ⟨hc,hh⟩ := List.cons.inj hh
  obtain ⟨hb,hh⟩ := List.cons.inj hh
  obtain ⟨ha,_⟩ := List.cons.inj hh
  simp only [ha,hb,hc,hd]

private theorem actual_suffix_pair
    (X Y Z P0 : List Nat) (l m j crop x y z : Nat)
    (hlen : 4≤X.length)
    (he : window X l 1 [exitCarry X l] [j] []=Y++[2])
    (ho : window Y m 0 [2+exitCarry Y m] [] [2]=[crop]++Z)
    (hz : Z=P0++[x,y,z,4]) :
    ∃ P W a b c d A B C,
      X=P++[a,b,c,d] ∧ Y=W++[A,B,C] ∧
      evenTail [a,b,c,d] (exitCarry P l) 1 0=[A,B,C,2] ∧
      oddTail [A,B,C] (exitCarry W m) 2=[x,y,z,4] := by
  obtain ⟨P,a,b,c,d,hX⟩ := four_suffix X hlen
  obtain ⟨W,hw⟩ := even_window_split P [b,c,d] a l 1 0 j
  have heX : window (P++[a,b,c,d]) l 1
      [0+exitCarry (P++[a,b,c,d]) l] [j] []=Y++[2] := by
    simpa only [hX,Nat.zero_add] using he
  let A := (b+(a+exitCarry P l)/10)%10+
    (a+(b+(c+(d+1)/10)/10)/10)%10
  let B := (c+(b+(a+exitCarry P l)/10)/10)%10+
    (b+(c+(d+1)/10)/10)%10
  let C := (d+(c+(b+(a+exitCarry P l)/10)/10)/10)%10+
    (c+(d+1)/10)%10
  let E := (d+(c+(b+(a+exitCarry P l)/10)/10)/10)/10+(d+1)%10
  have hform : evenTail [a,b,c,d] (exitCarry P l) 1 0=[A,B,C,E] :=
    even_four_formula a b c d (exitCarry P l)
  have hlast : (W++[A,B,C])++[E]=Y++[2] := by
    simpa only [hform,List.append_assoc,List.cons_append,List.nil_append]
      using hw.symm.trans heX
  have hE : E=2 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hlast
    simpa only [List.getLastD_concat] using hh
  rw [hE] at hlast
  have hY : Y=W++[A,B,C] := (List.append_cancel_right hlast).symm
  obtain ⟨U,hwO⟩ := odd_window_split W [A,B,C] m 2
  have hoY : window (W++[A,B,C]) m 0
      [2+exitCarry (W++[A,B,C]) m] [] [2]=[crop]++Z := by
    simpa only [hY] using ho
  have hraw : U++oddTail [A,B,C] (exitCarry W m) 2=[crop]++Z :=
    hwO.symm.trans hoY
  have hotail : oddTail [A,B,C] (exitCarry W m) 2=[x,y,z,4] := by
    rw [odd_three_formula]
    apply four_suffix_eq U ([crop]++P0)
    simpa only [odd_three_formula,hz,List.append_assoc] using hraw
  refine ⟨P,W,a,b,c,d,A,B,C,hX,hY,?_,hotail⟩
  simpa only [hE] using hform

/-- Both complete windows retain the synthetic left pad and discarded crop.
The middle prefix carry comes from the same actual middle row. -/
theorem closing_windows_fourth_options
    (X Y Z P0 : List Nat) (l m j crop x : Nat)
    (hXb : bounded X) (hYb : bounded Y) (hl : l≤1) (hm : m≤1)
    (hlen : 4≤X.length)
    (he : window X l 1 [exitCarry X l] [j] []=Y++[2])
    (ho : window Y m 0 [2+exitCarry Y m] [] [2]=[crop]++Z)
    (hz : Z=P0++[x,1,1,4]) : x=0 ∨ x=1 ∨ x=2 := by
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    actual_suffix_pair X Y Z P0 l m j crop x 1 1 hlen he ho hz
  have ha : a≤18 := hXb a (by rw [hX]; simp)
  have hb : b≤18 := hXb b (by rw [hX]; simp)
  have hc : c≤18 := hXb c (by rw [hX]; simp)
  have hd : d≤18 := hXb d (by rw [hX]; simp)
  have hA : A≤18 := hYb A (by rw [hY]; simp)
  have hB : B≤18 := hYb B (by rw [hY]; simp)
  have hC : C≤18 := hYb C (by rw [hY]; simp)
  have hP : exitCarry P l≤1 :=
    exit_bound P l hl (fun t ht => hXb t (by rw [hX]; exact List.mem_append_left _ ht))
  have hW : exitCarry W m≤1 :=
    exit_bound W m hm (fun t ht => hYb t (by rw [hY]; exact List.mem_append_left _ ht))
  exact closing_one_one_fourth_options a b c d (exitCarry P l)
    A B C (exitCarry W m) x ha hb hc hd hP hA hB hC hW heT hoT

/-- The same complete closing pair bounds the coefficient before
penultimate10, without an independent choice of middle carry. -/
theorem closing_windows_ten_third_ge_six
    (X Y Z P0 : List Nat) (l m j crop x y : Nat)
    (hXb : bounded X) (hYb : bounded Y) (hl : l≤1) (hm : m≤1)
    (hlen : 4≤X.length)
    (he : window X l 1 [exitCarry X l] [j] []=Y++[2])
    (ho : window Y m 0 [2+exitCarry Y m] [] [2]=[crop]++Z)
    (hz : Z=P0++[x,y,10,4]) : 6≤y := by
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    actual_suffix_pair X Y Z P0 l m j crop x y 10 hlen he ho hz
  have ha : a≤18 := hXb a (by rw [hX]; simp)
  have hb : b≤18 := hXb b (by rw [hX]; simp)
  have hc : c≤18 := hXb c (by rw [hX]; simp)
  have hd : d≤18 := hXb d (by rw [hX]; simp)
  have hA : A≤18 := hYb A (by rw [hY]; simp)
  have hB : B≤18 := hYb B (by rw [hY]; simp)
  have hC : C≤18 := hYb C (by rw [hY]; simp)
  have hP : exitCarry P l≤1 :=
    exit_bound P l hl (fun t ht => hXb t (by rw [hX]; exact List.mem_append_left _ ht))
  have hW : exitCarry W m≤1 :=
    exit_bound W m hm (fun t ht => hYb t (by rw [hY]; exact List.mem_append_left _ ht))
  exact closing_ten_third_ge_six a b c d (exitCarry P l)
    A B C (exitCarry W m) x y ha hb hc hd hP hA hB hC hW heT hoT

private def preclosingFrame : PeriodicCapGluing.CapFrame :=
  ⟨1,1,0,[0],[highA 302],[],true,true,[1],[highA 302],[],true,true,[],[2]⟩

private def closingFrame : PeriodicCapGluing.CapFrame :=
  ⟨0,0,1,[2],[],[2],true,true,[3],[],[2],true,true,[9],[]⟩

private theorem actual_closing_windows
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    let X := word (304*k-2)++R (304*k-2)
    let Y := word (304*k-1)++R (304*k-1)
    bounded X ∧ bounded Y ∧ 4≤X.length ∧
      window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] ∧
      window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) := by
  let u := 304*k-2
  let v := 304*k-1
  let X := word u++R u
  let Y := word v++R v
  change bounded X ∧ bounded Y ∧ 4≤X.length ∧
    window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] ∧
    window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0)
  have hu : u<304*k := by dsimp only [u]; omega
  have hv : v<304*k := by dsimp only [v]; omega
  have huv : u+1=v := by dsimp only [u,v]; omega
  have hvend : v+1=304*k := by dsimp only [v]; omega
  have humod : u%304=302 := by dsimp only [u]; omega
  have hvmod : v%304=303 := by dsimp only [v]; omega
  have huf : rightFrameAt u=preclosingFrame :=
    (existingEightTailFrameCongr u 302 (by omega)).trans rfl
  have hvf : rightFrameAt v=closingFrame :=
    (existingEightTailFrameCongr v 303 (by omega)).trans rfl
  have hurn : (u+1)%(304*k)=v := by rw [huv,Nat.mod_eq_of_lt hv]
  have hvrn : (v+1)%(304*k)=0 := by rw [hvend,Nat.mod_self]
  have hvnext : EightBulkRotation.next v=0 := by
    unfold EightBulkRotation.next
    omega
  have he : Accept preclosingFrame X Y := by
    have hs := h u hu
    simpa only [huf,hurn,existingEightTailWordNext,huv,Nat.mod_eq_of_lt hv] using hs
  have ho : Accept closingFrame Y (word 0++R 0) := by
    have hs := h v hv
    simpa only [hvf,hvrn,hvnext] using hs
  have hbulk : (word u).length=8 := by
    simpa only [EightBulkCuts.wordAt_time,EightBulkCuts.cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using EightBulkWidth.wordAt_length 0 u
  have hlen : 4≤X.length := by
    dsimp only [X]
    simp only [List.length_append,hbulk]
    omega
  have helow := exit_bound X 1 (by decide) he.1
  have holow := exit_bound Y 0 (by decide) ho.1
  have he01 : exitCarry X 1=0 ∨ exitCarry X 1=1 := by omega
  have ho01 : exitCarry Y 0=0 ∨ exitCarry Y 0=1 := by omega
  refine ⟨he.1,ho.1,hlen,?_,?_⟩
  · rcases he01 with hh|hh
    all_goals simpa [frameWindow,preclosingFrame,hh] using he.2.2.1
  · rcases ho01 with hh|hh
    all_goals simpa [frameWindow,closingFrame,hh] using ho.2.2.1

/-- The genuine final74/75 frames force the fourth root coefficient into
0,1,2. Every cap row belongs to the original full304*k return. -/
theorem returning_full_closing_fourth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat)
    (hroot : word 0++R 0=P++[x,1,1,4]) : x=0 ∨ x=1 ∨ x=2 := by
  obtain ⟨hX,hY,hlen,he,ho⟩ := actual_closing_windows k R hk h
  exact closing_windows_fourth_options
    (word (304*k-2)++R (304*k-2)) (word (304*k-1)++R (304*k-1))
    (word 0++R 0) P 1 0 (highA 302) 9 x hX hY (by decide) (by decide)
    hlen he ho hroot

/-- Intersect the closing pair with the existing seven-edge root alphabet. -/
theorem returning_full_closing_fourth_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat)
    (hroot : word 0++R 0=P++[x,1,1,4]) : x=0 := by
  have hc := returning_full_closing_fourth_options k R hk h P x hroot
  have hf := Root114Gate.returning_eight_full_root_options k R hk h P x hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
  omega

theorem returning_cap_closing_fourth_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : R 0=P++[x,1,1,4]) : x=0 := by
  apply returning_full_closing_fourth_zero k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

/-- For penultimate10, the true closing pair forces the coefficient
immediately before10 to be at least6. -/
theorem returning_full_ten_third_ge_six
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x y : Nat)
    (hroot : word 0++R 0=P++[x,y,10,4]) : 6≤y := by
  obtain ⟨hX,hY,hlen,he,ho⟩ := actual_closing_windows k R hk h
  exact closing_windows_ten_third_ge_six
    (word (304*k-2)++R (304*k-2)) (word (304*k-1)++R (304*k-1))
    (word 0++R 0) P 1 0 (highA 302) 9 x y hX hY (by decide) (by decide)
    hlen he ho hroot

#print axioms closing_windows_fourth_options
#print axioms closing_windows_ten_third_ge_six
#print axioms returning_full_closing_fourth_options
#print axioms returning_full_closing_fourth_zero
#print axioms returning_cap_closing_fourth_zero
#print axioms returning_full_ten_third_ge_six
end NeutralNineCap.EightBulkClosingPair
