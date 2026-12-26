import P196.NeutralNineCap.EightBulkPhaseThreeEighteenTenCarryZero
import P196.NeutralNineCap.EightBulkAlignedZeroNineWindowCarry

/-! The same actual phase5 reset eliminates the5 and14 predecessors
of the genuine thirteen opening prefix. Both aligned zero carries and
the high-one reverse inlet are preserved. -/
namespace NeutralNineCap.EightBulkThirteenZeroOpeningNext
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_last (U : List Nat) (a : Nat) :
    aligned (U++[a]) 0 1=
      aligned U 0 ((a+1)/10)++[(a+exitCarry U 0)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem zero_pair_options (b e g : Nat) (hb : 3≤b)
    (hfirst : (b+e)/10=0)
    (hsecond : ((b+e)%10+(b+1)%10+g)/10=0) :
    b=3 ∨ (b=4 ∧ e=0 ∧ g=0) ∨ (b=9 ∧ e=0 ∧ g=0) := by
  have hs : b+e<10 := by omega
  have hm : (b+e)%10=b+e := Nat.mod_eq_of_lt hs
  rw [hm] at hsecond
  by_cases hb9 : b=9
  · have he : e=0 := by omega
    simp only [hb9,Nat.reduceAdd,Nat.reduceMod] at hsecond
    exact Or.inr (Or.inr ⟨hb9,he,by omega⟩)
  · have hbs : b+1<10 := by omega
    rw [Nat.mod_eq_of_lt hbs] at hsecond
    omega

private theorem predecessor_options (a d e g : Nat) (ha : a≤18) (hd : d≤1)
    (hfirst : (3+(a+d)/10+(a+1)%10+e)/10=0)
    (hsecond :
      ((3+(a+d)/10+(a+1)%10+e)%10+
        (3+(a+d)/10+(a+1)%10+1)%10+g)/10=0) :
    a=0 ∨ a=5 ∨ a=9 ∨ a=14 := by
  have hp := zero_pair_options (3+(a+d)/10+(a+1)%10) e g
    (by omega) hfirst hsecond
  by_cases ha9 : a=9
  · exact Or.inr (Or.inr (Or.inl ha9))
  · by_cases has : a<9
    · have hf : (a+d)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      rw [hf,hm] at hp
      omega
    · have ha10 : 10≤a := by omega
      have hf : (a+d)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      rw [hf,hm] at hp
      omega

private theorem five_fourteen_last (a d : Nat)
    (ha : a=5 ∨ a=14) (hd : d≤1) :
    3+(a+d)/10+(a+1)%10=9 := by
  rcases ha with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem nine_pair_zero (e g : Nat)
    (hfirst : (9+e)/10=0)
    (hsecond : ((9+e)%10+(9+1)%10+g)/10=0) :
    e=0 ∧ g=0 := by
  have he : e=0 := by omega
  simp only [he,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hsecond
  exact ⟨he,by omega⟩

theorem thirteen_zero_opening_next
    (X : Nat → List Nat) (C J : Nat → Nat) (hOpen : OpeningWindows X C J)
    (hC3 : C 3=0) (Q T W Y N Q5 : List Nat) (a : Nat)
    (hQ : bounded Q) (hQsplit : Q=T++[a])
    (hWindow : W=window Q 1 1 [3+exitCarry Q 1] [9] [])
    (hWzero : exitCarry W 0=0)
    (hAligned : Y=aligned W 0 1) (hYzero : exitCarry Y 1=0)
    (hNwindow : N=window Y 1 0 [9] [9] [])
    (hrow3 : X 3=N++[10,1,1,9,14,10,5,2,5,5])
    (hrow5 : X 5=Q5++[4,6,12,18,10,3,6,5,2])
    (hzero5 : exitCarry Q5 (C 5)=0) :
    a=0 ∨ a=9 := by
  have hT : bounded T := fun x hx => hQ x (by
    rw [hQsplit]
    exact List.mem_append_left [a] hx)
  have ha18 : a≤18 := hQ a (by rw [hQsplit]; simp)
  have hd : exitCarry T 1≤1 := exit_bound T 1 (by decide) hT
  let b := 3+(a+exitCarry T 1)/10+(a+1)%10
  let U := window T 1 ((a+1)/10) [(a+exitCarry T 1)%10] [9] []
  have hWsplit : W=U++[b] := by
    rw [hWindow,hQsplit,padded_window_append]
    simp only [exit_append,exitCarry,U,b]
  let L := aligned U 0 ((b+1)/10)
  let y := (b+exitCarry U 0)%10+(b+1)%10
  have hYsplit : Y=L++[y] := by
    rw [hAligned,hWsplit,aligned_last]
  have hfirst : (b+exitCarry U 0)/10=0 := by
    simpa only [hWsplit,exit_append,exitCarry] using hWzero
  have hsecond : (y+exitCarry L 1)/10=0 := by
    simpa only [hYsplit,exit_append,exitCarry] using hYzero
  have hopts := predecessor_options a (exitCarry T 1)
    (exitCarry U 0) (exitCarry L 1) ha18 hd hfirst hsecond
  have hexclude : a=5 ∨ a=14 → False := by
    intro ha
    have hb : b=9 := five_fourteen_last a (exitCarry T 1) ha hd
    have hz := nine_pair_zero (exitCarry U 0) (exitCarry L 1)
      (by simpa only [hb] using hfirst)
      (by simpa only [y,hb] using hsecond)
    have hUzero : exitCarry U 0=0 := hz.1
    have hLzero : exitCarry L 1=0 := hz.2
    have hLaligned : L=aligned U 0 1 := by
      simp only [L,hb,Nat.reduceAdd,Nat.reduceDiv]
    have hy : y=9 := by
      simp only [y,hb,hUzero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
    let M := window L 1 0 [9] [9] []
    have hNsplit : N=M++[18] := by
      rw [hNwindow,hYsplit,hy,padded_window_append]
      simp only [hLzero,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
    have h3 : X 3=M++[18,10,1,1,9,14,10,5,2,5,5] := by
      simpa only [hNsplit,List.append_assoc,List.cons_append,List.nil_append] using hrow3
    have hMb : bounded M := fun x hx => hOpen.source_bounded 3 (by decide) x (by
      rw [h3]
      exact List.mem_append_left _ hx)
    have hMzero : exitCarry M 0=0 := by
      have hh :=
        EightBulkPhaseThreeEighteenTenCarryZero.phase3_eighteen_ten_carry_zero
          X C J hOpen M Q5 h3 hrow5 hzero5
      simpa only [hC3] using hh.1
    have hMone :=
      EightBulkAlignedZeroNineWindowCarry.aligned_zero_nine_window_exit_one
        U L M 9 hUzero hLaligned hLzero rfl hMb
    omega
  rcases hopts with ha0|ha5|ha9|ha14
  · exact Or.inl ha0
  · exact False.elim (hexclude (Or.inl ha5))
  · exact Or.inr ha9
  · exact False.elim (hexclude (Or.inr ha14))

#print axioms thirteen_zero_opening_next
end NeutralNineCap.EightBulkThirteenZeroOpeningNext
