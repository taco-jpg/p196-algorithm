import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows

/-! The SAME phase63 tail [15,9] with reflected following outlet0 has
positive reflected outlet on its own aligned remaining word. Complete
64/66/68/70 maps force the actual prefixes and retain their own carries.
No backward F6/K8 premise, shifted Returning trace, or branch exclusion
is introduced. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixtyThreeEightFutureRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyThreeFifteenNineImage

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : ∃ T, W=n::T := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x T =>
    simp only [List.headD_cons] at hh
    exact ⟨T,by simpa only [hh]⟩

private theorem two_cells (W : List Nat) (h : 2≤W.length) :
    ∃ x y T, W=x::y::T := by
  cases W with
  | nil => simp only [List.length_nil] at h; omega
  | cons x T =>
    cases T with
    | nil => simp only [List.length_cons,List.length_nil] at h; omega
    | cons y T => exact ⟨x,y,T,rfl⟩

private theorem scan_length_eq (X Y : List Nat) (l h i j p t a : Nat)
    (hm : paddedScan (aligned X l h) i j p t=Y++[a]) :
    Y.length=X.length := by
  have hh := congrArg List.length hm
  rw [padded_scan_length,aligned_length] at hh
  simp only [List.length_append,List.length_cons,List.length_nil] at hh
  omega

private theorem length_two (n m : Nat) (h : n=m+1+1) : 2≤n := by omega
private theorem bit_cases (s : Nat) (hs : s≤1) : s=0 ∨ s=1 := by omega
private theorem nine_zero (s : Nat) (hs : s≤1) (h : (9+s)/10=0) : s=0 := by omega

private theorem cell64 (s : Nat) (hs : s≤1) :
    (9+s)/10=s ∧ (10+s)/10=1 ∧ (10+s)%10=s := by omega

private theorem cell66 (s t k : Nat) (hs : s≤1) (ht : t≤1) (hk : k≤1) :
    (s+t)/10=0 ∧ (s+1)%10+(s+t)%10=1+2*s+t ∧
    (s+1)/10=0 ∧ (1+2*s+t+k)/10=0 ∧
    (1+2*s+t)/10=0 ∧ (1+2*s+t)%10+1=2+2*s+t ∧
    (1+2*s+t+k)%10=1+2*s+t+k := by omega

private theorem cell68 (s t u : Nat) (hs : s≤1) (ht : t≤1) (hu : u≤1) :
    (2+2*s+t+u)/10=0 ∧
    (2+2*s+t)%10+(2+2*s+t+u)%10=4+4*s+2*t+u ∧
    (2+2*s+t)/10=0 := by omega

private theorem carry68 (s t u q : Nat)
    (hs : s≤1) (ht : t≤1) (hu : u≤1) (hq : q≤1) :
    (4+4*s+2*t+u+q)/10≤1 := by omega

private theorem outer68 (k : Nat) (hk : k≤1) :
    (13+k)/10=1 ∧ (13+k)%10=3+k := by omega

private theorem rows68 (s t u q c : Nat)
    (hs : s≤1) (ht : t≤1) (hu : u≤1) (hq : q≤1) (hc : c≤1)
    (hp : (((4+4*s+2*t+u+1)%10+3+
      (4+4*s+2*t+u+q)/10)+c)/10=1) :
    9≤(4+4*s+2*t+u+1)%10+3+(4+4*s+2*t+u+q)/10 ∧
    (4+4*s+2*t+u+1)%10+3+(4+4*s+2*t+u+q)/10≤12 ∧
    ((4+4*s+2*t+u+1)%10+3+(4+4*s+2*t+u+q)/10=12 →
      s=1 ∧ t=0 ∧ u=0) := by
  refine ⟨?_,?_,?_⟩
  · rcases bit_cases s hs with rfl|rfl <;>
      rcases bit_cases t ht with rfl|rfl <;>
      rcases bit_cases u hu with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      rcases bit_cases c hc with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reduceDiv] at hp ⊢ <;>
      omega
  · rcases bit_cases s hs with rfl|rfl <;>
      rcases bit_cases t ht with rfl|rfl <;>
      rcases bit_cases u hu with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      rcases bit_cases c hc with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reduceDiv] at hp ⊢ <;>
      omega
  · intro h12
    rcases bit_cases s hs with rfl|rfl <;>
      rcases bit_cases t ht with rfl|rfl <;>
      rcases bit_cases u hu with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      rcases bit_cases c hc with rfl|rfl <;>
      refine ⟨?_,?_,?_⟩ <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reduceDiv] at hp h12 ⊢ <;>
      omega

private theorem cell70 (w c k : Nat)
    (hw0 : 9≤w) (hw1 : w≤12) (hc : c≤1) (hk : k≤1)
    (hp : (w+c)/10=1) :
    (w+1)/10=1 ∧
    (w+1)%10+(w+c)%10≤6 ∧
    (((w+1)%10+(w+c)%10)+k)/10=0 ∧
    ((w+1)%10+(w+c)%10)/10=0 ∧
    (((w+1)%10+(w+c)%10)+k)%10=(w+1)%10+(w+c)%10+k ∧
    ((w+1)%10+(w+c)%10)%10+4=(w+1)%10+(w+c)%10+4 := by
  have hw : w=9 ∨ w=10 ∨ w=11 ∨ w=12 := by omega
  rcases hw with rfl|rfl|rfl|rfl <;>
    rcases bit_cases c hc with rfl|rfl <;>
    rcases bit_cases k hk with rfl|rfl <;>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hp ⊢ <;>
    omega

private theorem twelve_from70 (w c r : Nat)
    (hw0 : 9≤w) (hw1 : w≤12) (hc : c≤1) (hr : r≤1)
    (hp : (w+c)/10=1)
    (hd : (((w+1)%10+(w+c)%10)+4+r)/10=1) : w=12 := by
  have hw : w=9 ∨ w=10 ∨ w=11 ∨ w=12 := by omega
  rcases hw with rfl|rfl|rfl|rfl <;>
    rcases bit_cases c hc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;>
    omega

private theorem eight_mod (q : Nat) (hq : q≤1) : (8+q)%10=8+q := by omega

private theorem add_three (a e : Nat) : a+(3+e)=a+3+e := by omega

private theorem twelve_image (c : Nat) (hc : c≤1) :
    (12+1)%10+(12+c)%10=5+c ∧
    ((12+1)%10+(12+c)%10)+4=9+c := by omega

structure FifteenNinePositiveImageData
    (Q : Nat → List Nat) (R A B Z T U N D : List Nat) : Prop where
  earlier : SixtyThreeEightFutureData Q R A B
  word63_tail : R=15::9::Z
  canonical63_following : Z=R.tail.tail
  bounded63_following : bounded Z
  bounded65_following : bounded T
  bounded67_following : bounded U
  bounded69_following : bounded N
  bounded71_following : bounded D
  reverse63_following : exitCarry Z.reverse 1=0
  image63_following_positive : exitCarry (aligned Z 1 1).reverse 1=1
  word65_tail : A=10::1::T
  reverse65_following : exitCarry T.reverse 1=0
  word67_tail : B=6::4::U
  reverse67_following : exitCarry U.reverse 0=0
  word69 : Q 69=11::12::N
  word71 : Q 71=10::(9+exitCarry N.reverse 1)::D
  residual64_following : paddedScan (aligned Z 1 1) 1 1 0 4=T++[10]
  residual66_following : paddedScan (aligned T 0 1) 0 0
    (3+exitCarry (aligned T 0 1).reverse 0) 2=U++[4]
  residual68_following : paddedScan (aligned U 0 0) 0 0
    (8+exitCarry (aligned U 0 0).reverse 0) 8=N
  residual70_following : paddedScan (aligned N 1 1) 0 1
    (5+exitCarry N.reverse 1+exitCarry (aligned N 1 1).reverse 1) 4=D++[10]

theorem fifteen_nine_positive_image
    (Q : Nat → List Nat) (R A B : List Nat)
    (h : SixtyThreeEightFutureData Q R A B)
    (h15 : R.headD 0=15) (h9 : R.tail.headD 0=9)
    (hTail : exitCarry R.tail.reverse 1=0) :
    ∃ Z T U N D, FifteenNinePositiveImageData Q R A B Z T U N D := by
  have hLater := h.later65_69
  have hNext := h.following65_75.following
  have hFrames := hNext.following
  obtain ⟨Rt,hR0⟩ := head_word R 15 (by decide) h15
  obtain ⟨Z,hRt⟩ := head_word Rt 9 (by decide)
    (by simpa only [hR0,List.tail_cons] using h9)
  have hRword : R=15::9::Z := by simpa only [hRt] using hR0
  have hZ : bounded Z := fun x hx => h.bounded63_tail x
    (by rw [hRword]; exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 9 hx))
  have hZbit := reverse_bit Z 1 hZ (by decide)
  have hZr : exitCarry Z.reverse 1=0 := nine_zero (exitCarry Z.reverse 1) hZbit
    (by simpa only [hRword,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
      using hTail)
  let M := aligned Z 1 1
  have hImage64 : aligned R 0 1=10::9::M := by
    have hRt0 : exitCarry (9::Z).reverse 1=0 := by
      simpa only [hRword,List.tail_cons] using hTail
    rw [hRword,aligned_cons,hRt0,aligned_cons,hZr] <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
  have hM : bounded M := fun x hx => h.bounded63_image x
    (by rw [hImage64]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 9 hx))
  let s := exitCarry M.reverse 1
  have hs : s≤1 := reverse_bit M 1 hM (by decide)
  have hr := cell64 s hs
  have hTailImage64 : exitCarry (9::M).reverse 1=s := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hr.1
  have hReverseImage64 : exitCarry (aligned R 0 1).reverse 1=1 := by
    rw [hImage64,List.reverse_cons,exit_append]
    simpa only [exitCarry,hTailImage64] using hr.2.1
  have hAlen : A.length=Z.length+1+1 := by
    simpa only [hRword,List.length_cons] using
      scan_length_eq R A 0 1 1 1
        (8+exitCarry (aligned R 0 1).reverse 1) 4 10 h.residual64
  obtain ⟨a,a',T,hA0⟩ := two_cells A (length_two A.length Z.length hAlen)
  have hAmap : 10::s::paddedScan M 1 1 ((9+s)%10) 4=A++[10] := by
    have hh := h.residual64
    rw [hReverseImage64,hImage64,padded_scan_cons,padded_scan_cons] at hh
    simpa only [hTailImage64,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.zero_add,hr.2.2,s] using hh
  have hAheads : 10=a ∧ s=a' ∧
      paddedScan M 1 1 ((9+s)%10) 4=T++[10] := by
    have hh := hAmap
    rw [hA0] at hh
    simp only [List.cons_append] at hh
    exact ⟨(List.cons.inj hh).1,
      (List.cons.inj (List.cons.inj hh).2).1,
      (List.cons.inj (List.cons.inj hh).2).2⟩
  have hAword : A=10::s::T := by
    simpa only [← hAheads.1,← hAheads.2.1] using hA0
  have hT : bounded T := fun x hx => hLater.bounded65_tail x
    (by rw [hAword]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem s hx))
  let t := exitCarry T.reverse 1
  have ht : t≤1 := reverse_bit T 1 hT (by decide)
  let J := aligned T 0 1
  have hSmall66 := cell66 s t 0 hs ht (by decide)
  have hAtail : exitCarry (s::T).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hSmall66.1
  have hImage66 : aligned A 1 1=1::(1+2*s+t)::J := by
    rw [hAword,aligned_cons,hAtail,aligned_cons]
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hSmall66.2.1,hSmall66.2.2.1,J,t]
  have hJ : bounded J := fun x hx => hLater.bounded65_image x
    (by rw [hImage66]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem (1+2*s+t) hx))
  let k := exitCarry J.reverse 0
  have hk : k≤1 := reverse_bit J 0 hJ (by decide)
  have ha := cell66 s t k hs ht hk
  have hTailImage66 : exitCarry ((1+2*s+t)::J).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using ha.2.2.2.1
  have hReverseImage66 : exitCarry (aligned A 1 1).reverse 0=0 := by
    rw [hImage66,List.reverse_cons,exit_append]
    simp only [exitCarry,hTailImage66,Nat.reduceAdd,Nat.reduceDiv]
  have hBlen : B.length=T.length+1+1 := by
    simpa only [hAword,List.length_cons] using
      scan_length_eq A B 1 1 0 0
        (5+exitCarry (aligned A 1 1).reverse 0) 2 4 hLater.residual66
  obtain ⟨b,b',U,hB0⟩ := two_cells B (length_two B.length T.length hBlen)
  have hBmap :
      6::(2+2*s+t)::paddedScan J 0 0 (1+2*s+t+k) 2=B++[4] := by
    have hh := hLater.residual66
    rw [hReverseImage66,hImage66,padded_scan_cons,padded_scan_cons] at hh
    simpa only [hTailImage66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      ha.2.2.2.2.1,ha.2.2.2.2.2.1,ha.2.2.2.2.2.2,k] using hh
  have hBheads : 6=b ∧ 2+2*s+t=b' ∧
      paddedScan J 0 0 (1+2*s+t+k) 2=U++[4] := by
    have hh := hBmap
    rw [hB0] at hh
    simp only [List.cons_append] at hh
    exact ⟨(List.cons.inj hh).1,
      (List.cons.inj (List.cons.inj hh).2).1,
      (List.cons.inj (List.cons.inj hh).2).2⟩
  have hBword : B=6::(2+2*s+t)::U := by
    simpa only [← hBheads.1,← hBheads.2.1] using hB0
  have hU : bounded U := fun x hx => hLater.bounded67_tail x
    (by rw [hBword]; exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem (2+2*s+t) hx))
  let u := exitCarry U.reverse 0
  have hu : u≤1 := reverse_bit U 0 hU (by decide)
  let H := aligned U 0 0
  have hb := cell68 s t u hs ht hu
  have hBtail : exitCarry ((2+2*s+t)::U).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hb.1
  have hImage68 : aligned B 1 0=13::(4+4*s+2*t+u)::H := by
    rw [hBword,aligned_cons,hBtail,aligned_cons]
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hb.2.1,hb.2.2,Nat.add_zero,H,u]
  have hH : bounded H := fun x hx => hLater.bounded67_image x
    (by rw [hImage68]; exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem (4+4*s+2*t+u) hx))
  let q := exitCarry H.reverse 0
  have hq : q≤1 := reverse_bit H 0 hH (by decide)
  let g := 4+4*s+2*t+u
  let e := (g+q)/10
  have he : e≤1 := carry68 s t u q hs ht hu hq
  have hOuter68 := outer68 e he
  have hTailImage68 : exitCarry (g::H).reverse 0=e := by
    simp only [List.reverse_cons,exit_append,exitCarry,e,q]
  have hReverseImage68 : exitCarry (aligned B 1 0).reverse 0=1 := by
    rw [hImage68,List.reverse_cons,exit_append]
    simpa only [exitCarry,hTailImage68,g] using hOuter68.1
  let w := (g+1)%10+3+e
  let N := paddedScan H ((g+1)/10) 0 ((g+q)%10) 8
  have h69word : Q 69=11::w::N := by
    have hh := hLater.residual68
    rw [hReverseImage68,hImage68,padded_scan_cons,padded_scan_cons] at hh
    simpa only [hTailImage68,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hOuter68.2,add_three ((g+1)%10) e,g,w,N,q] using hh.symm
  have hN : bounded N := fun x hx => hFrames.bounded69 x
    (by rw [h69word]; exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem w hx))
  have h69head : (Q 69).headD 0=11 := by simp only [h69word,List.headD_cons]
  have hRows69 : exitCarry (Q 69).tail.reverse 1=1 ∧ (Q 71).headD 0=10 := by
    rcases hNext.rows69 with h11|h12|h16|h17
    · exact h11.2
    · exact False.elim ((by decide : ¬((12:Nat)=11)) (h12.1.symm.trans h69head))
    · exact False.elim ((by decide : ¬((16:Nat)=11)) (h16.1.symm.trans h69head))
    · exact False.elim ((by decide : ¬((17:Nat)=11)) (h17.1.symm.trans h69head))
  have h71tail : exitCarry (Q 71).tail.reverse 1=1 := by
    rcases hNext.rows71 with h10|h15|h12|h17
    · exact h10.2.1
    · exact False.elim ((by decide : ¬((15:Nat)=10)) (h15.1.symm.trans hRows69.2))
    · exact False.elim ((by decide : ¬((12:Nat)=10)) (h12.1.symm.trans hRows69.2))
    · exact False.elim ((by decide : ¬((17:Nat)=10)) (h17.1.symm.trans hRows69.2))
  let c := exitCarry N.reverse 1
  have hc : c≤1 := reverse_bit N 1 hN (by decide)
  have hWport : (w+c)/10=1 := by
    simpa only [h69word,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using
      hRows69.1
  have hwRows := rows68 s t u q c hs ht hu hq hc
    (by simpa only [w,e,g] using hWport)
  have hw0 : 9≤w := hwRows.1
  have hw1 : w≤12 := hwRows.2.1
  let I70 := aligned N 1 1
  let g70 := (w+1)%10+(w+c)%10
  have hPre70 := cell70 w c 0 hw0 hw1 hc (by decide) hWport
  have hSourceTail69 : exitCarry (w::N).reverse 1=1 := by
    simpa only [h69word,List.tail_cons] using hRows69.1
  have hImage70 : Q 70=4::g70::I70 := by
    rw [hFrames.full69,h69word,aligned_cons,hSourceTail69,aligned_cons]
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hPre70.1,I70,g70,c]
  have hI70 : bounded I70 := fun x hx => hFrames.bounded70 x
    (by rw [hImage70]; exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem g70 hx))
  let k70 := exitCarry I70.reverse 1
  have hk70 : k70≤1 := reverse_bit I70 1 hI70 (by decide)
  have h70 := cell70 w c k70 hw0 hw1 hc hk70 hWport
  have hTailImage70 : exitCarry (g70::I70).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,g70] using h70.2.2.1
  have hReverse70 : exitCarry (Q 70).reverse 1=0 := by
    rw [hImage70,List.reverse_cons,exit_append]
    simp only [exitCarry,hTailImage70,Nat.reduceAdd,Nat.reduceDiv]
  have hFull70 : paddedScan (aligned (Q 69) 1 1) 1 1
      (5+exitCarry (aligned (Q 69) 1 1).reverse 1) 4=(Q 71)++[10] := by
    simpa only [hFrames.full69] using hFrames.full70
  have h71len : (Q 71).length=N.length+1+1 := by
    simpa only [h69word,List.length_cons] using
      scan_length_eq (Q 69) (Q 71) 1 1 1 1
        (5+exitCarry (aligned (Q 69) 1 1).reverse 1) 4 10 hFull70
  obtain ⟨d,d',D,h710⟩ := two_cells (Q 71) (length_two (Q 71).length N.length h71len)
  have h71map :
      10::(g70+4)::paddedScan I70 0 1 (g70+k70) 4=(Q 71)++[10] := by
    have hh := hFrames.full70
    rw [hReverse70,hImage70,padded_scan_cons,padded_scan_cons] at hh
    simpa only [hTailImage70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      h70.2.2.2.1,h70.2.2.2.2.1,h70.2.2.2.2.2,g70,k70] using hh
  have hDheads : 10=d ∧ g70+4=d' ∧
      paddedScan I70 0 1 (g70+k70) 4=D++[10] := by
    have hh := h71map
    rw [h710] at hh
    simp only [List.cons_append] at hh
    exact ⟨(List.cons.inj hh).1,
      (List.cons.inj (List.cons.inj hh).2).1,
      (List.cons.inj (List.cons.inj hh).2).2⟩
  have h71word : Q 71=10::(g70+4)::D := by
    simpa only [← hDheads.1,← hDheads.2.1] using h710
  have hD : bounded D := fun x hx => hFrames.bounded71 x
    (by rw [h71word]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem (g70+4) hx))
  let r := exitCarry D.reverse 1
  have hrD : r≤1 := reverse_bit D 1 hD (by decide)
  have hDport : (g70+4+r)/10=1 := by
    simpa only [h71word,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using
      h71tail
  have hW12 : w=12 := twelve_from70 w c r hw0 hw1 hc hrD hWport
    (by simpa only [g70] using hDport)
  have hSelected : s=1 ∧ t=0 ∧ u=0 := hwRows.2.2 hW12
  have hG70 : g70=5+c := by
    simpa only [g70,hW12] using (twelve_image c hc).1
  have hG70out : g70+4=9+c := by
    simpa only [g70,hW12] using (twelve_image c hc).2
  have h8q : (8+q)%10=8+q := eight_mod q hq
  refine ⟨Z,T,U,N,D,{
    earlier := h
    word63_tail := hRword
    canonical63_following := by simp only [hRword,List.tail_cons]
    bounded63_following := hZ
    bounded65_following := hT
    bounded67_following := hU
    bounded69_following := hN
    bounded71_following := hD
    reverse63_following := hZr
    image63_following_positive := hSelected.1
    word65_tail := by simpa only [hSelected.1] using hAword
    reverse65_following := hSelected.2.1
    word67_tail := by
      simpa only [hSelected.1,hSelected.2.1,Nat.reduceMul,Nat.reduceAdd] using hBword
    reverse67_following := hSelected.2.2
    word69 := by simpa only [hW12] using h69word
    word71 := by simpa only [hG70out,c] using h71word
    residual64_following := by
      simpa only [hSelected.1,Nat.reduceAdd,Nat.reduceMod,M] using hAheads.2.2
    residual66_following := by
      simpa only [hSelected.1,hSelected.2.1,Nat.reduceMul,Nat.reduceAdd,J,k]
        using hBheads.2.2
    residual68_following := by
      change paddedScan H 0 0 (8+q) 8 =
        paddedScan H ((g+1)/10) 0 ((g+q)%10) 8
      simp only [g,hSelected.1,hSelected.2.1,hSelected.2.2,
        Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,h8q]
    residual70_following := by
      simpa only [hG70,I70,k70,c] using hDheads.2.2 }⟩

theorem fifteen_nine_following_image_positive
    (Q : Nat → List Nat) (R A B : List Nat)
    (h : SixtyThreeEightFutureData Q R A B)
    (h15 : R.headD 0=15) (h9 : R.tail.headD 0=9)
    (hTail : exitCarry R.tail.reverse 1=0) :
    exitCarry (aligned R.tail.tail 1 1).reverse 1=1 := by
  obtain ⟨Z,T,U,N,D,hCut⟩ :=
    fifteen_nine_positive_image Q R A B h h15 h9 hTail
  simpa only [← hCut.canonical63_following] using hCut.image63_following_positive

#print axioms fifteen_nine_positive_image
#print axioms fifteen_nine_following_image_positive
end PhaseSixtyThreeFifteenNineImage
end UniformCapLeftTailDynamics
