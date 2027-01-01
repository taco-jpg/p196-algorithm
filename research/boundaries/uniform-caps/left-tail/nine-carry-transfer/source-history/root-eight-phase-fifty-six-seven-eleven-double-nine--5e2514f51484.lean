import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete earlier-map obstruction for the C14 high following row.
The same phase56/58/60/62 words, state-zero excess boundary, and the
literal double-nine target are retained. The double-nine input is explicit.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftySixSevenElevenDoubleNine

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem bit_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem tail_bounded (W : List Nat) (hW : bounded W) : bounded W.tail := by
  cases W with
  | nil => exact hW
  | cons x W => exact fun y hy => hW y (List.mem_cons_of_mem x hy)

private theorem head_word (W : List Nat) (hW : W≠[]) :
    W=W.headD 0::W.tail := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => rfl

private theorem head_append (W V : List Nat) (hW : W≠[]) :
    (W++V).headD 0=W.headD 0 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => rfl

private theorem reverse_head (W : List Nat) (c : Nat) (hW : W≠[]) :
    exitCarry W.reverse c=(W.headD 0+exitCarry W.tail.reverse c)/10 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W =>
    rw [List.reverse_cons,exit_append] <;> rfl

private theorem image_word (W : List Nat) (l h : Nat) (hW : W≠[]) :
    aligned W l h=
      ((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)::
        aligned W.tail ((W.headD 0+l)/10) h := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => exact aligned_cons x W l h

private theorem image_tail_bounded (W : List Nat) (l h : Nat)
    (hW : W≠[]) (hI : bounded (aligned W l h)) :
    bounded (aligned W.tail ((W.headD 0+l)/10) h) := by
  intro x hx
  apply hI x
  rw [image_word W l h hW]
  exact List.mem_cons_of_mem _ hx

private theorem reverse_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((1:Nat)=0)) hh

private theorem scan_target_nonempty (G W : List Nat) (i j p t : Nat)
    (h : paddedScan G i j p t=W) : W≠[] := by
  intro hn
  have hh := congrArg List.length h
  simp only [padded_scan_length,hn,List.length_nil] at hh
  omega

private theorem flush_target_nonempty (W V : List Nat) (l h i j p t k : Nat)
    (hW : W≠[])
    (hm : paddedScan (aligned W l h) i j p t=V++[k]) : V≠[] := by
  intro hn
  have hh := congrArg List.length hm
  simp only [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
    hn,List.length_nil,List.length_append,List.length_cons,Nat.add_zero,Nat.zero_add] at hh
  have hz : W.length=0 := by omega
  exact hW (List.eq_nil_of_length_eq_zero hz)

private theorem padded_aligned_head (W V S : List Nat)
    (l h i j b t : Nat) (hW : W≠[]) (hV : V≠[])
    (hm : paddedScan (aligned W l h) i j
      (b+exitCarry (aligned W l h).reverse j) t=V++S) :
    (((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+i)%10+
      (b+(((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+
        exitCarry (aligned W.tail ((W.headD 0+l)/10) h).reverse j)/10)=V.headD 0 := by
  let g := (W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10
  let G := aligned W.tail ((W.headD 0+l)/10) h
  have hWord : aligned W l h=g::G := image_word W l h hW
  have hReverse : exitCarry (aligned W l h).reverse j=(g+exitCarry G.reverse j)/10 := by
    rw [hWord,List.reverse_cons,exit_append] <;> rfl
  have hCut := hm
  rw [hReverse,hWord,padded_scan_cons] at hCut
  have hh := congrArg (fun A : List Nat => A.headD 0) hCut
  simpa only [List.headD_cons,head_append V S hV,g,G] using hh

private theorem tail_append (W S : List Nat) (hW : W≠[]) :
    (W++S).tail=W.tail++S := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X => rfl

private theorem carry_mono (W : List Nat) (i j : Nat) (h : i≤j) :
    exitCarry W i≤exitCarry W j := by
  induction W generalizing i j with
  | nil => exact h
  | cons x X ih =>
    simp only [exitCarry]
    exact ih _ _ (by omega)

private theorem positive_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 0=1) : W≠[] := by
  intro hn
  have hh : (0:Nat)=1 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((0:Nat)=1)) hh

private theorem state_zero_sixteen_nonempty (W : List Nat)
    (h : Terminal16State (W++[16,16]) 0) : W≠[] := by
  intro hn
  have hh := (terminal16_head_bounds (W++[16,16]) 0 h).2
  simp only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
  omega

private theorem state_head_upper (W S : List Nat) (b : Nat)
    (hW : W≠[]) (h : Terminal16State (W++S) b) :
    W.headD 0≤b+10 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    simpa only [List.cons_append,List.headD_cons] using
      (terminal16_head_bounds ((x::X)++S) b h).2

private theorem state_normal_tail (W S : List Nat) (b : Nat)
    (hW : W≠[]) (h : Terminal16State (W++S) b)
    (hl : b≤W.headD 0) (hu : W.headD 0≤b+9) :
    Terminal16State (W.tail++S) (W.headD 0-b) := by
  have hw := head_word W hW
  have ht : Terminal16State ((W.headD 0::W.tail)++S) b :=
    Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++S) b) hw) h
  have hs : Terminal16State (W.headD 0::(W.tail++S)) b := by
    simpa only [List.cons_append] using ht
  exact terminal16_normal_step (W.tail++S) b (W.headD 0) hs hl hu

private theorem state_zero_ten_tail_zero (W S : List Nat)
    (hW : bounded W) (hS : bounded S)
    (hSr : exitCarry S.reverse 1=1)
    (hNe : W≠[]) (hHead : W.headD 0=10)
    (hState : Terminal16State (W++S) 0) :
    exitCarry W.tail.reverse 1=0 := by
  have hTail := tail_bounded W hW
  have hBit := reverse_bit W.tail 1 hTail (by decide)
  by_cases hZero : exitCarry W.tail.reverse 1=0
  · exact hZero
  · have hOne : exitCarry W.tail.reverse 1=1 :=
      (bit_cases _ hBit).resolve_left hZero
    have hWord : W=10::W.tail := by simpa only [hHead] using head_word W hNe
    have hPad : bounded (W.tail++S) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hTail x hx
      · exact hS x hx
    have hReverse : exitCarry (W.tail++S).reverse 1=1 := by
      rw [List.reverse_append,exit_append,hSr]
      exact hOne
    have hTransport : Terminal16State ((10::W.tail)++S) 0 :=
      Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++S) 0) hWord) hState
    have hStart : Terminal16State ((0+10)::(W.tail++S)) 0 := by
      simpa only [List.cons_append,Nat.reduceAdd] using hTransport
    exact False.elim
      (terminal16_excess_reverse_impossible (W.tail++S) 0 hStart hPad hReverse)

private theorem padded_aligned_tail (W V S : List Nat)
    (l h i j b t : Nat) (hW : W≠[]) (hV : V≠[])
    (hm : paddedScan (aligned W l h) i j
      (b+exitCarry (aligned W l h).reverse j) t=V++S) :
    paddedScan (aligned W.tail ((W.headD 0+l)/10) h)
      ((((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+i)/10) j
      ((((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+
        exitCarry (aligned W.tail ((W.headD 0+l)/10) h).reverse j)%10) t=
      V.tail++S := by
  let g := (W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10
  let G := aligned W.tail ((W.headD 0+l)/10) h
  have hWord : aligned W l h=g::G := image_word W l h hW
  have hReverse : exitCarry (aligned W l h).reverse j=(g+exitCarry G.reverse j)/10 := by
    rw [hWord,List.reverse_cons,exit_append] <;> rfl
  have hCut := hm
  rw [hReverse,hWord,padded_scan_cons] at hCut
  have hh := congrArg List.tail hCut
  simpa only [List.tail_cons,tail_append V S hV,g,G] using hh

private theorem state_zero56_rows (d r q e : Nat)
    (hd : d≤10) (hr : r≤1) (hq : q≤1)
    (hp : (d+r)/10=1) (hex : d=10 → r=0)
    (he : ((d%10+(d+r)%10)+1)%10+
      (5+((d%10+(d+r)%10)+q)/10)=e) : e=5 ∨ e=6 := by
  have hdCases : d=9 ∨ d=10 := by omega
  rcases hdCases with hd9|hd10
  · subst d
    rcases bit_cases r hr with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hp he ⊢ <;> omega
  · have hr0 := hex hd10
    subst d
    subst r
    rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he ⊢ <;> omega

private theorem five_six58_rows (e s q v : Nat)
    (he : e=5 ∨ e=6) (hs : s≤1) (hq : q≤1)
    (hv : ((e+1)%10+(e+s)%10)%10+
      (2+((e+1)%10+(e+s)%10+q)/10)=v) :
    4≤v ∧ v≤7 ∧ (v=7 → e=6 ∧ s=1) := by
  rcases he with rfl|rfl <;> rcases bit_cases s hs with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hv
  all_goals
    subst v
    decide

private theorem double_nine60_62_rows (v s q w d k : Nat)
    (hvlo : 4≤v) (hvhi : v≤7)
    (hs : s≤1) (hq : q≤1) (hd : d≤1) (hk : k≤1)
    (hw : ((v+1)%10+(v+s)%10)%10+
      (3+((v+1)%10+(v+s)%10+q)/10)=w)
    (hp : (w+d)/10=1)
    (h62 : ((w%10+(w+d)%10)+1)%10+
      (8+((w%10+(w+d)%10)+k)/10)=9) :
    v=7 ∧ ((s=0 ∧ w=9 ∧ d=1 ∧ k=1) ∨ (s=1 ∧ w=10 ∧ d=0)) := by
  have hvCases : v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by omega
  rcases hvCases with rfl|rfl|rfl|rfl <;>
    rcases bit_cases s hs with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hw
  all_goals
    subst w
    rcases bit_cases d hd with rfl|rfl <;>
      rcases bit_cases k hk with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hp h62 ⊢
  all_goals (first | decide | omega)

private theorem state_zero58_rows (e r q v : Nat)
    (he : e≤10) (hr : r≤1) (hq : q≤1)
    (hp : (e+r)/10=1) (hex : e=10 → r=0)
    (hv : ((e%10+(e+r)%10)+1)%10+
      (4+((e%10+(e+r)%10)+q)/10)=v) : v=4 ∨ v=5 := by
  have heCases : e=9 ∨ e=10 := by omega
  rcases heCases with he9|he10
  · subst e
    rcases bit_cases r hr with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hp hv ⊢ <;> omega
  · have hr0 := hex he10
    subst e
    subst r
    rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hv ⊢ <;> omega

private theorem four_five60_rows (v s q w d : Nat)
    (hv : v=4 ∨ v=5) (hs : s≤1) (hq : q≤1) (hd : d≤1)
    (hw : ((v%10+(v+s)%10)+1)%10+
      (5+((v%10+(v+s)%10)+q)/10)=w)
    (hp : (w+d)/10=1) : v=4 ∧ s=0 ∧ w=14 := by
  rcases hv with rfl|rfl <;>
    rcases bit_cases s hs with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hw
  all_goals
    subst w
    rcases bit_cases d hd with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hp ⊢
  all_goals (first | decide | omega)

private theorem low_div (x r : Nat) (hx : x≤8) (hr : r≤1) :
    (x+r)/10=0 := by omega

private theorem small_mod (x r : Nat) (hx : x≤8) (hr : r≤1) :
    (x+r)%10=x+r := by omega

private theorem large_div (x r : Nat) (hlo : 10≤x) (hhi : x≤18) (hr : r≤1) :
    (x+r)/10=1 := by omega

private theorem fifteen_mod (r : Nat) (hr : r≤1) :
    (15+r)%10=5+r := by omega

private theorem eighteen_mod (r : Nat) (hr : r≤1) :
    (18+r)%10=8+r := by omega

private theorem eight_to_nine_tail (s q : Nat) (hs : s≤1) (hq : q≤1)
    (h : ((8+1)%10+(8+s)%10)%10+
      (((8+1)%10+(8+s)%10+q)/10)=9) : s=1 := by
  rcases bit_cases s hs with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h ⊢ <;> omega

private theorem fourteen_image_positive (s q : Nat) (hs : s≤1) (hq : q≤1)
    (h : ((14%10+(14+s)%10)+q)/10=1) : s=1 ∧ q=1 := by
  rcases bit_cases s hs with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h ⊢
  all_goals (first | decide | omega)

private theorem phase56_state_zero_five_six (D E : List Nat)
    (hD : bounded D) (hDI : bounded (aligned D 0 0))
    (hEr : exitCarry E.reverse 1=0)
    (hDr : exitCarry D.reverse 0=1)
    (hState : Terminal16State (D++[10]) 0)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (5+exitCarry (aligned D 0 0).reverse 0) 8=E++[16]) :
    E.headD 0=5 ∨ E.headD 0=6 := by
  have hDn := positive_zero_nonempty D hDr
  have hEn := reverse_zero_nonempty E hEr
  have hDt := tail_bounded D hD
  have hr := reverse_bit D.tail 0 hDt (by decide)
  let G := aligned D.tail (D.headD 0/10) 0
  have hG : bounded G := by
    simpa only [G,Nat.add_zero] using image_tail_bounded D 0 0 hDn hDI
  have hq := reverse_bit G 0 hG (by decide)
  have hd : D.headD 0≤10 := by
    simpa only [Nat.reduceAdd] using state_head_upper D [10] 0 hDn hState
  have hp : (D.headD 0+exitCarry D.tail.reverse 0)/10=1 := by
    simpa only [reverse_head D 0 hDn] using hDr
  have hex : D.headD 0=10 → exitCarry D.tail.reverse 0=0 := by
    intro hh
    have hSuffix : bounded ([10] : List Nat) := by
      intro x hx
      have hx10 := List.mem_singleton.mp hx
      subst x
      decide
    have hz := state_zero_ten_tail_zero D [10] hD hSuffix (by decide) hDn hh hState
    have hm := carry_mono D.tail.reverse 0 1 (by decide)
    have hle : exitCarry D.tail.reverse 0≤0 := by simpa only [hz] using hm
    exact Nat.eq_zero_of_le_zero hle
  have he := padded_aligned_head D E [16] 0 0 1 0 5 8 hDn hEn h56
  exact state_zero56_rows (D.headD 0) (exitCarry D.tail.reverse 0)
    (exitCarry G.reverse 0) (E.headD 0) hd hr hq hp hex
    (by simpa only [Nat.add_zero,G] using he)

private theorem phase58_five_six_four_seven (E V : List Nat)
    (hE : bounded E) (hEI : bounded (aligned E 1 1)) (hV : bounded V)
    (hEr : exitCarry E.reverse 1=0)
    (hHead : E.headD 0=5 ∨ E.headD 0=6)
    (h58 : paddedScan (aligned E 1 1) 0 1
      (2+exitCarry (aligned E 1 1).reverse 1) 4=V++[10]) :
    4≤V.headD 0 ∧ V.headD 0≤7 ∧ exitCarry V.reverse 1=0 ∧
      (V.headD 0=7 → E.headD 0=6 ∧ exitCarry E.tail.reverse 1=1) := by
  have hEn := reverse_zero_nonempty E hEr
  have hVn := flush_target_nonempty E V 1 1 0 1
    (2+exitCarry (aligned E 1 1).reverse 1) 4 10 hEn h58
  have hEt := tail_bounded E hE
  have hs := reverse_bit E.tail 1 hEt (by decide)
  let G := aligned E.tail ((E.headD 0+1)/10) 1
  have hG : bounded G := image_tail_bounded E 1 1 hEn hEI
  have hq := reverse_bit G 1 hG (by decide)
  have he := padded_aligned_head E V [10] 1 1 0 1 2 4 hEn hVn h58
  obtain ⟨hlo,hhi,hSeven⟩ := five_six58_rows
    (E.headD 0) (exitCarry E.tail.reverse 1) (exitCarry G.reverse 1) (V.headD 0)
    hHead hs hq (by simpa only [Nat.add_zero,G] using he)
  have hVt := tail_bounded V hV
  have hVr := reverse_bit V.tail 1 hVt (by decide)
  have hz : exitCarry V.reverse 1=0 := by
    rw [reverse_head V 1 hVn]
    exact low_div _ _ (Nat.le_trans hhi (by decide)) hVr
  exact ⟨hlo,hhi,hz,hSeven⟩

private theorem state_zero_four_five_output (E V : List Nat)
    (hE : bounded E) (hEI : bounded (aligned E 0 1))
    (hEn : E≠[]) (hVn : V≠[])
    (hEr : exitCarry E.reverse 1=1)
    (hState : Terminal16State (E++[16,16]) 0)
    (h58 : paddedScan (aligned E 0 1) 1 1
      (4+exitCarry (aligned E 0 1).reverse 1) 4=V++[10]) :
    V.headD 0=4 ∨ V.headD 0=5 := by
  have hEt := tail_bounded E hE
  have hr := reverse_bit E.tail 1 hEt (by decide)
  let G := aligned E.tail (E.headD 0/10) 1
  have hG : bounded G := by
    simpa only [G,Nat.add_zero] using image_tail_bounded E 0 1 hEn hEI
  have hq := reverse_bit G 1 hG (by decide)
  have he : E.headD 0≤10 := by
    simpa only [Nat.reduceAdd] using state_head_upper E [16,16] 0 hEn hState
  have hp : (E.headD 0+exitCarry E.tail.reverse 1)/10=1 := by
    simpa only [reverse_head E 1 hEn] using hEr
  have hex : E.headD 0=10 → exitCarry E.tail.reverse 1=0 := by
    intro hh
    have hSuffix : bounded ([16,16] : List Nat) := by
      intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        decide
      · have hx16 := List.mem_singleton.mp hx
        subst x
        decide
    exact state_zero_ten_tail_zero E [16,16] hE hSuffix (by decide) hEn hh hState
  have hv := padded_aligned_head E V [10] 0 1 1 1 4 4 hEn hVn h58
  exact state_zero58_rows (E.headD 0) (exitCarry E.tail.reverse 1)
    (exitCarry G.reverse 1) (V.headD 0) he hr hq hp hex
    (by simpa only [Nat.add_zero,G] using hv)

private theorem fourteen_mod (r : Nat) (hr : r≤1) :
    (14+r)%10=4+r := by omega

private theorem nine_pair_zero (r : Nat) (hr : r≤1)
    (h : (9+(9+r)/10)/10=0) : r=0 := by
  rcases bit_cases r hr with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv] at h ⊢ <;> omega

private theorem nine_pair_one (r : Nat) (hr : r≤1)
    (h : (9+(9+r)/10)/10=1) : r=1 := by
  rcases bit_cases r hr with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv] at h ⊢ <;> omega

private theorem double_nine_positive_image_tail (Z Z2 : List Nat)
    (hZ : bounded Z) (hZI : bounded (aligned Z 1 1))
    (hWord : Z=9::9::Z2)
    (hZero : exitCarry Z.reverse 1=0)
    (hPositive : exitCarry (aligned Z 1 1).reverse 1=1) :
    bounded Z2 ∧ exitCarry Z2.reverse 1=0 ∧
      bounded (aligned Z2 1 1) ∧ exitCarry (aligned Z2 1 1).reverse 1=1 := by
  have hZ2 : bounded Z2 := by
    intro x hx
    apply hZ x
    rw [hWord]
    exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 9 hx)
  have hr := reverse_bit Z2 1 hZ2 (by decide)
  have hCell : (9+(9+exitCarry Z2.reverse 1)/10)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hZero
  have hz := nine_pair_zero (exitCarry Z2.reverse 1) hr hCell
  have hImage : aligned Z 1 1=9::9::aligned Z2 1 1 := by
    rw [hWord,aligned_cons,aligned_cons]
    simp only [List.reverse_cons,exit_append,exitCarry,hz,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hI : bounded (aligned Z2 1 1) := by
    intro x hx
    apply hZI x
    rw [hImage]
    exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 9 hx)
  have hq := reverse_bit (aligned Z2 1 1) 1 hI (by decide)
  have hPort : (9+(9+exitCarry (aligned Z2 1 1).reverse 1)/10)/10=1 := by
    simpa only [hImage,List.reverse_cons,exit_append,exitCarry] using hPositive
  exact ⟨hZ2,hz,hI,nine_pair_one _ hq hPort⟩

private theorem zero_head_image_positive_impossible (W : List Nat)
    (hW : bounded W) (hI : bounded (aligned W 1 1))
    (hZero : exitCarry W.reverse 1=0)
    (hHead : W.headD 0=0)
    (hPositive : exitCarry (aligned W 1 1).reverse 1=1) : False := by
  have hn := reverse_zero_nonempty W hZero
  have hTail := tail_bounded W hW
  have hs := reverse_bit W.tail 1 hTail (by decide)
  let G := aligned W.tail 0 1
  have hG : bounded G := by
    simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv,G] using
      image_tail_bounded W 1 1 hn hI
  have hq := reverse_bit G 1 hG (by decide)
  have hForm : aligned W 1 1=
      (1+exitCarry W.tail.reverse 1%10)::G := by
    simpa only [hHead,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.zero_add,G] using image_word W 1 1 hn
  have hp : (1+exitCarry W.tail.reverse 1%10+exitCarry G.reverse 1)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry] using hPositive
  have impossible : ∀ s q : Nat, s≤1 → q≤1 →
      (1+s%10+q)/10≠1 := by
    intro s q hsb hqb
    rcases bit_cases s hsb with rfl|rfl <;>
      rcases bit_cases q hqb with rfl|rfl <;> decide
  exact impossible _ _ hs hq hp

theorem phase56_phase62_eleven_double_nine_impossible
    (D E T U Z Z2 : List Nat)
    (hD : bounded D) (hE : bounded E) (hT : bounded T)
    (hU : bounded U) (hZ : bounded Z)
    (hDI : bounded (aligned D 0 0)) (hEI : bounded (aligned E 1 1))
    (hTI : bounded (aligned T 1 1)) (hUI : bounded (aligned U 1 0))
    (hZI : bounded (aligned Z 1 1))
    (hDr : exitCarry D.reverse 0=1)
    (hEr : exitCarry E.reverse 1=0)
    (hUr : exitCarry U.reverse 0=0)
    (hZr : exitCarry Z.reverse 1=0)
    (hZIr : exitCarry (aligned Z 1 1).reverse 1=1)
    (hDS : Terminal16State (D++[10]) 0)
    (hES : Terminal16State (E++[16,16]) 6)
    (hTHead : T.headD 0=11) (hZWord : Z=9::9::Z2)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (5+exitCarry (aligned D 0 0).reverse 0) 8=E++[16])
    (h58 : paddedScan (aligned E 1 1) 0 1
      (2+exitCarry (aligned E 1 1).reverse 1) 4=T.tail++[10])
    (h60 : paddedScan (aligned T 1 1) 0 0
      (5+exitCarry (aligned T 1 1).reverse 0) 2=U)
    (h62 : paddedScan (aligned U 1 0) 0 0
      (exitCarry (aligned U 1 0).reverse 0) 8=Z++[16]) : False := by
  obtain ⟨hZ2,hZ2r,hZ2I,hZ2Ir⟩ :=
    double_nine_positive_image_tail Z Z2 hZ hZI hZWord hZr hZIr
  have hZ2n := reverse_zero_nonempty Z2 hZ2r
  have hZn := reverse_zero_nonempty Z hZr
  have hZHead : Z.headD 0=9 := by simp only [hZWord,List.headD_cons]
  have hTn : T≠[] := by
    intro hn
    have hh : (0:Nat)=11 := by simpa only [hn,List.headD_nil] using hTHead
    exact (by decide : ¬((0:Nat)=11)) hh
  let V := T.tail
  have hV : bounded V := tail_bounded T hT
  have hEHead := phase56_state_zero_five_six D E hD hDI hEr hDr hDS h56
  obtain ⟨hVlo,hVhi,hVr,hVSeven⟩ :=
    phase58_five_six_four_seven E V hE hEI hV hEr hEHead h58
  have hVn := reverse_zero_nonempty V hVr
  have hVI : bounded (aligned V 1 1) := by
    simpa only [V,hTHead,Nat.reduceAdd,Nat.reduceDiv] using
      image_tail_bounded T 1 1 hTn hTI
  have hVq := reverse_bit (aligned V 1 1) 0 hVI (by decide)
  have hThreeDiv := low_div 3 (exitCarry (aligned V 1 1).reverse 0) (by decide) hVq
  have hThreeMod := small_mod 3 (exitCarry (aligned V 1 1).reverse 0) (by decide) hVq
  have hUn := scan_target_nonempty (aligned T 1 1) U 0 0
    (5+exitCarry (aligned T 1 1).reverse 0) 2 h60
  have h60Head := padded_aligned_head T U [] 1 1 0 0 5 2 hTn hUn
    (by simpa only [List.append_nil] using h60)
  have hUHead : U.headD 0=8 := by
    have hh : (8:Nat)=U.headD 0 := by
      simpa only [hTHead,hVr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero,hThreeDiv,V] using h60Head
    exact hh.symm
  let W := U.tail
  have hW : bounded W := tail_bounded U hU
  have hWI : bounded (aligned W 0 0) := by
    simpa only [W,hUHead,Nat.reduceAdd,Nat.reduceDiv] using
      image_tail_bounded U 1 0 hUn hUI
  have hWrBit := reverse_bit W 0 hW (by decide)
  have hWq := reverse_bit (aligned W 0 0) 0 hWI (by decide)
  have h62Head := padded_aligned_head U Z [16] 1 0 0 0 0 8 hUn hZn
    (by simpa only [Nat.zero_add] using h62)
  have hWr : exitCarry W.reverse 0=1 :=
    eight_to_nine_tail (exitCarry W.reverse 0) (exitCarry (aligned W 0 0).reverse 0)
      hWrBit hWq
      (by simpa only [hUHead,hZHead,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,W] using h62Head)
  have hWn := positive_zero_nonempty W hWr
  have h60Tail := padded_aligned_tail T U [] 1 1 0 0 5 2 hTn hUn
    (by simpa only [List.append_nil] using h60)
  have h60V : paddedScan (aligned V 1 1) 0 0
      (3+exitCarry (aligned V 1 1).reverse 0) 2=W := by
    simpa only [hTHead,hVr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,hThreeMod,List.append_nil,V,W] using h60Tail
  have hEighteenMod := eighteen_mod (exitCarry (aligned W 0 0).reverse 0) hWq
  have h62Tail := padded_aligned_tail U Z [16] 1 0 0 0 0 8 hUn hZn
    (by simpa only [Nat.zero_add] using h62)
  have h62W : paddedScan (aligned W 0 0) 1 0
      (8+exitCarry (aligned W 0 0).reverse 0) 8=(9::Z2)++[16] := by
    simpa only [hUHead,hWr,hZWord,List.tail_cons,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.add_zero,hEighteenMod,W] using h62Tail
  have hVt := tail_bounded V hV
  have hs := reverse_bit V.tail 1 hVt (by decide)
  have hVInlet : (V.headD 0+1)/10=0 :=
    low_div (V.headD 0) 1 (Nat.le_trans hVhi (by decide)) (by decide)
  let J := aligned V.tail 0 1
  have hJ : bounded J := by
    simpa only [hVInlet,J] using image_tail_bounded V 1 1 hVn hVI
  have hq := reverse_bit J 0 hJ (by decide)
  have hWt := tail_bounded W hW
  have hd := reverse_bit W.tail 0 hWt (by decide)
  let H := aligned W.tail (W.headD 0/10) 0
  have hH : bounded H := by
    simpa only [H,Nat.add_zero] using image_tail_bounded W 0 0 hWn hWI
  have hk := reverse_bit H 0 hH (by decide)
  have hvCell := padded_aligned_head V W [] 1 1 0 0 3 2 hVn hWn
    (by simpa only [List.append_nil] using h60V)
  have hwCell := padded_aligned_head W (9::Z2) [16] 0 0 1 0 8 8 hWn
    (by intro hn; cases hn) h62W
  have hpW : (W.headD 0+exitCarry W.tail.reverse 0)/10=1 := by
    simpa only [reverse_head W 0 hWn] using hWr
  obtain ⟨hVHead,hRows⟩ := double_nine60_62_rows
    (V.headD 0) (exitCarry V.tail.reverse 1) (exitCarry J.reverse 0)
    (W.headD 0) (exitCarry W.tail.reverse 0) (exitCarry H.reverse 0)
    hVlo hVhi hs hq hd hk
    (by simpa only [hVInlet,Nat.add_zero,J] using hvCell) hpW
    (by simpa only [Nat.add_zero,List.headD_cons,H] using hwCell)
  obtain ⟨hEHeadSix,hETailOne⟩ := hVSeven hVHead
  let E4 := E.tail
  let V1 := V.tail
  have hE4 : bounded E4 := tail_bounded E hE
  have hV1 : bounded V1 := tail_bounded V hV
  have hEn := reverse_zero_nonempty E hEr
  have hE4I : bounded (aligned E4 0 1) := by
    simpa only [hEHeadSix,Nat.reduceAdd,Nat.reduceDiv,E4] using
      image_tail_bounded E 1 1 hEn hEI
  have hE4r : exitCarry E4.reverse 1=1 := hETailOne
  have hE4S : Terminal16State (E4++[16,16]) 0 := by
    have hh := state_normal_tail E [16,16] 6 hEn hES
      (by simpa only [hEHeadSix] using (Nat.le_refl 6))
      (by simpa only [hEHeadSix] using (by decide : (6:Nat)≤6+9))
    simpa only [hEHeadSix,Nat.reduceSub,E4] using hh
  have hE4q := reverse_bit (aligned E4 0 1) 1 hE4I (by decide)
  have hFourteenMod := fourteen_mod (exitCarry (aligned E4 0 1).reverse 1) hE4q
  have h58Tail := padded_aligned_tail E V [10] 1 1 0 1 2 4 hEn hVn h58
  have h58E4 : paddedScan (aligned E4 0 1) 1 1
      (4+exitCarry (aligned E4 0 1).reverse 1) 4=V1++[10] := by
    simpa only [hEHeadSix,hETailOne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,hFourteenMod,E4,V1] using h58Tail
  have hE4n := state_zero_sixteen_nonempty E4 hE4S
  have hV1n := flush_target_nonempty E4 V1 0 1 1 1
    (4+exitCarry (aligned E4 0 1).reverse 1) 4 10 hE4n h58E4
  have hV1Heads := state_zero_four_five_output E4 V1 hE4 hE4I
    hE4n hV1n hE4r hE4S h58E4
  have hV1Small : V1.headD 0≤8 := by
    rcases hV1Heads with h4|h5
    · simpa only [h4] using (by decide : (4:Nat)≤8)
    · simpa only [h5] using (by decide : (5:Nat)≤8)
  have hV1r : exitCarry V1.reverse 1=0 := by
    rw [reverse_head V1 1 hV1n]
    exact low_div _ _ hV1Small
      (reverse_bit V1.tail 1 (tail_bounded V1 hV1) (by decide))
  have hWChoice : W.headD 0=9 ∧ exitCarry W.tail.reverse 0=1 ∧
      exitCarry H.reverse 0=1 := by
    rcases hRows with h0|h1
    · exact ⟨h0.2.1,h0.2.2.1,h0.2.2.2⟩
    · have hh : (0:Nat)=1 := hV1r.symm.trans h1.1
      exact False.elim ((by decide : ¬((0:Nat)=1)) hh)
  obtain ⟨hWHead,hWTailOne,hWImageTailOne⟩ := hWChoice
  let W1 := W.tail
  have hW1 : bounded W1 := tail_bounded W hW
  have hW1r : exitCarry W1.reverse 0=1 := hWTailOne
  have hW1n := positive_zero_nonempty W1 hW1r
  have hW1I : bounded (aligned W1 0 0) := by
    simpa only [H,hWHead,Nat.reduceDiv,W1] using hH
  have hW1Ir : exitCarry (aligned W1 0 0).reverse 0=1 := by
    simpa only [H,hWHead,Nat.reduceDiv,W1] using hWImageTailOne
  have hV1I : bounded (aligned V1 0 1) := hJ
  have hFifteenMod := fifteen_mod (exitCarry (aligned V1 0 1).reverse 0) hq
  have h60VTail := padded_aligned_tail V W [] 1 1 0 0 3 2 hVn hWn
    (by simpa only [List.append_nil] using h60V)
  have h60V1 : paddedScan (aligned V1 0 1) 1 0
      (5+exitCarry (aligned V1 0 1).reverse 0) 2=W1 := by
    simpa only [hVHead,hV1r,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,hFifteenMod,List.append_nil,V1,W1] using h60VTail
  have h62WTail := padded_aligned_tail W (9::Z2) [16] 0 0 1 0 8 8 hWn
    (by intro hn; cases hn) h62W
  have h62W1 : paddedScan (aligned W1 0 0) 1 0 0 8=Z2++[16] := by
    simpa only [hWHead,hWTailOne,hW1Ir,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,List.tail_cons,W1] using h62WTail
  have hV1t := tail_bounded V1 hV1
  have hV1s := reverse_bit V1.tail 1 hV1t (by decide)
  let J1 := aligned V1.tail (V1.headD 0/10) 1
  have hJ1 : bounded J1 := by
    simpa only [J1,Nat.add_zero] using image_tail_bounded V1 0 1 hV1n hV1I
  have hJ1q := reverse_bit J1 0 hJ1 (by decide)
  have hW1t := tail_bounded W1 hW1
  have hW1d := reverse_bit W1.tail 0 hW1t (by decide)
  have h60V1Head := padded_aligned_head V1 W1 [] 0 1 1 0 5 2 hV1n hW1n
    (by simpa only [List.append_nil] using h60V1)
  have hW1Port : (W1.headD 0+exitCarry W1.tail.reverse 0)/10=1 := by
    simpa only [reverse_head W1 0 hW1n] using hW1r
  obtain ⟨hV1Four,hV1TailZero,hW1Fourteen⟩ :=
    four_five60_rows (V1.headD 0) (exitCarry V1.tail.reverse 1)
      (exitCarry J1.reverse 0) (W1.headD 0) (exitCarry W1.tail.reverse 0)
      hV1Heads hV1s hJ1q hW1d
      (by simpa only [Nat.add_zero,J1] using h60V1Head) hW1Port
  let L := aligned W1.tail 1 0
  have hL : bounded L := by
    simpa only [hW1Fourteen,Nat.add_zero,Nat.reduceDiv,L] using
      image_tail_bounded W1 0 0 hW1n hW1I
  have hLq := reverse_bit L 0 hL (by decide)
  let g := 14%10+(14+exitCarry W1.tail.reverse 0)%10
  have hLastImage : aligned W1 0 0=g::L := by
    simpa only [hW1Fourteen,Nat.add_zero,Nat.reduceDiv,g,L] using
      image_word W1 0 0 hW1n
  have hLastPort :
      ((14%10+(14+exitCarry W1.tail.reverse 0)%10)+exitCarry L.reverse 0)/10=1 := by
    simpa only [hLastImage,List.reverse_cons,exit_append,exitCarry,g] using hW1Ir
  obtain ⟨hLastTailOne,hLastImageOne⟩ :=
    fourteen_image_positive (exitCarry W1.tail.reverse 0) (exitCarry L.reverse 0)
      hW1d hLq hLastPort
  have hImageNine : aligned W1 0 0=9::L := by
    simpa only [g,hLastTailOne,Nat.reduceAdd,Nat.reduceMod] using hLastImage
  have hFinalCut := h62W1
  rw [hImageNine,padded_scan_cons] at hFinalCut
  have hFinalHead := congrArg (fun A : List Nat => A.headD 0) hFinalCut
  have hZ2Head : Z2.headD 0=0 := by
    have hh : (0:Nat)=Z2.headD 0 := by
      simpa only [List.headD_cons,head_append Z2 [16] hZ2n,
        Nat.reduceAdd,Nat.reduceMod] using hFinalHead
    exact hh.symm
  exact zero_head_image_positive_impossible Z2 hZ2 hZ2I hZ2r hZ2Head hZ2Ir

theorem state_nine_eight_deficit_tail (Y : List Nat)
    (hY : bounded Y)
    (hState : Terminal16State (8::(Y++[16,16])) 9) :
    exitCarry Y.reverse 1=1 ∧ Terminal16State (Y++[16,16]) 10 := by
  have hYBit := reverse_bit Y 1 hY (by decide)
  have hPadReverse :
      exitCarry (Y++[16,16]).reverse 1=exitCarry Y.reverse 1 := by
    rw [List.reverse_append,exit_append] <;> rfl
  have hPositive : exitCarry Y.reverse 1=1 := by
    rcases bit_cases (exitCarry Y.reverse 1) hYBit with hz|ho
    · have hDeficit : Terminal16State ((9-1)::(Y++[16,16])) 9 := by
        simpa only [Nat.reduceSub] using hState
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (Y++[16,16]) 9 (by decide) hDeficit (hPadReverse.trans hz))
    · exact ho
  obtain ⟨G,i,p,hG,hi,hs,hm⟩ := hState
  have hNonempty : (Y++[16,16])++[16]≠[] := by
    intro hn
    have hl := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hMap : PhaseThirtyNinePrefixFilters.phase38Scan G i p=
      (9-1)::((Y++[16,16])++[16]) := by
    simpa only [List.cons_append,Nat.reduceSub] using hm.symm
  obtain ⟨A,_,hA,_,_,hAr,hCut⟩ :=
    PhaseTwentySevenTenFiveDeficit.scan_deficit_one_step
      G ((Y++[16,16])++[16]) i p 9 hG hi hNonempty (by decide) hs hMap
  have hNext : Terminal16State (Y++[16,16]) 10 := by
    refine ⟨A,1,9,hA,by decide,?_,hCut⟩
    simpa only [hAr] using (by decide : (9:Nat)+1=10+0)
  exact ⟨hPositive,hNext⟩

#print axioms phase56_phase62_eleven_double_nine_impossible
#print axioms state_nine_eight_deficit_tail
end PhaseFiftySixSevenElevenDoubleNine
end UniformCapLeftTailDynamics
