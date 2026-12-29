import P196.UniformCapGluing.RightFiniteModel

/-! Source only, uncompiled.
A faithful finite encoding of actual spatial cut profiles. The actual forward
carry leaves forty legal symbols. Ninety-six disjoint aligned, stationary
physical edges each allow only 164 symbol pairs. The other clocks are retained.
The full Right228 hypothesis, its original pads and its closing edge are never
replaced by the necessary scalar relation. No cap or cap exclusion is asserted.
Existing physical projection formulas and finite-model/erasure reductions are
reused; the new content is the carry-faithful mixed-radix profile bound. -/
namespace N76RightVerticalProfileBound
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing N76RightColumnErasure

set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- A bound for complete actual profiles, not a realizability claim. -/
def profileBound : Nat := 164^96*40^36

private theorem right_shape (f : CapFrame) (c d v : Nat)
    (hf : Shape f) (hc : c≤1) : Shape (rightFrame f c d v) where
  lowIn := hc
  highIn := hf.highIn
  lowHead0 := hf.lowHead0
  lowHead1 := hf.lowHead1
  highLeft := rfl
  highRight := hf.highRight
  highSum := by
    simpa only [rightFrame,List.length_replicate] using hf.highSum
  targetSum := by
    simpa only [rightFrame,List.length_replicate] using hf.targetSum

private theorem carry_bound (rotation t : Nat) : sixCarry rotation t≤1 := by
  have hu := six_bound rotation t
  dsimp only [sixCarry]
  omega

private theorem accepted_length (f : CapFrame) (Q Z : List Nat)
    (hf : Shape f) (h : Accept f Q Z) : Z.length=Q.length := by
  have hh := selected_hi_length f Q hf
  have he := selected_end_length f Q hf
  have hl := selected_lo_length f Q hf
  have hs := hf.highSum
  have ht := hf.targetSum
  have eq := congrArg List.length h.2.2.1
  rw [frameWindow_operands] at eq
  simp only [List.length_zipWith,lowOperand,highOperand,List.length_append,
    List.length_reverse,digits_length] at eq
  rw [hh,he,hl] at eq
  omega

private theorem common_width (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) : ∀ t,t<228→(R t).length=(R 0).length := by
  have edge : ∀ t,t<228→(R ((t+1)%228)).length=(R t).length := by
    intro t ht
    have eq := accepted_length
      (rightFrame (tableFrame (t%76)) (sixCarry rotation t)
        (sixDigit rotation t) (sixValue rotation ((t+1)%228)))
      ([sixValue rotation t,sixValue rotation t]++R t)
      ([sixValue rotation ((t+1)%228),sixValue rotation ((t+1)%228)]++
        R ((t+1)%228))
      (right_shape _ _ _ _ (table_shape _ (Nat.mod_lt _ (by decide)))
        (carry_bound rotation t)) (h t ht)
    simp only [List.length_append,List.length_cons,List.length_nil] at eq
    omega
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have he := edge t (by omega)
    rw [Nat.mod_eq_of_lt ht] at he
    exact he.trans (ih (by omega))

private theorem row_bound (R : Nat → List Nat) (rotation t : Nat)
    (h : Right228 R rotation) (ht : t<228) :
    ∀ x∈R t,x≤18 := by
  intro x hx
  exact (h t ht).1 x (List.mem_append.mpr (Or.inr hx))

private theorem getD_bound (Q : List Nat) :
    (∀ x∈Q,x≤18)→∀ p,Q.getD p 0≤18 := by
  induction Q with
  | nil => intro _ p; simp
  | cons a Q ih =>
    intro hq p
    cases p with
    | zero => exact hq a (by simp)
    | succ p => exact ih (fun x hx => hq x (by simp [hx])) p

private theorem prefix_exit_bound (R : Nat → List Nat) (rotation p t : Nat)
    (h : Right228 R rotation) (ht : t<228) :
    exitCarry ((R t).take (p+1)) (sixCarry rotation t)≤1 :=
  exit_bound _ _ (carry_bound rotation t)
    (by
      intro x hx
      have full : x∈(R t).take (p+1)++(R t).drop (p+1) :=
        List.mem_append.mpr (Or.inl hx)
      rw [List.take_append_drop] at full
      exact row_bound R rotation t h ht x full)

private theorem suffix_exit_bound (R : Nat → List Nat) (rotation p t : Nat)
    (h : Right228 R rotation) (ht : t<228) :
    exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn≤1 :=
  exit_bound _ _ (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    (by
      intro x hx
      have full : x∈(R t).take (p+1)++(R t).drop (p+1) :=
        List.mem_append.mpr (Or.inr (List.mem_reverse.mp hx))
      rw [List.take_append_drop] at full
      exact row_bound R rotation t h ht x full)

private theorem take_cut (Q : List Nat) (p : Nat) (hp : p<Q.length) :
    Q.take (p+1)=Q.take p++[Q.getD p 0] := by
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,
    Option.getD_some] using (List.take_append_getElem hp).symm

private theorem reverse_exit_cons (a : Nat) (A : List Nat) (h : Nat) :
    exitCarry (a::A).reverse h=(a+exitCarry A.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem reverse_digits_cons (a : Nat) (A : List Nat) (h : Nat) :
    (digits (a::A).reverse h).reverse =
      (a+exitCarry A.reverse h)%10 :: (digits A.reverse h).reverse := by
  simp only [List.reverse_cons,digits_append,List.reverse_append,digits,
    List.reverse_nil,List.nil_append,List.append_nil,List.singleton_append]

private theorem window_aligned_cons (a : Nat) (A : List Nat)
    (l h : Nat) (L R : List Nat) :
    window (a::A) l h L [] R =
      ((a+l)%10+(a+exitCarry A.reverse h)%10) ::
        window A ((a+l)/10) h L [] R := by
  simp only [window,digits,reverse_digits_cons,List.cons_append,
    List.nil_append,List.zipWith_cons_cons]

private theorem cut_factor (Q : List Nat) (p : Nat) (hp : p<Q.length) :
    Q=Q.take p++Q.getD p 0::Q.drop (p+1) := by
  have eq := (List.take_append_drop (p+1) Q).symm
  rw [take_cut Q p hp] at eq
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq

private theorem take_exit_bound (R : Nat → List Nat) (rotation n t : Nat)
    (h : Right228 R rotation) (ht : t<228) :
    exitCarry ((R t).take n) (sixCarry rotation t)≤1 :=
  exit_bound _ _ (carry_bound rotation t)
    (by
      intro x hx
      have full : x∈(R t).take n++(R t).drop n :=
        List.mem_append.mpr (Or.inl hx)
      rw [List.take_append_drop] at full
      exact row_bound R rotation t h ht x full)

private theorem through_cut (Q : List Nat) (p c : Nat) (hp : p<Q.length) :
    exitCarry (Q.take (p+1)) c=(Q.getD p 0+exitCarry (Q.take p) c)/10 := by
  rw [take_cut Q p hp,exit_append]
  rfl

private def lowAt (R : Nat → List Nat) (rotation p t : Nat) : Nat :=
  exitCarry ((R t).take (p+1)) (sixCarry rotation t)

private def highAt (R : Nat → List Nat) (p t : Nat) : Nat :=
  exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn

/-- The coefficient and both actual cut carries are encoded without loss. -/
def cutSymbol (R : Nat → List Nat) (rotation p t : Nat) : Nat :=
  2*((R t).getD p 0+lowAt R rotation p t)+highAt R p t

private theorem legal_scalar (a b h : Nat) (ha : a≤18) (hb : b≤1) (hh : h≤1) :
    let l := (a+b)/10
    let s := 2*(a+l)+h
    (a+l)/10=l ∧ s<40 ∧ l=s/20 ∧ a=s/2-s/20 ∧ h=s%2 := by
  dsimp only
  omega

/-- The in-range premise is essential: the coefficient is a real source
cell, not a default value beyond the right boundary. -/
theorem right228_cut_symbol
    (R : Nat → List Nat) (rotation p t : Nat) (h : Right228 R rotation)
    (ht : t<228) (hp : p<(R t).length) :
    cutSymbol R rotation p t<40 ∧
      exitCarry ((R t).take (p+1)) (sixCarry rotation t)=
        cutSymbol R rotation p t/20 ∧
      (R t).getD p 0=cutSymbol R rotation p t/2-cutSymbol R rotation p t/20 ∧
      exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn=
        cutSymbol R rotation p t%2 := by
  have ha := getD_bound (R t) (row_bound R rotation t h ht) p
  have hb := take_exit_bound R rotation p t h ht
  have hh := suffix_exit_bound R rotation p t h ht
  have he := through_cut (R t) p (sixCarry rotation t) hp
  have hs := (legal_scalar ((R t).getD p 0)
    (exitCarry ((R t).take p) (sixCarry rotation t))
    (highAt R p t) ha hb hh).2
  simpa only [cutSymbol,lowAt,highAt,he] using hs

private theorem low_fixed (R : Nat → List Nat) (rotation p t : Nat)
    (h : Right228 R rotation) (ht : t<228) (hp : p<(R t).length) :
    ((R t).getD p 0+lowAt R rotation p t)/10=lowAt R rotation p t := by
  have ha := getD_bound (R t) (row_bound R rotation t h ht) p
  have hb := take_exit_bound R rotation p t h ht
  have he := through_cut (R t) p (sixCarry rotation t) hp
  have hs := (legal_scalar ((R t).getD p 0)
    (exitCarry ((R t).take p) (sixCarry rotation t)) 0 ha hb (by decide)).1
  simpa only [lowAt,he] using hs

private theorem aligned_entry (P : List Nat) (a : Nat) (T : List Nat)
    (l h : Nat) (L E : List Nat) :
    (window (P++a::T) l h L [] E).getD P.length 0 =
      (a+exitCarry P l)%10+(a+exitCarry T.reverse h)%10 := by
  induction P generalizing l with
  | nil =>
    rw [List.nil_append,window_aligned_cons]
    rfl
  | cons b P ih =>
    rw [List.cons_append,window_aligned_cons]
    change (window (P++a::T) ((b+l)/10) h L [] E).getD P.length 0 = _
    exact ih ((b+l)/10)

private theorem getD_append_left (A B : List Nat) (p : Nat) (hp : p<A.length) :
    (A++B).getD p 0=A.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hp]

/-- This is the existing aligned physical coefficient formula, specialized
to one cut. The two collars are processed before the arbitrary prefix.
The arbitrary original terminal pads remain in the accepted equation. -/
private theorem aligned_cell
    (R : Nat → List Nat) (rotation p t : Nat) (h : Right228 R rotation)
    (ht : t<228) (hp : p<(R t).length)
    (hH : (tableFrame (t%76)).highLeft0=[])
    (hM : (tableFrame (t%76)).targetLeft=[]) :
    (R ((t+1)%228)).getD p 0 =
      ((R t).getD p 0+exitCarry ((R t).take p) (sixCarry rotation t))%10+
      ((R t).getD p 0+highAt R p t)%10 := by
  let f := tableFrame (t%76)
  let u := sixValue rotation t
  let c := sixCarry rotation t
  let d := sixDigit rotation t
  let v := sixValue rotation ((t+1)%228)
  let L := loPad (rightFrame f c d v) ([u,u]++R t)
  let E := endPad (rightFrame f c d v) ([u,u]++R t)
  have out : window ([u,u]++R t) c f.highIn L [] E =
      ([v,v]++R ((t+1)%228))++f.targetRight := by
    simpa only [frameWindow,rightFrame,loPad,endPad,f,u,c,d,v,L,E,
      hH,hM,List.length_nil,List.replicate_zero,List.nil_append,ite_self]
      using (h t ht).2.2.1
  have factor := cut_factor (R t) p hp
  have hpLen : ((R t).take p).length=p :=
    List.length_take_of_le (by omega)
  have sourceEq : [u,u]++R t=([u,u]++(R t).take p)++
      (R t).getD p 0::(R t).drop (p+1) := by
    calc
      [u,u]++R t=[u,u]++((R t).take p++(R t).getD p 0::(R t).drop (p+1)) :=
        congrArg (fun A : List Nat => [u,u]++A) factor
      _=([u,u]++(R t).take p)++(R t).getD p 0::(R t).drop (p+1) :=
        (List.append_assoc _ _ _).symm
  have raw := aligned_entry ([u,u]++(R t).take p) ((R t).getD p 0)
    ((R t).drop (p+1)) c f.highIn L E
  have pLen : ([u,u]++(R t).take p).length=p+2 := by
    simp only [List.length_append,List.length_cons,List.length_nil,hpLen]
    omega
  rw [←sourceEq,pLen,out] at raw
  have cell : (R ((t+1)%228)++f.targetRight).getD p 0 =
      ((R t).getD p 0+exitCarry ([u,u]++(R t).take p) c)%10+
        ((R t).getD p 0+exitCarry ((R t).drop (p+1)).reverse f.highIn)%10 := by
    exact raw
  have hnext : p<(R ((t+1)%228)).length := by
    rw [common_width R rotation h _ (Nat.mod_lt _ (by decide))]
    rw [common_width R rotation h t ht] at hp
    exact hp
  rw [getD_append_left _ _ _ hnext] at cell
  have reset : (u+c)/10=c := six_reset rotation t c (carry_bound rotation t)
  have el : exitCarry ([u,u]++(R t).take p) c=exitCarry ((R t).take p) c := by
    simp only [List.cons_append,List.nil_append,exitCarry,reset]
  rw [el] at cell
  exact cell

private def pairStart (s : Nat) : Nat :=
  [0,4,8,12,16,20,24,28,32,38,44,48,52,56,60,64,68,72,76,78,82,86,88,92,96,100,104,108,112,116,120,126,132,136,140,144,148,152,156,160,164].getD s 0

private def pairLow (s : Nat) : Nat :=
  [0,2,4,6,8,10,12,14,16,18,22,24,26,28,30,32,34,36,38,18,18,0,0,2,4,6,8,10,12,14,16,18,22,24,26,28,30,32,34,36].getD s 0

private def pairSize (s : Nat) : Nat :=
  [4,4,4,4,4,4,4,4,6,6,4,4,4,4,4,4,4,4,2,4,4,2,4,4,4,4,4,4,4,4,6,6,4,4,4,4,4,4,4,4].getD s 0

private def pairIndex (s t : Nat) : Nat := pairStart s+(t-pairLow s)

/-- Forty disjoint intervals contain exactly 164 pair codes. -/
private theorem pair_interval_data : ∀ s : Fin 40,
    pairStart s.val+pairSize s.val≤164 ∧
      ∀ t : Fin 40,s.val<t.val→
        pairStart s.val+pairSize s.val≤pairStart t.val := by
  decide +kernel

/-- Each aligned output uses its actual prefix inlet and reverse suffix exit.
The next forward carry satisfies its own in-range fixed-point condition.
All 304 scalar assignments are checked; none is asserted physically realizable. -/
private theorem aligned_pair_data :
    ∀ a : Fin 19,∀ b h f k : Fin 2,
      let l := (a.val+b.val)/10
      let y := (a.val+b.val)%10+(a.val+h.val)%10
      let s := 2*(a.val+l)+h.val
      let z := 2*(y+f.val)+k.val
      (y+f.val)/10=f.val →
        pairLow s≤z ∧ z<pairLow s+pairSize s := by
  decide +kernel

private theorem pair_index_bound (s t : Nat) (hs : s<40)
    (htlo : pairLow s≤t) (hthi : t<pairLow s+pairSize s) :
    pairIndex s t<164 := by
  have hi := (pair_interval_data ⟨s,hs⟩).1
  change pairStart s+pairSize s≤164 at hi
  dsimp only [pairIndex]
  omega

private theorem pair_index_injective (s t u v : Nat)
    (hs : s<40) (hu : u<40)
    (htlo : pairLow s≤t) (hthi : t<pairLow s+pairSize s)
    (hvlo : pairLow u≤v) (hvhi : v<pairLow u+pairSize u)
    (he : pairIndex s t=pairIndex u v) : s=u ∧ t=v := by
  have equal : s=u := by
    by_cases less : s<u
    · have sep := (pair_interval_data ⟨s,hs⟩).2 ⟨u,hu⟩ less
      change pairStart s+pairSize s≤pairStart u at sep
      dsimp only [pairIndex] at he
      omega
    · by_cases greater : u<s
      · have sep := (pair_interval_data ⟨u,hu⟩).2 ⟨s,hs⟩ greater
        change pairStart u+pairSize u≤pairStart s at sep
        dsimp only [pairIndex] at he
        omega
      · omega
  subst u
  refine ⟨rfl,?_⟩
  dsimp only [pairIndex] at he
  omega

/-- The six moving odd frames in a period of 38 odd/even pairs. -/
private def pairGood (i : Nat) : Prop :=
  i%38≠3 ∧ i%38≠7 ∧ i%38≠18 ∧ i%38≠22 ∧ i%38≠26 ∧ i%38≠37

private instance pairGood_decidable (i : Nat) : Decidable (pairGood i) := by
  unfold pairGood
  infer_instance

private theorem paired_frames : ∀ i : Fin 114,
    (tableFrame ((2*i.val+1)%76)).highLeft0=[] ∧
      (pairGood i.val→(tableFrame ((2*i.val+1)%76)).targetLeft=[]) := by
  decide +kernel

private theorem clock_cover : ∀ t : Fin 228,∃ i : Fin 114,
    t.val=2*i.val+1 ∨ t.val=(2*i.val+2)%228 := by
  intro t
  have ht : t.val<228 := t.isLt
  by_cases hz : t.val=0
  · refine ⟨⟨113,by decide⟩,Or.inr ?_⟩
    change t.val=0
    exact hz
  · by_cases odd : t.val%2=1
    · refine ⟨⟨t.val/2,by omega⟩,Or.inl ?_⟩
      change t.val=2*(t.val/2)+1
      omega
    · have even : t.val%2=0 := by omega
      refine ⟨⟨t.val/2-1,by omega⟩,Or.inr ?_⟩
      change t.val=(2*(t.val/2-1)+2)%228
      have heq : 2*(t.val/2-1)+2=t.val := by omega
      rw [heq,Nat.mod_eq_of_lt ht]

private theorem actual_pair_interval
    (R : Nat → List Nat) (rotation p i : Nat) (h : Right228 R rotation)
    (hp : p<(R 0).length) (hi : i<114) (hg : pairGood i) :
    pairLow (cutSymbol R rotation p (2*i+1))≤
      cutSymbol R rotation p ((2*i+2)%228) ∧
    cutSymbol R rotation p ((2*i+2)%228)<
      pairLow (cutSymbol R rotation p (2*i+1))+
        pairSize (cutSymbol R rotation p (2*i+1)) := by
  let t := 2*i+1
  let n := (2*i+2)%228
  have ht : t<228 := by dsimp only [t]; omega
  have hn : n<228 := Nat.mod_lt _ (by decide)
  have hpt : p<(R t).length := by rw [common_width R rotation h t ht]; exact hp
  have hpn : p<(R n).length := by rw [common_width R rotation h n hn]; exact hp
  have ha := getD_bound (R t) (row_bound R rotation t h ht) p
  have hb := take_exit_bound R rotation p t h ht
  have hh : highAt R p t≤1 := suffix_exit_bound R rotation p t h ht
  have hf : lowAt R rotation p n≤1 := prefix_exit_bound R rotation p n h hn
  have hk : highAt R p n≤1 := suffix_exit_bound R rotation p n h hn
  have out := aligned_cell R rotation p t h ht hpt
    (paired_frames ⟨i,hi⟩).1 ((paired_frames ⟨i,hi⟩).2 hg)
  have fixed := low_fixed R rotation p n h hn hpn
  have through := through_cut (R t) p (sixCarry rotation t) hpt
  have scalar := aligned_pair_data
    ⟨(R t).getD p 0,by omega⟩
    ⟨exitCarry ((R t).take p) (sixCarry rotation t),by omega⟩
    ⟨highAt R p t,by omega⟩
    ⟨lowAt R rotation p n,by omega⟩
    ⟨highAt R p n,by omega⟩
  have out' : (R n).getD p 0 =
      ((R t).getD p 0+exitCarry ((R t).take p) (sixCarry rotation t))%10+
        ((R t).getD p 0+highAt R p t)%10 := by
    exact out
  have scalar' := scalar (by rw [←out']; exact fixed)
  have sourceSymbol : cutSymbol R rotation p t=
      2*((R t).getD p 0+
        ((R t).getD p 0+exitCarry ((R t).take p) (sixCarry rotation t))/10)+
        highAt R p t := by
    dsimp only [cutSymbol,lowAt]
    rw [through]
  have targetSymbol : cutSymbol R rotation p n=
      2*((((R t).getD p 0+exitCarry ((R t).take p) (sixCarry rotation t))%10+
        ((R t).getD p 0+highAt R p t)%10)+lowAt R rotation p n)+highAt R p n := by
    dsimp only [cutSymbol]
    rw [out']
  change pairLow (cutSymbol R rotation p t)≤cutSymbol R rotation p n ∧
    cutSymbol R rotation p n<pairLow (cutSymbol R rotation p t)+
      pairSize (cutSymbol R rotation p t)
  rw [sourceSymbol,targetSymbol]
  exact scalar'

private def blockBase (i : Nat) : Nat := if pairGood i then 164 else 1600

private def block (R : Nat → List Nat) (rotation p i : Nat) : Nat :=
  if pairGood i then
    pairIndex (cutSymbol R rotation p (2*i+1))
      (cutSymbol R rotation p ((2*i+2)%228))
  else
    cutSymbol R rotation p (2*i+1)+40*cutSymbol R rotation p ((2*i+2)%228)

private theorem symbol_valid_bound
    (R : Nat → List Nat) (rotation p t : Nat) (h : Right228 R rotation)
    (hp : p<(R 0).length) (ht : t<228) :
    cutSymbol R rotation p t<40 :=
  (right228_cut_symbol R rotation p t h ht
    (by rw [common_width R rotation h t ht]; exact hp)).1

private theorem block_bound
    (R : Nat → List Nat) (rotation p i : Nat) (h : Right228 R rotation)
    (hp : p<(R 0).length) (hi : i<114) : block R rotation p i<blockBase i := by
  have hodd := symbol_valid_bound R rotation p (2*i+1) h hp (by omega)
  have heven := symbol_valid_bound R rotation p ((2*i+2)%228) h hp
    (Nat.mod_lt _ (by decide))
  by_cases hg : pairGood i
  · obtain ⟨hlo,hhi⟩ := actual_pair_interval R rotation p i h hp hi hg
    simp only [block,blockBase,if_pos hg]
    exact pair_index_bound _ _ hodd hlo hhi
  · simp only [block,blockBase,if_neg hg]
    omega

private theorem block_injective
    (R : Nat → List Nat) (rotation p q i : Nat) (h : Right228 R rotation)
    (hp : p<(R 0).length) (hq : q<(R 0).length) (hi : i<114)
    (he : block R rotation p i=block R rotation q i) :
    cutSymbol R rotation p (2*i+1)=cutSymbol R rotation q (2*i+1) ∧
      cutSymbol R rotation p ((2*i+2)%228)=cutSymbol R rotation q ((2*i+2)%228) := by
  have hpodd := symbol_valid_bound R rotation p (2*i+1) h hp (by omega)
  have hqodd := symbol_valid_bound R rotation q (2*i+1) h hq (by omega)
  by_cases hg : pairGood i
  · obtain ⟨hpl,hph⟩ := actual_pair_interval R rotation p i h hp hi hg
    obtain ⟨hql,hqh⟩ := actual_pair_interval R rotation q i h hq hi hg
    simp only [block,if_pos hg] at he
    exact pair_index_injective _ _ _ _ hpodd hqodd hpl hph hql hqh he
  · simp only [block,if_neg hg] at he
    omega

private def capacity : Nat → Nat
  | 0 => 1
  | n+1 => blockBase n*capacity n

private def encode (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n+blockBase n*encode f n

private theorem encode_bound (n : Nat) (f : Nat → Nat) :
    (∀ t,t<n→f t<blockBase t)→encode f n<capacity n := by
  induction n with
  | zero => intro _; simp only [encode,capacity]; omega
  | succ n ih =>
    intro hf
    have he := ih (fun t ht => hf t (by omega))
    have hn := hf n (by omega)
    by_cases hg : pairGood n
    · simp only [encode,capacity,blockBase,if_pos hg] at hn ⊢
      omega
    · simp only [encode,capacity,blockBase,if_neg hg] at hn ⊢
      omega

private theorem encode_injective (n : Nat) (f g : Nat → Nat) :
    (∀ t,t<n→f t<blockBase t)→(∀ t,t<n→g t<blockBase t)→
      encode f n=encode g n→∀ t,t<n→f t=g t := by
  induction n with
  | zero => intro _ _ _ t ht; omega
  | succ n ih =>
    intro hf hg he
    have hfn := hf n (by omega)
    have hgn := hg n (by omega)
    have eq := he
    have joint : f n=g n ∧ encode f n=encode g n := by
      by_cases hp : pairGood n
      · simp only [encode,blockBase,if_pos hp] at eq hfn hgn
        omega
      · simp only [encode,blockBase,if_neg hp] at eq hfn hgn
        omega
    intro t ht
    by_cases hn : t<n
    · exact ih (fun i hi => hf i (by omega))
        (fun i hi => hg i (by omega)) joint.2 t hn
    · have htn : t=n := by omega
      subst t
      exact joint.1

private theorem capacity_exact : capacity 114=profileBound := by
  decide +kernel

private def code (R : Nat → List Nat) (rotation p : Nat) : Nat :=
  encode (block R rotation p) 114

private theorem code_bound (R : Nat → List Nat) (rotation p : Nat)
    (h : Right228 R rotation) (hp : p<(R 0).length) :
    code R rotation p<profileBound := by
  rw [←capacity_exact]
  exact encode_bound 114 _ (fun i hi => block_bound R rotation p i h hp hi)

private theorem code_eq_profiles (R : Nat → List Nat) (rotation p q : Nat)
    (h : Right228 R rotation) (hp : p<(R 0).length) (hq : q<(R 0).length)
    (he : code R rotation p=code R rotation q) :
    (∀ t,t<228→(R t).getD p 0=(R t).getD q 0) ∧
    (∀ t,t<228→
      exitCarry ((R t).take (p+1)) (sixCarry rotation t)=
        exitCarry ((R t).take (q+1)) (sixCarry rotation t)) ∧
    (∀ t,t<228→
      exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn=
        exitCarry ((R t).drop (q+1)).reverse (tableFrame (t%76)).highIn) := by
  have blocks := encode_injective 114 _ _
    (fun i hi => block_bound R rotation p i h hp hi)
    (fun i hi => block_bound R rotation q i h hq hi) he
  have symbols : ∀ t,t<228→cutSymbol R rotation p t=cutSymbol R rotation q t := by
    intro t ht
    obtain ⟨i,odd|even⟩ := clock_cover ⟨t,ht⟩
    · change t=2*i.val+1 at odd
      rw [odd]
      exact (block_injective R rotation p q i.val h hp hq i.isLt
        (blocks i.val i.isLt)).1
    · change t=(2*i.val+2)%228 at even
      rw [even]
      exact (block_injective R rotation p q i.val h hp hq i.isLt
        (blocks i.val i.isLt)).2
  have joint : ∀ t,t<228→
      (R t).getD p 0=(R t).getD q 0 ∧
      exitCarry ((R t).take (p+1)) (sixCarry rotation t)=
        exitCarry ((R t).take (q+1)) (sixCarry rotation t) ∧
      exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn=
        exitCarry ((R t).drop (q+1)).reverse (tableFrame (t%76)).highIn := by
    intro t ht
    have dp := right228_cut_symbol R rotation p t h ht
      (by rw [common_width R rotation h t ht]; exact hp)
    have dq := right228_cut_symbol R rotation q t h ht
      (by rw [common_width R rotation h t ht]; exact hq)
    have eq := symbols t ht
    exact ⟨dp.2.2.1.trans (by rw [eq]; exact dq.2.2.1.symm),
      dp.2.1.trans (by rw [eq]; exact dq.2.1.symm),
      dp.2.2.2.trans (by rw [eq]; exact dq.2.2.2.symm)⟩
  exact ⟨fun t ht => (joint t ht).1,
    fun t ht => (joint t ht).2.1,fun t ht => (joint t ht).2.2⟩

private theorem bounded_injective_length (n m : Nat) (f : Nat → Nat) :
    (∀ i,i<m→f i<n)→
      (∀ i j,i<m→j<m→f i=f j→i=j)→m≤n := by
  classical
  induction n generalizing m f with
  | zero =>
    intro hb _hi
    by_cases hm : m=0
    · omega
    · have hz := hb 0 (by omega)
      omega
  | succ n ih =>
    intro hb hi
    by_cases he : ∃ k,k<m ∧ f k=n
    · obtain ⟨k,hk,hkn⟩ := he
      let skipIndex := fun j : Nat => if j<k then j else j+1
      have index_range : ∀ j,j<m-1→skipIndex j<m := by
        intro j hj
        dsimp only [skipIndex]
        split <;> omega
      have avoids : ∀ j,skipIndex j≠k := by
        intro j
        dsimp only [skipIndex]
        split <;> omega
      have injective : ∀ i j,skipIndex i=skipIndex j→i=j := by
        intro i j hij
        dsimp only [skipIndex] at hij
        split at hij <;> split at hij <;> omega
      have smaller : m-1≤n := by
        apply ih (m-1) (fun j => f (skipIndex j))
        · intro j hj
          have hjb := hb (skipIndex j) (index_range j hj)
          have hne : f (skipIndex j)≠n := by
            intro eq
            have same := hi (skipIndex j) k (index_range j hj) hk (eq.trans hkn.symm)
            exact avoids j same
          omega
        · intro i j hi' hj' eq
          exact injective i j
            (hi (skipIndex i) (skipIndex j) (index_range i hi') (index_range j hj') eq)
      omega
    · have smaller : m≤n := by
        apply ih m f
        · intro i hi'
          have hib := hb i hi'
          have hne : f i≠n := by
            intro eq
            exact he ⟨i,hi',eq⟩
          omega
        · exact hi
      omega

theorem right228_minimal_width_bound
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (hmin : ∀ S : Nat → List Nat,Right228 S rotation→(R 0).length≤(S 0).length) :
    ∀ t,t<228→(R t).length≤profileBound := by
  have width := common_width R rotation h
  have separated : ∀ p q,p<q→q<(R 0).length→
      code R rotation p=code R rotation q→False := by
    intro p q hpq hq he
    exact right228_minimal_profiles_distinct R rotation p q h hmin hpq
      (fun t ht => by rw [width t ht]; exact hq)
      (code_eq_profiles R rotation p q h (by omega) hq he)
  have inj : ∀ p q,p<(R 0).length→q<(R 0).length→
      code R rotation p=code R rotation q→p=q := by
    intro p q hp hq he
    by_cases hpq : p<q
    · exact False.elim (separated p q hpq hq he)
    · by_cases hqp : q<p
      · exact False.elim (separated q p hqp hp he.symm)
      · omega
  have bound := bounded_injective_length profileBound (R 0).length
    (code R rotation) (fun p hp => code_bound R rotation p h hp) inj
  intro t ht
  rw [width t ht]
  exact bound

private theorem finite_minimum (P : Nat → Prop) (n : Nat) :
    (∃ k,k≤n ∧ P k)→∃ m,P m ∧ ∀ k,P k→m≤k := by
  classical
  induction n with
  | zero =>
    intro hex
    obtain ⟨k,hk,hp⟩ := hex
    have hk0 : k=0 := by omega
    subst k
    exact ⟨0,hp,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    intro hex
    by_cases smaller : ∃ k,k≤n ∧ P k
    · exact ih smaller
    · obtain ⟨k,hk,hp⟩ := hex
      have hkn : k=n+1 := by
        by_cases hle : k≤n
        · exact False.elim (smaller ⟨k,hle,hp⟩)
        · omega
      refine ⟨k,hp,?_⟩
      intro j hj
      by_cases hjn : j≤n
      · exact False.elim (smaller ⟨j,hjn,hj⟩)
      · omega

private theorem minimal_row_witness (P : (Nat → List Nat) → Prop)
    (R : Nat → List Nat) (hR : P R) :
    ∃ S,P S ∧ ∀ T,P T→(S 0).length≤(T 0).length := by
  obtain ⟨m,hm,hmin⟩ := finite_minimum
    (fun n => ∃ S,P S ∧ (S 0).length=n) (R 0).length
    ⟨(R 0).length,Nat.le_refl _,R,hR,rfl⟩
  obtain ⟨S,hS,hs⟩ := hm
  refine ⟨S,hS,?_⟩
  intro T ht
  rw [hs]
  exact hmin (T 0).length ⟨T,ht,rfl⟩

theorem right228_bounded_witness
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation) :
    ∃ S,Right228 S rotation ∧
      (∀ t,t<228→(S t).length≤profileBound) ∧
      (∀ t,t<228→(S t).length≤(R t).length) := by
  obtain ⟨S,hS,hmin⟩ := minimal_row_witness (fun T => Right228 T rotation) R h
  refine ⟨S,hS,right228_minimal_width_bound S rotation hS hmin,?_⟩
  intro t ht
  rw [common_width S rotation hS t ht,common_width R rotation h t ht]
  exact hmin R h

theorem right228_exists_iff_bounded (rotation : Nat) :
    (∃ R,Right228 R rotation) ↔
      ∃ R,Right228 R rotation ∧ ∀ t,t<228→(R t).length≤profileBound := by
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨S,hS,hb,_⟩ := right228_bounded_witness R rotation hR
    exact ⟨S,hS,hb⟩
  · rintro ⟨R,hR,_⟩
    exact ⟨R,hR⟩

private theorem root_mismatch_coordinate (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (hne : R 0≠R 114) :
    ∃ k,k<(R 0).length ∧ (R 0).getD k 0≠(R 114).getD k 0 := by
  classical
  apply Classical.byContradiction
  intro no
  apply hne
  apply List.ext_getElem
  · exact (common_width R rotation h 114 (by decide)).symm
  · intro k hk hj
    have eq : (R 0).getD k 0=(R 114).getD k 0 := by
      apply Classical.byContradiction
      intro different
      exact no ⟨k,hk,different⟩
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hj,Option.getD_some] using eq

private def markedCode (R : Nat → List Nat) (rotation k p : Nat) : Nat :=
  2*code R rotation p+(if p<k then 0 else 1)

private theorem marked_bound (R : Nat → List Nat) (rotation k p : Nat)
    (h : Right228 R rotation) (hp : p<(R 0).length) : markedCode R rotation k p<2*profileBound := by
  have hc := code_bound R rotation p h hp
  dsimp only [markedCode]
  split <;> omega

private theorem marked_eq (R : Nat → List Nat) (rotation k p q : Nat)
    (he : markedCode R rotation k p=markedCode R rotation k q) :
    code R rotation p=code R rotation q ∧ (q<k ∨ k≤p) := by
  dsimp only [markedCode] at he
  by_cases hp : p<k <;> by_cases hq : q<k <;>
    simp only [hp,hq,ite_true,ite_false] at he <;> omega

theorem right228_non114_minimal_width_bound
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (hne : R 0≠R 114)
    (hmin : ∀ S : Nat → List Nat,Right228 S rotation→S 0≠S 114→
      (R 0).length≤(S 0).length) :
    ∀ t,t<228→(R t).length≤2*profileBound := by
  obtain ⟨k,_hk,hdiff⟩ := root_mismatch_coordinate R rotation h hne
  have width := common_width R rotation h
  have separated : ∀ p q,p<q→q<(R 0).length→
      markedCode R rotation k p=markedCode R rotation k q→False := by
    intro p q hpq hq he
    obtain ⟨hc,hsafe⟩ := marked_eq R rotation k p q he
    obtain ⟨hcoeff,hlow,hhigh⟩ := code_eq_profiles R rotation p q h (by omega) hq hc
    have allwidth : ∀ t,t<228→q<(R t).length := by
      intro t ht
      rw [width t ht]
      exact hq
    obtain ⟨shorter,strict⟩ := right228_erase_equal_cut_profiles R rotation p q h
      hpq allwidth hcoeff hlow hhigh
    have remains := N76RightFiniteModel.erase_preserves_root_mismatch R p q k hpq
      (allwidth 0 (by decide)) (allwidth 114 (by decide)) hsafe hdiff
    have minimal := hmin (fun t => (R t).take (p+1)++(R t).drop (q+1))
      shorter remains
    have smaller := strict 0 (by decide)
    change (R 0).length≤((R 0).take (p+1)++(R 0).drop (q+1)).length at minimal
    omega
  have inj : ∀ p q,p<(R 0).length→q<(R 0).length→
      markedCode R rotation k p=markedCode R rotation k q→p=q := by
    intro p q hp hq he
    by_cases hpq : p<q
    · exact False.elim (separated p q hpq hq he)
    · by_cases hqp : q<p
      · exact False.elim (separated q p hqp hp he.symm)
      · omega
  have bound := bounded_injective_length (2*profileBound) (R 0).length
    (markedCode R rotation k) (fun p hp => marked_bound R rotation k p h hp) inj
  intro t ht
  rw [width t ht]
  exact bound

theorem right228_non114_bounded_witness
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (hne : R 0≠R 114) :
    ∃ S,Right228 S rotation ∧ S 0≠S 114 ∧
      (∀ t,t<228→(S t).length≤2*profileBound) ∧
      (∀ t,t<228→(S t).length≤(R t).length) := by
  obtain ⟨S,⟨hS,hneS⟩,hmin⟩ :=
    minimal_row_witness (fun T => Right228 T rotation ∧ T 0≠T 114) R ⟨h,hne⟩
  refine ⟨S,hS,hneS,right228_non114_minimal_width_bound S rotation hS hneS
    (fun T ht hn => hmin T ⟨ht,hn⟩),?_⟩
  intro t ht
  rw [common_width S rotation hS t ht,common_width R rotation h t ht]
  exact hmin R ⟨h,hne⟩

theorem right228_non114_exists_iff_bounded (rotation : Nat) :
    (∃ R,Right228 R rotation ∧ R 0≠R 114) ↔
      ∃ R,Right228 R rotation ∧ R 0≠R 114 ∧
        ∀ t,t<228→(R t).length≤2*profileBound := by
  constructor
  · rintro ⟨R,hR,hn⟩
    obtain ⟨S,hS,hne,hb,_⟩ := right228_non114_bounded_witness R rotation hR hn
    exact ⟨S,hS,hne,hb⟩
  · rintro ⟨R,hR,hn,_⟩
    exact ⟨R,hR,hn⟩

theorem right228_halves_of_bounded_root_equality (rotation : Nat)
    (hsmall : ∀ S : Nat → List Nat,Right228 S rotation→
      (S 0).length≤2*profileBound→S 0=S 114)
    (R : Nat → List Nat) (h : Right228 R rotation) :
    Right114 R rotation ∧ ∀ t,t<114→R t=R (t+114) := by
  have he : R 0=R 114 := by
    apply Classical.byContradiction
    intro different
    obtain ⟨S,hS,hne,hb,_⟩ := right228_non114_bounded_witness R rotation h different
    exact hne (hsmall S hS (hb 0 (by decide)))
  exact ⟨right114_of_middle_eq R rotation h he,
    right228_halves_of_root_eq R rotation h he⟩

#print axioms right228_cut_symbol
#print axioms right228_minimal_width_bound
#print axioms right228_bounded_witness
#print axioms right228_exists_iff_bounded
#print axioms right228_non114_minimal_width_bound
#print axioms right228_non114_bounded_witness
#print axioms right228_non114_exists_iff_bounded
#print axioms right228_halves_of_bounded_root_equality
end N76RightVerticalProfileBound
