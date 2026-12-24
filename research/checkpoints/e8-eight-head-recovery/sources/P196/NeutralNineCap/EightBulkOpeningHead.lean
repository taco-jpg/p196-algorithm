import P196.NeutralNineCap.EightBulkSuccessor
import P196.NeutralNineCap.EightBulkOpeningHeadArithmetic

/-! The first actual moving crop forces the free right-cap head throughout
the opening eight edges of the known eight-cell band. All cap words are
independently indexed; no return or shortened cap period is assumed.
The reverse carry always belongs to the same source tail and physical
high inlet. Existing all-phase width transport supplies nonemptiness.
-/
namespace NeutralNineCap.EightBulkOpeningHead

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkOpeningHeadArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/- These eight schedule facts inspect only existing frames and words.
The normalizer calculation below has just38 head/tail-carry pairs. -/
private theorem source_fields : ∀ t : Fin 8,
    word t.val=word (t.val%2) ∧
    (rightFrameAt t.val).lowIn=(rightFrameAt (t.val%2)).lowIn ∧
    (rightFrameAt t.val).highLeft0=(rightFrameAt (t.val%2)).highLeft0 ∧
    (rightFrameAt t.val).highLeft1=(rightFrameAt (t.val%2)).highLeft1 ∧
    (rightFrameAt t.val).highIn≤1 ∧ (word t.val).length=8 := by
  decide +kernel

private theorem nonmoving_fields : ∀ t : Fin 7,
    (rightFrameAt t.val).targetLeft=[] ∧
    word (t.val+1)=word (1-t.val%2) ∧ (word (t.val+1)).length=8 := by
  decide +kernel

private theorem even_prefix_table : ∀ x : Fin 19, ∀ c : Fin 2,
    (prefixFrame (rightFrameAt 0) (word 0++[x.val]) c.val).getD 7 0
      =4+(x.val+c.val)/10 ∧
    (prefixFrame (rightFrameAt 0) (word 0++[x.val]) c.val).getD 8 0
      =(x.val+1)%10+(9+(x.val+c.val)/10)%10 := by
  decide +kernel

private theorem odd_prefix_table : ∀ x : Fin 19, ∀ c : Fin 2,
    (prefixFrame (rightFrameAt 1) (word 1++[x.val]) c.val).getD 7 0
      =8+(x.val+c.val)/10 ∧
    (prefixFrame (rightFrameAt 1) (word 1++[x.val]) c.val).getD 8 0
      =x.val%10+(x.val+c.val)%10 := by
  decide +kernel

private theorem take_eight_append (W : List Nat) (hW : W.length=8)
    (y : Nat) (U V : List Nat) :
    ((W++(y::U))++V).take 9=W++[y] := by
  have he : (W++(y::U))++V=(W++[y])++(U++V) := by
    simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
  have hl : (W++[y]).length=9 := by simp [hW]
  rw [he,List.take_append_of_le_length (by omega)]
  exact List.take_of_length_le (by omega)

private theorem source_bounds (t : Fin 8) (x : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt t.val) (word t.val++(x::T)) Z) :
    x<19 ∧ exitCarry T.reverse (rightFrameAt t.val).highIn<2 := by
  have hx := ha.1 x (List.mem_append_right _ List.mem_cons_self)
  have hc := exit_bound T.reverse (rightFrameAt t.val).highIn
    (source_fields t).2.2.2.2.1
    (fun z hz => ha.1 z (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_reverse.mp hz))))
  omega

private theorem nonmoving_prefix (t : Fin 7) (x y : Nat) (T U : List Nat)
    (ha : Accept (rightFrameAt t.val) (word t.val++(x::T))
      (word (t.val+1)++(y::U))) :
    prefixFrame (rightFrameAt (t.val%2)) (word (t.val%2)++[x])
      (exitCarry T.reverse (rightFrameAt t.val).highIn)
      =word (1-t.val%2)++[y] := by
  rcases source_fields ⟨t.val,by omega⟩ with ⟨hw,hl,h0,h1,_,hn⟩
  rcases nonmoving_fields t with ⟨hleft,hnext,hlen⟩
  have hi : (word t.val++[x])++T=word t.val++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt t.val) (word t.val++[x]) T
  rw [hi,ha.2.2.1] at hp
  simp only [List.length_append,List.length_singleton,hn,hleft,List.nil_append] at hp
  rw [take_eight_append _ hlen] at hp
  simpa only [prefixFrame,hw,hl,h0,h1,hnext] using hp.symm

private theorem even_edge_back (t : Fin 7) (ht : t.val%2=0)
    (x y : Nat) (T U : List Nat)
    (ha : Accept (rightFrameAt t.val) (word t.val++(x::T))
      (word (t.val+1)++(y::U))) (hy : y=10) : x=0 := by
  let c := exitCarry T.reverse (rightFrameAt t.val).highIn
  have hb := source_bounds ⟨t.val,by omega⟩ x T _ ha
  have hp := nonmoving_prefix t x y T U ha
  rw [ht] at hp
  change prefixFrame (rightFrameAt 0) (word 0++[x]) c=word 1++[y] at hp
  have h7 : (prefixFrame (rightFrameAt 0) (word 0++[x]) c).getD 7 0=4 := by
    rw [hp]; rfl
  have h8 : (prefixFrame (rightFrameAt 0) (word 0++[x]) c).getD 8 0=y := by
    rw [hp]; rfl
  have hf := even_prefix_table ⟨x,hb.1⟩ ⟨c,hb.2⟩
  dsimp only at hf
  have hk : (x+c)/10=0 := by omega
  have hu : y=9+(x+1)%10 := by
    have hh := hf.2
    rw [hk] at hh
    omega
  exact even_back_zero x c y hb.1 hb.2 hk hu hy

private theorem odd_edge_back (t : Fin 7) (ht : t.val%2=1)
    (x y : Nat) (T U : List Nat)
    (ha : Accept (rightFrameAt t.val) (word t.val++(x::T))
      (word (t.val+1)++(y::U))) (hy : y=0) :
    x=10 ∧ exitCarry T.reverse (rightFrameAt t.val).highIn=0 := by
  let c := exitCarry T.reverse (rightFrameAt t.val).highIn
  have hb := source_bounds ⟨t.val,by omega⟩ x T _ ha
  have hp := nonmoving_prefix t x y T U ha
  rw [ht] at hp
  change prefixFrame (rightFrameAt 1) (word 1++[x]) c=word 0++[y] at hp
  have h7 : (prefixFrame (rightFrameAt 1) (word 1++[x]) c).getD 7 0=9 := by
    rw [hp]; rfl
  have h8 : (prefixFrame (rightFrameAt 1) (word 1++[x]) c).getD 8 0=y := by
    rw [hp]; rfl
  have hf := odd_prefix_table ⟨x,hb.1⟩ ⟨c,hb.2⟩
  dsimp only at hf
  have hk : (x+c)/10=1 := by omega
  have hv : y=x%10+(x+c)%10 := by omega
  exact odd_back_zero x c y hb.1 hb.2 hk hv hy

/- At the first crop, the actual synthetic target prefix is A++[0].
The physical phase7 targetLeft[17] is not substituted for this interface. -/
private theorem crop_head (x : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt 7) (word 7++(x::T)) (word 8++Z)) :
    x=10 ∧ exitCarry T.reverse (rightFrameAt 7).highIn=0 := by
  let c := exitCarry T.reverse (rightFrameAt 7).highIn
  have hb := source_bounds (7 : Fin 8) x T _ ha
  have hi : (word 7++[x])++T=word 7++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt 7) (word 7++[x]) T
  rw [hi,ha.2.2.1] at hp
  have hlen : (word 7++[x]).length=9 := by rfl
  rw [hlen] at hp
  have hc : ((rightFrameAt 7).targetLeft++(word 8++Z)++
      (rightFrameAt 7).targetRight).take 9=word 0++[0] := by rfl
  rw [hc] at hp
  have he : prefixFrame (rightFrameAt 1) (word 1++[x]) c=word 0++[0] := hp.symm
  have h7 : (prefixFrame (rightFrameAt 1) (word 1++[x]) c).getD 7 0=9 := by
    rw [he]; rfl
  have h8 : (prefixFrame (rightFrameAt 1) (word 1++[x]) c).getD 8 0=0 := by
    rw [he]; rfl
  have hf := odd_prefix_table ⟨x,hb.1⟩ ⟨c,hb.2⟩
  dsimp only at hf
  have hk : (x+c)/10=1 := by omega
  have hv : 0=x%10+(x+c)%10 := by omega
  exact odd_back_zero x c 0 hb.1 hb.2 hk hv rfl

/-- Eight consecutive full accepted edges force the opening cap heads
0,10,0,10,0,10,0,10 and the actual odd-source tail carries0.
Only positive root width is assumed; width transport and every source
and target remain those of the original moving-frame acceptance relation. -/
theorem opening_heads_and_odd_carries (R : Nat → List Nat)
    (h : ∀ t, t<8 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)))
    (hpos : 0<(R 0).length) : ∀ i : Fin 4,
    (R (2*i.val)).headD 0=0 ∧ (R (2*i.val+1)).headD 0=10 ∧
    exitCarry (R (2*i.val+1)).tail.reverse
      (rightFrameAt (2*i.val+1)).highIn=0 := by
  have widths : ∀ t, t≤8 → (R t).length=(R 0).length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hn : EightBulkRotation.next t=t+1 := by
          unfold EightBulkRotation.next
          omega
        have ha : Accept (rightFrameAt t) (word t++R t)
            (word (EightBulkRotation.next t)++R (t+1)) := by
          simpa only [hn] using h t (by omega)
        exact (EightBulkSmallCaps.accepted_cap_length_all t _ _ ha).trans (ih (by omega))
  let x : Nat → Nat := fun t => (R t).headD 0
  let T : Nat → List Nat := fun t => (R t).tail
  have rows : ∀ t, t<8 → R t=x t::T t := by
    intro t ht
    have hw := widths t (by omega)
    cases he : R t with
    | nil => simp only [he,List.length_nil] at hw; omega
    | cons a U => simp only [x,T,he,List.headD_cons,List.tail_cons]
  have edges (t : Fin 7) : Accept (rightFrameAt t.val)
      (word t.val++(x t.val::T t.val))
      (word (t.val+1)++(x (t.val+1)::T (t.val+1))) := by
    simpa only [rows t.val (by omega),rows (t.val+1) (by omega)] using h t.val (by omega)
  have h7 := crop_head (x 7) (T 7) (R 8) (by
    simpa only [rows 7 (by decide)] using h 7 (by decide))
  have h6 := even_edge_back (6 : Fin 7) (by decide) _ _ _ _ (edges 6) h7.1
  have h5 := odd_edge_back (5 : Fin 7) (by decide) _ _ _ _ (edges 5) h6
  have h4 := even_edge_back (4 : Fin 7) (by decide) _ _ _ _ (edges 4) h5.1
  have h3 := odd_edge_back (3 : Fin 7) (by decide) _ _ _ _ (edges 3) h4
  have h2 := even_edge_back (2 : Fin 7) (by decide) _ _ _ _ (edges 2) h3.1
  have h1 := odd_edge_back (1 : Fin 7) (by decide) _ _ _ _ (edges 1) h2
  have h0 := even_edge_back (0 : Fin 7) (by decide) _ _ _ _ (edges 0) h1.1
  intro i
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases hi with hi|hi|hi|hi
  · simpa [hi,x,T] using And.intro h0 (And.intro h1.1 h1.2)
  · simpa [hi,x,T] using And.intro h2 (And.intro h3.1 h3.2)
  · simpa [hi,x,T] using And.intro h4 (And.intro h5.1 h5.2)
  · simpa [hi,x,T] using And.intro h6 (And.intro h7.1 h7.2)

/-- In particular, a positive-width right cap surviving the actual first
eight edges starts with coefficient0. This is not an existence claim. -/
theorem opening_head_zero (R : Nat → List Nat)
    (h : ∀ t, t<8 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)))
    (hpos : 0<(R 0).length) : (R 0).headD 0=0 :=
  (opening_heads_and_odd_carries R h hpos (0 : Fin 4)).1

#print axioms opening_heads_and_odd_carries
#print axioms opening_head_zero

end NeutralNineCap.EightBulkOpeningHead
