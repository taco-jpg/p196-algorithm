import P196.UniformCapGluing.Collar
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED.
One-direction carry-history observability for the original cyclic right cap.
The input is two complete Right228 streams with the same rotation. Only their
forward carry words are assumed equal. The reverse exits used below are the
actual exits of the same words, fixed at the two-cell collar by six_reset.
No common width, independent reverse history, or finite width bound is assumed.
-/
namespace N76RightForwardHistory
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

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

private theorem window_shifted_cons (a : Nat) (A : List Nat)
    (l h b : Nat) (L R : List Nat) :
    window (a::A) l h L [b] R =
      ((a+l)%10+b) ::
        window A ((a+l)/10) h L [(a+exitCarry A.reverse h)%10] R := by
  simp only [window,digits,reverse_digits_cons,List.cons_append,
    List.nil_append,List.zipWith_cons_cons]

private theorem trace_cons_same (a b l : Nat) (A B : List Nat)
    (ht : trace (a::A) l=trace (b::B) l) :
    (a+l)/10=(b+l)/10 ∧
      trace A ((a+l)/10)=trace B ((a+l)/10) := by
  change l::trace A ((a+l)/10)=l::trace B ((b+l)/10) at ht
  have tailEq := (List.cons.inj ht).2
  have quotientEq := congrArg (fun V : List Nat => V.headD 0) tailEq
  simp only [trace_head] at quotientEq
  refine ⟨quotientEq,?_⟩
  simpa only [quotientEq] using tailEq

private theorem aligned_scalar (a b l e f : Nat)
    (he : e≤1) (hf : f≤1)
    (hl : (a+l)/10=(b+l)/10)
    (hr : (a+e)/10=(b+f)/10)
    (ho : (a+l)%10+(a+e)%10=(b+l)%10+(b+f)%10) :
    a=b ∧ e=f := by
  omega

private theorem shifted_scalar (a b l e f u v : Nat)
    (he : e≤1) (hf : f≤1)
    (hl : (a+l)/10=(b+l)/10)
    (hb : u+(b+f)/10=v+(a+e)/10)
    (ho : (a+l)%10+u=(b+l)%10+v) :
    a=b ∧ u=v ∧ (a+e)%10+f=(b+f)%10+e := by
  have coefficientEq : a=b := by omega
  subst b
  have quotientEq : (a+e)/10=(a+f)/10 := by omega
  refine ⟨rfl,?_,?_⟩ <;> omega

/-- Aligned output-prefix equality pulls back under one forward carry word
and the actual reverse exit, including empty and exhausted source words. -/
private theorem aligned_prefix_pullback
    (A B : List Nat) (l h n : Nat) (LA LB RA RB : List Nat)
    (hh : h≤1)
    (hA : ∀ x∈A,x≤18) (hB : ∀ x∈B,x≤18)
    (ht : trace A l=trace B l)
    (he : exitCarry A.reverse h=exitCarry B.reverse h)
    (hw : (window A l h LA [] RA).take n =
      (window B l h LB [] RB).take n) :
    A.take n=B.take n := by
  induction n generalizing A B l with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil =>
      cases B with
      | nil => rfl
      | cons b B =>
        have lengths := congrArg List.length ht
        simp only [trace_length,List.length_nil,List.length_cons] at lengths
        omega
    | cons a A =>
      cases B with
      | nil =>
        have lengths := congrArg List.length ht
        simp only [trace_length,List.length_nil,List.length_cons] at lengths
        omega
      | cons b B =>
        have hAt : ∀ x∈A,x≤18 := fun x hx => hA x (List.mem_cons_of_mem a hx)
        have hBt : ∀ x∈B,x≤18 := fun x hx => hB x (List.mem_cons_of_mem b hx)
        have ea : exitCarry A.reverse h≤1 :=
          exit_bound A.reverse h hh (by simpa only [List.mem_reverse] using hAt)
        have eb : exitCarry B.reverse h≤1 :=
          exit_bound B.reverse h hh (by simpa only [List.mem_reverse] using hBt)
        obtain ⟨quotientEq,traceTail⟩ := trace_cons_same a b l A B ht
        have outputs :
            (a+l)%10+(a+exitCarry A.reverse h)%10 =
              (b+l)%10+(b+exitCarry B.reverse h)%10 ∧
            (window A ((a+l)/10) h LA [] RA).take n =
              (window B ((b+l)/10) h LB [] RB).take n := by
          simpa only [window_aligned_cons,List.take_succ_cons,List.cons.injEq] using hw
        have highEq : (a+exitCarry A.reverse h)/10 =
            (b+exitCarry B.reverse h)/10 := by
          simpa only [reverse_exit_cons] using he
        obtain ⟨coefficientEq,exitEq⟩ := aligned_scalar a b l
          (exitCarry A.reverse h) (exitCarry B.reverse h)
          ea eb quotientEq highEq outputs.1
        subst b
        have remaining := ih A B ((a+l)/10) hAt hBt traceTail exitEq outputs.2
        exact congrArg (List.cons a) remaining

/-- The shifted induction retains a buffer/exit balance. Equal reverse
histories are not inserted as an extra hypothesis. -/
private theorem shifted_prefix_pullback
    (A B : List Nat) (l h n u v : Nat) (LA LB RA RB : List Nat)
    (hh : h≤1)
    (hA : ∀ x∈A,x≤18) (hB : ∀ x∈B,x≤18)
    (ht : trace A l=trace B l)
    (hb : u+exitCarry B.reverse h=v+exitCarry A.reverse h)
    (hw : (window A l h LA [u] RA).take n =
      (window B l h LB [v] RB).take n) :
    A.take n=B.take n := by
  induction n generalizing A B l u v with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil =>
      cases B with
      | nil => rfl
      | cons b B =>
        have lengths := congrArg List.length ht
        simp only [trace_length,List.length_nil,List.length_cons] at lengths
        omega
    | cons a A =>
      cases B with
      | nil =>
        have lengths := congrArg List.length ht
        simp only [trace_length,List.length_nil,List.length_cons] at lengths
        omega
      | cons b B =>
        have hAt : ∀ x∈A,x≤18 := fun x hx => hA x (List.mem_cons_of_mem a hx)
        have hBt : ∀ x∈B,x≤18 := fun x hx => hB x (List.mem_cons_of_mem b hx)
        have ea : exitCarry A.reverse h≤1 :=
          exit_bound A.reverse h hh (by simpa only [List.mem_reverse] using hAt)
        have eb : exitCarry B.reverse h≤1 :=
          exit_bound B.reverse h hh (by simpa only [List.mem_reverse] using hBt)
        obtain ⟨quotientEq,traceTail⟩ := trace_cons_same a b l A B ht
        have outputs :
            (a+l)%10+u=(b+l)%10+v ∧
            (window A ((a+l)/10) h LA [(a+exitCarry A.reverse h)%10] RA).take n =
              (window B ((b+l)/10) h LB [(b+exitCarry B.reverse h)%10] RB).take n := by
          simpa only [window_shifted_cons,List.take_succ_cons,List.cons.injEq] using hw
        have bufferEq : u+(b+exitCarry B.reverse h)/10 =
            v+(a+exitCarry A.reverse h)/10 := by
          simpa only [reverse_exit_cons] using hb
        obtain ⟨coefficientEq,bufferHeadEq,nextBalance⟩ := shifted_scalar
          a b l (exitCarry A.reverse h) (exitCarry B.reverse h) u v
          ea eb quotientEq bufferEq outputs.1
        subst b
        subst v
        have remaining := ih A B ((a+l)/10)
          ((a+exitCarry A.reverse h)%10) ((a+exitCarry B.reverse h)%10)
          hAt hBt traceTail nextBalance outputs.2
        exact congrArg (List.cons a) remaining

private theorem take_append_right
    (n : Nat) (A B C : List Nat) (he : A.take n=B.take n) :
    (A++C).take n=(B++C).take n := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil =>
      cases B with
      | nil => rfl
      | cons b B => cases he
    | cons a A =>
      cases B with
      | nil => cases he
      | cons b B =>
        change a::A.take n=b::B.take n at he
        obtain ⟨headEq,tailEq⟩ := List.cons.inj he
        have remaining := ih A B tailEq
        change a::(A++C).take n=b::(B++C).take n
        rw [headEq,remaining]

private theorem take_prefixed
    (P A B C : List Nat) (n : Nat) (he : A.take n=B.take n) :
    (P++A++C).take (n+P.length)=(P++B++C).take (n+P.length) := by
  induction P with
  | nil => exact take_append_right n A B C he
  | cons p P ih =>
    have sizeEq : n+(p::P).length=Nat.succ (n+P.length) := by
      simp only [List.length_cons]
      omega
    rw [sizeEq]
    simp only [List.cons_append,List.take_succ_cons]
    exact congrArg (List.cons p) ih

private theorem take_eq_of_le
    (A B : List Nat) (n m : Nat) (hn : n≤m) (he : A.take m=B.take m) :
    A.take n=B.take n := by
  induction n generalizing A B m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have bound : n≤m := by omega
      cases A with
      | nil =>
        cases B with
        | nil => rfl
        | cons b B => cases he
      | cons a A =>
        cases B with
        | nil => cases he
        | cons b B =>
          obtain ⟨headEq,tailEq⟩ := List.cons.inj he
          have remaining := ih A B m bound tailEq
          change a::A.take n=b::B.take n
          rw [headEq,remaining]

private theorem short_high_prefix_pullback
    (A B : List Nat) (l h n k d : Nat) (LA LB RA RB : List Nat)
    (hh : h≤1) (hk : k≤1)
    (hA : ∀ x∈A,x≤18) (hB : ∀ x∈B,x≤18)
    (ht : trace A l=trace B l)
    (he : exitCarry A.reverse h=exitCarry B.reverse h)
    (hw : (window A l h LA (List.replicate k d) RA).take n =
      (window B l h LB (List.replicate k d) RB).take n) :
    A.take n=B.take n := by
  have casesK : k=0 ∨ k=1 := by omega
  rcases casesK with rfl|rfl
  · exact aligned_prefix_pullback A B l h n LA LB RA RB hh hA hB ht he hw
  · apply shifted_prefix_pullback A B l h n d d LA LB RA RB hh hA hB ht
    · omega
    · exact hw

/-- Exact target-left crop gain. Arbitrary terminal pads and all actual
reverse exits are retained. There is no source-width premise. -/
private theorem right_frame_prefix_pullback
    (f : CapFrame) (A B X Y : List Nat) (u c d v n : Nat)
    (hf : Shape f) (hc : c≤1)
    (hreset : ∀ b,b≤1→(u+b)/10=c) (hd : (u+c)%10=d)
    (hA : Accept (rightFrame f c d v) ([u,u]++A) ([v,v]++X))
    (hB : Accept (rightFrame f c d v) ([u,u]++B) ([v,v]++Y))
    (ht : trace ([u,u]++A) c=trace ([u,u]++B) c)
    (he : X.take n=Y.take n) :
    A.take (n+f.targetLeft.length)=B.take (n+f.targetLeft.length) := by
  have hAt : bounded A := fun x hx => hA.1 x (List.mem_append_right [u,u] hx)
  have hBt : bounded B := fun x hx => hB.1 x (List.mem_append_right [u,u] hx)
  have reverseA := (collar_interfaces f [] A u c d hf (by simp [bounded])
    hAt hc hreset hd).2.1
  have reverseB := (collar_interfaces f [] B u c d hf (by simp [bounded])
    hBt hc hreset hd).2.1
  let LA := if exitCarry ([u,u]++A) c=0 then f.lowHead0 else f.lowHead1
  let LB := if exitCarry ([u,u]++B) c=0 then f.lowHead0 else f.lowHead1
  let RA := if exitCarry ([u,u]++A) c=0 then f.highRight0 else f.highRight1
  let RB := if exitCarry ([u,u]++B) c=0 then f.highRight0 else f.highRight1
  have outA : window ([u,u]++A) c f.highIn LA
      (List.replicate f.highLeft0.length d) RA =
      List.replicate f.targetLeft.length v++([v,v]++X)++f.targetRight := by
    simpa only [frameWindow,rightFrame,ite_self,LA,RA] using hA.2.2.1
  have outB : window ([u,u]++B) c f.highIn LB
      (List.replicate f.highLeft0.length d) RB =
      List.replicate f.targetLeft.length v++([v,v]++Y)++f.targetRight := by
    simpa only [frameWindow,rightFrame,ite_self,LB,RB] using hB.2.2.1
  have targetEq := take_prefixed
    (List.replicate f.targetLeft.length v++[v,v]) X Y f.targetRight n he
  have targetEq' :
      (List.replicate f.targetLeft.length v++([v,v]++X)++f.targetRight).take
        (n+(f.targetLeft.length+2)) =
      (List.replicate f.targetLeft.length v++([v,v]++Y)++f.targetRight).take
        (n+(f.targetLeft.length+2)) := by
    simpa only [List.append_assoc,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil] using targetEq
  rw [←outA,←outB] at targetEq'
  have boundHigh : f.highLeft0.length≤1 := by
    have total := hf.highSum
    omega
  have sourceEq := short_high_prefix_pullback
    ([u,u]++A) ([u,u]++B) c f.highIn (n+(f.targetLeft.length+2))
    f.highLeft0.length d LA LB RA RB hf.highIn boundHigh
    hA.1 hB.1 ht (reverseA.trans reverseB.symm) targetEq'
  have sizeEq : n+(f.targetLeft.length+2)=(n+f.targetLeft.length)+2 := by omega
  rw [sizeEq] at sourceEq
  change u::u::A.take (n+f.targetLeft.length)=
    u::u::B.take (n+f.targetLeft.length) at sourceEq
  exact (List.cons.inj (List.cons.inj sourceEq).2).2

/-- A single strict backward crop gain on a finite cyclic clock forces every
prefix to agree. The induction is over arbitrary prefix length, not a cutoff. -/
private theorem cyclic_prefix_growth
    (p m : Nat) (hp : 0<p) (hm : m<p) (A B : Nat → List Nat)
    (hback : ∀ t,t<p→∀ n,
      (A ((t+1)%p)).take n=(B ((t+1)%p)).take n →
      (A t).take n=(B t).take n)
    (hgrow : ∀ n,
      (A ((m+1)%p)).take n=(B ((m+1)%p)).take n →
      (A m).take (n+1)=(B m).take (n+1)) :
    ∀ t,t<p→A t=B t := by
  have pullback : ∀ k t n,
      (A ((t+k)%p)).take n=(B ((t+k)%p)).take n →
      (A (t%p)).take n=(B (t%p)).take n := by
    intro k
    induction k with
    | zero =>
      intro t n he
      exact he
    | succ k ih =>
      intro t n he
      have indexEq : t+(k+1)=(t+1)+k := by omega
      have nextEq := ih (t+1) n (by simpa only [indexEq] using he)
      have residueEq : (t%p+1)%p=(t+1)%p := by
        simp only [Nat.add_mod,Nat.mod_mod]
      apply hback (t%p) (Nat.mod_lt _ hp) n
      simpa only [residueEq] using nextEq
  have allPrefixes : ∀ n,∀ t,t<p→(A t).take n=(B t).take n := by
    intro n
    induction n with
    | zero => intro t _; rfl
    | succ n ih =>
      have atMove := hgrow n (ih ((m+1)%p) (Nat.mod_lt _ hp))
      intro t ht
      have indexEq : t+(m+p-t)=m+p := by omega
      have residueEq : (t+(m+p-t))%p=m := by
        rw [indexEq,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,
          Nat.mod_eq_of_lt hm]
      have atTime := pullback (m+p-t) t (n+1)
        (by simpa only [residueEq] using atMove)
      simpa only [Nat.mod_eq_of_lt ht] using atTime
  intro t ht
  have result := allPrefixes ((A t).length+(B t).length) t ht
  have leftFull : (A t).take ((A t).length+(B t).length)=A t :=
    List.take_of_length_le (by omega)
  have rightFull : (B t).take ((A t).length+(B t).length)=B t :=
    List.take_of_length_le (by omega)
  rw [leftFull,rightFull] at result
  exact result

/-- For two actual closed right-cap streams, the complete forward carry
histories alone determine every row, at every finite width. -/
theorem right228_forward_history_injective
    (R S : Nat → List Nat) (rotation : Nat)
    (hR : Right228 R rotation) (hS : Right228 S rotation)
    (hcarries : ∀ t,t<228→
      trace (R t) (sixCarry rotation t)=trace (S t) (sixCarry rotation t)) :
    ∀ t : Fin 228,R t=S t := by
  have localPullback : ∀ t,t<228→∀ n,
      (R ((t+1)%228)).take n=(S ((t+1)%228)).take n →
      (R t).take (n+(tableFrame (t%76)).targetLeft.length) =
        (S t).take (n+(tableFrame (t%76)).targetLeft.length) := by
    intro t ht n he
    have carryBound : sixCarry rotation t≤1 := by
      have digitBound := six_bound rotation t
      unfold sixCarry
      omega
    have wholeTrace :
        trace ([sixValue rotation t,sixValue rotation t]++R t) (sixCarry rotation t) =
        trace ([sixValue rotation t,sixValue rotation t]++S t) (sixCarry rotation t) := by
      have prefixed := congrArg
        (fun V : List Nat => sixCarry rotation t::sixCarry rotation t::V)
        (hcarries t ht)
      simpa only [List.cons_append,List.nil_append,trace,
        six_reset rotation t (sixCarry rotation t) carryBound] using prefixed
    exact right_frame_prefix_pullback (tableFrame (t%76))
      (R t) (S t) (R ((t+1)%228)) (S ((t+1)%228))
      (sixValue rotation t) (sixCarry rotation t) (sixDigit rotation t)
      (sixValue rotation ((t+1)%228)) n
      (table_shape (t%76) (Nat.mod_lt _ (by decide))) carryBound
      (six_reset rotation t) rfl (hR t ht) (hS t ht) wholeTrace he
  have back : ∀ t,t<228→∀ n,
      (R ((t+1)%228)).take n=(S ((t+1)%228)).take n →
      (R t).take n=(S t).take n := by
    intro t ht n he
    exact take_eq_of_le (R t) (S t) n
      (n+(tableFrame (t%76)).targetLeft.length) (by omega)
      (localPullback t ht n he)
  have grow : ∀ n,(R ((7+1)%228)).take n=(S ((7+1)%228)).take n →
      (R 7).take (n+1)=(S 7).take (n+1) := by
    intro n he
    exact localPullback 7 (by decide) n he
  have allRows := cyclic_prefix_growth 228 7 (by decide) (by decide) R S back grow
  intro t
  exact allRows t t.isLt

/-- A precise all-width equivalence. Equal histories are a hypothesis to be
proved or refuted by later work; neither cap existence nor exclusion is claimed. -/
theorem right228_forward_history_iff
    (R S : Nat → List Nat) (rotation : Nat)
    (hR : Right228 R rotation) (hS : Right228 S rotation) :
    (∀ t : Fin 228,R t=S t) ↔
      (∀ t : Fin 228,
        trace (R t) (sixCarry rotation t)=trace (S t) (sixCarry rotation t)) := by
  constructor
  · intro he t
    rw [he t]
  · intro he
    exact right228_forward_history_injective R S rotation hR hS
      (fun t ht => he ⟨t,ht⟩)

private theorem six_value_shift114 (rotation t : Nat) :
    sixValue rotation ((t+114)%228)=sixValue rotation t := by
  unfold sixValue
  have indexEq : ((t+114)%228+rotation)%6=(t+rotation)%6 := by omega
  rw [indexEq]

private theorem right_frame_shift114 (t c d v : Nat) :
    rightFrame (tableFrame (((t+114)%228)%76)) c d v =
      rightFrame (tableFrame (t%76)) c d v := by
  rw [rightFrame_reduce38,rightFrame_reduce38]
  have indexEq : ((t+114)%228)%38=t%38 := by omega
  rw [indexEq]

private theorem right228_shift114
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation) :
    Right228 (fun t => R ((t+114)%228)) rotation := by
  intro t _
  have he := h ((t+114)%228) (Nat.mod_lt _ (by decide))
  have nextEq : ((t+114)%228+1)%228=((t+1)%228+114)%228 := by omega
  rw [nextEq] at he
  simp only [sixCarry,sixDigit,six_value_shift114,right_frame_shift114] at he
  exact he

/-- The conditional half-period reduction now needs only the actual forward
carry words. Their 114-periodicity is retained as an explicit premise. -/
theorem right114_of_forward_history_period
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (hcarries : ∀ t,t<114→
      trace (R t) (sixCarry rotation t)=
        trace (R (t+114)) (sixCarry rotation t)) :
    Right114 R rotation ∧ ∀ t,t<114→R t=R (t+114) := by
  have allCarries : ∀ t,t<228→
      trace (R t) (sixCarry rotation t)=
        trace (R ((t+114)%228)) (sixCarry rotation t) := by
    intro t ht
    by_cases firstHalf : t<114
    · have indexEq : (t+114)%228=t+114 := Nat.mod_eq_of_lt (by omega)
      rw [indexEq]
      exact hcarries t firstHalf
    · have previous : t-114<114 := by omega
      have indexEq : (t+114)%228=t-114 := by omega
      have returnEq : t-114+114=t := by omega
      have carryEq : sixCarry rotation (t-114)=sixCarry rotation t := by
        unfold sixCarry sixValue
        have residueEq : (t-114+rotation)%6=(t+rotation)%6 := by omega
        rw [residueEq]
      have paired := hcarries (t-114) previous
      rw [returnEq,carryEq] at paired
      rw [indexEq]
      exact paired.symm
  have rows := right228_forward_history_injective
    R (fun t => R ((t+114)%228)) rotation h
    (right228_shift114 R rotation h) allCarries
  have roots : R 0=R 114 := rows (0 : Fin 228)
  exact ⟨right114_of_middle_eq R rotation h roots,
    right228_halves_of_root_eq R rotation h roots⟩

end N76RightForwardHistory

#print axioms N76RightForwardHistory.right228_forward_history_injective
#print axioms N76RightForwardHistory.right228_forward_history_iff
#print axioms N76RightForwardHistory.right114_of_forward_history_period
