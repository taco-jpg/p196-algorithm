import P196.Boundaries.UniformCaps.UniformCapGluing.Core

/-! Exact two-edge coherence at an arbitrary interior position. Earlier
coefficients are unrestricted; both carries come from the actual words. -/
namespace N76RightInteriorCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def coeff (Q : List Nat) (k : Nat) : Nat := (Q.drop k).headD 0

private theorem reverse_digits_cons (a : Nat) (T : List Nat) (h : Nat) :
    (digits (a::T).reverse h).reverse =
      (a+exitCarry T.reverse h)%10 :: (digits T.reverse h).reverse := by
  simp [List.reverse_cons,digits_append,List.reverse_append,digits]

private theorem low_drop (P T L : List Nat) (l : Nat) :
    (digits (P++T) l++L).drop P.length = digits T (exitCarry P l)++L := by
  rw [digits_append,List.append_assoc]
  simpa only [digits_length,Nat.add_zero,List.drop_zero] using
    (List.drop_append (l₁:=digits P l) (l₂:=digits T (exitCarry P l)++L) 0)

private theorem high_drop (P T H R : List Nat) (h : Nat) :
    (H++(digits (P++T).reverse h).reverse++R).drop (H.length+P.length) =
      (digits T.reverse h).reverse++R := by
  have he : H++(digits (P++T).reverse h).reverse++R =
      (H++(digits P.reverse (exitCarry T.reverse h)).reverse)++
        ((digits T.reverse h).reverse++R) := by
    simp only [List.reverse_append,digits_append,List.reverse_append,List.append_assoc]
  rw [he]
  simpa only [List.length_append,List.length_reverse,digits_length,
    Nat.add_zero,List.drop_zero] using
    (List.drop_append
      (l₁:=H++(digits P.reverse (exitCarry T.reverse h)).reverse)
      (l₂:=(digits T.reverse h).reverse++R) 0)

theorem shifted_coefficient (P T L R : List Nat) (a q l h d : Nat) :
    coeff (window (P++a::q::T) l h L [d] R) (P.length+1) =
      (q+(a+exitCarry P l)/10)%10 + (a+exitCarry (q::T).reverse h)%10 := by
  have hl : (digits (P++a::q::T) l++L).drop (P.length+1) =
      digits (q::T) ((a+exitCarry P l)/10)++L := by
    simpa [List.append_assoc,exit_append,exitCarry] using low_drop (P++[a]) (q::T) L l
  have hh : ([d]++((digits (P++a::q::T).reverse h).reverse++R)).drop (P.length+1) =
      (digits (a::q::T).reverse h).reverse++R := by
    simpa [List.append_assoc,Nat.add_comm] using high_drop P (a::q::T) [d] R h
  unfold coeff window
  rw [List.drop_zipWith,hl,hh]
  simp only [digits,reverse_digits_cons,List.cons_append,List.zipWith_cons_cons,List.headD_cons]

theorem aligned_coefficients (P T L R : List Nat) (a q l h : Nat) :
    coeff (window (P++a::q::T) l h L [] R) P.length =
        (a+exitCarry P l)%10+(a+exitCarry (q::T).reverse h)%10 ∧
    coeff (window (P++a::q::T) l h L [] R) (P.length+1) =
        (q+(a+exitCarry P l)/10)%10+(q+exitCarry T.reverse h)%10 := by
  have hl := low_drop P (a::q::T) L l
  have hh : ((digits (P++a::q::T).reverse h).reverse++R).drop P.length =
      (digits (a::q::T).reverse h).reverse++R := by
    simpa using high_drop P (a::q::T) [] R h
  have hd : (window (P++a::q::T) l h L [] R).drop P.length =
      ((a+exitCarry P l)%10+(a+exitCarry (q::T).reverse h)%10)::
      ((q+(a+exitCarry P l)/10)%10+(q+exitCarry T.reverse h)%10)::
      List.zipWith (·+·) (digits T ((q+(a+exitCarry P l)/10)/10)++L)
        ((digits T.reverse h).reverse++R) := by
    unfold window
    simp only [List.nil_append,List.drop_zipWith]
    rw [hl,hh]
    simp only [digits,reverse_digits_cons,List.cons_append,List.zipWith_cons_cons]
  constructor
  · simp only [coeff,hd,List.headD_cons]
  · simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]

private theorem coeff_append (A B : List Nat) (k : Nat) (hk : k<A.length) :
    coeff (A++B) k=coeff A k := by
  induction A generalizing k with
  | nil => simp at hk
  | cons a A ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have h : k<A.length := by simpa using hk
      simpa only [coeff,List.cons_append,List.drop_succ_cons] using ih k h

private theorem bounded_prefix (P T : List Nat) (hb : bounded (P++T)) : bounded P := by
  intro x hx
  exact hb x (List.mem_append_left _ hx)

private theorem bounded_suffix (P T : List Nat) (hb : bounded (P++T)) : bounded T := by
  intro x hx
  exact hb x (List.mem_append_right _ hx)

private theorem bounded_reverse (T : List Nat) (hb : bounded T) : bounded T.reverse := by
  intro x hx
  exact hb x (List.mem_reverse.mp hx)

theorem doubled_digit_carries_zero (a l r : Nat) (hl : l≤1) (hr : r≤1)
    (he : (a+l)%10+(a+r)%10=2*a) : a<10 ∧ l=0 ∧ r=0 := by
  omega

/-- Zero in the following output column restricts the source coefficient
to three values on any actual high stationary right frame. -/
theorem high_stationary_zero_source (f : CapFrame) (P T Z : List Nat)
    (a q c d v : Nat) (hhi : f.highIn≤1)
    (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=0)
    (hz : P.length+1<Z.length) (hzero : coeff Z (P.length+1)=0)
    (hcap : Accept (rightFrame f c d v) (P++a::q::T) Z) :
    a=0 ∨ a=9 ∨ a=10 := by
  have hb := bounded_suffix P (a::q::T) hcap.1
  have ha : a≤18 := hb a (by simp)
  have hbq : bounded (q::T) := fun x hx => hb x (List.mem_cons_of_mem a hx)
  have hcarry : exitCarry (q::T).reverse f.highIn≤1 :=
    exit_bound _ _ hhi (bounded_reverse _ hbq)
  have hraw : frameWindow (rightFrame f c d v) (P++a::q::T) =
      window (P++a::q::T) c f.highIn
        (loPad (rightFrame f c d v) (P++a::q::T)) [d]
        (endPad (rightFrame f c d v) (P++a::q::T)) := by
    simp [frameWindow,rightFrame,loPad,endPad,hH]
  have he := congrArg (fun W => coeff W (P.length+1)) hcap.2.2.1
  dsimp only at he
  rw [hraw,shifted_coefficient] at he
  simp only [rightFrame,hM,List.replicate_zero,List.nil_append] at he
  rw [coeff_append _ _ _ hz,hzero] at he
  omega

/-- On any actual low moving right frame, an exactly doubled coefficient
followed by zero forces the following source coefficient to be zero.
There is no small-value assumption on the doubled source coefficient. -/
theorem low_moving_source_zero (f : CapFrame) (P T Z : List Nat)
    (a q c d v n : Nat) (hlen : P.length=n+1)
    (hc : c≤1) (hhi : f.highIn≤1)
    (hH : f.highLeft0.length=0) (hM : f.targetLeft.length=1)
    (hz : n+1<Z.length)
    (hdouble : coeff Z n=2*a) (hzero : coeff Z (n+1)=0)
    (hcap : Accept (rightFrame f c d v) (P++a::q::T) Z) : q=0 := by
  have hp := bounded_prefix P (a::q::T) hcap.1
  have ht := bounded_suffix P (a::q::T) hcap.1
  have hqt : bounded (q::T) := fun x hx => ht x (List.mem_cons_of_mem a hx)
  have hT : bounded T := fun x hx => hqt x (List.mem_cons_of_mem q hx)
  have hl : exitCarry P c≤1 := exit_bound _ _ hc hp
  have hr : exitCarry (q::T).reverse f.highIn≤1 :=
    exit_bound _ _ hhi (bounded_reverse _ hqt)
  have hg : exitCarry T.reverse f.highIn≤1 :=
    exit_bound _ _ hhi (bounded_reverse _ hT)
  have hq : q≤18 := hqt q (by simp)
  have hraw : frameWindow (rightFrame f c d v) (P++a::q::T) =
      window (P++a::q::T) c f.highIn
        (loPad (rightFrame f c d v) (P++a::q::T)) []
        (endPad (rightFrame f c d v) (P++a::q::T)) := by
    simp [frameWindow,rightFrame,loPad,endPad,hH]
  have hpair := aligned_coefficients P T
    (loPad (rightFrame f c d v) (P++a::q::T))
    (endPad (rightFrame f c d v) (P++a::q::T)) a q c f.highIn
  have he0 := congrArg (fun W => coeff W P.length) hcap.2.2.1
  have he1 := congrArg (fun W => coeff W (P.length+1)) hcap.2.2.1
  dsimp only at he0 he1
  rw [hraw,hpair.1] at he0
  rw [hraw,hpair.2] at he1
  simp only [rightFrame,hM,List.replicate_succ,List.replicate_zero,List.cons_append,
    List.nil_append,hlen,coeff,List.drop_succ_cons] at he0 he1
  change (a+exitCarry P c)%10+(a+exitCarry (q::T).reverse f.highIn)%10 =
    coeff (Z++f.targetRight) n at he0
  change (q+(a+exitCarry P c)/10)%10+(q+exitCarry T.reverse f.highIn)%10 =
    coeff (Z++f.targetRight) (n+1) at he1
  rw [coeff_append _ _ _ (by omega),hdouble] at he0
  rw [coeff_append _ _ _ hz,hzero] at he1
  have hzcarry := doubled_digit_carries_zero a (exitCarry P c)
    (exitCarry (q::T).reverse f.highIn) hl hr he0
  have hrc : exitCarry (q::T).reverse f.highIn=
      (q+exitCarry T.reverse f.highIn)/10 := by
    rw [List.reverse_cons,exit_append]
    rfl
  rw [hzcarry.2.1] at he1
  have had : a/10=0 := Nat.div_eq_of_lt hzcarry.1
  simp only [Nat.add_zero,had] at he1
  omega

/-- At every interior index, a high stationary edge followed by a low
moving edge obeys this three-value rule. The arbitrary earlier prefixes
have the same positive length; all omitted suffixes remain physical. -/
theorem physical_two_edge_interior_rule
    (f g : CapFrame) (P S T U C : List Nat)
    (a q b r n c0 d0 v0 c1 d1 v1 : Nat)
    (hP : P.length=n+1) (hS : S.length=n+1)
    (hfhi : f.highIn≤1) (hghi : g.highIn≤1) (hc1 : c1≤1)
    (hfH : f.highLeft0.length=1) (hfM : f.targetLeft.length=0)
    (hgH : g.highLeft0.length=0) (hgM : g.targetLeft.length=1)
    (hC : n+1<C.length)
    (hdouble : coeff C n=2*b) (hzero : coeff C (n+1)=0)
    (first : Accept (rightFrame f c0 d0 v0) (P++a::q::T) (S++b::r::U))
    (second : Accept (rightFrame g c1 d1 v1) (S++b::r::U) C) :
    a=0 ∨ a=9 ∨ a=10 := by
  have hz := low_moving_source_zero g S U C b r c1 d1 v1 n
    hS hc1 hghi hgH hgM hC hdouble hzero second
  have he : coeff (S++b::r::U) (P.length+1)=r := by
    rw [show P.length=S.length by omega]
    simp [coeff,List.drop_append]
  apply high_stationary_zero_source f P T (S++b::r::U) a q c0 d0 v0
    hfhi hfH hfM (by simp [hP,hS]) (he.trans hz) first

#print axioms shifted_coefficient
#print axioms aligned_coefficients
#print axioms doubled_digit_carries_zero
#print axioms high_stationary_zero_source
#print axioms low_moving_source_zero
#print axioms physical_two_edge_interior_rule
end N76RightInteriorCoherence

