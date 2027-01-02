import NeutralSwitchNumeric
import FoldedAliasHitTime

namespace Fusion196.GrowthFiberDoom
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily DecimalDigits FoldedDecimal DecimalQuantitativeMass
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
inductive Tile where
  | tileA | tileB | tileC | tileD
  deriving DecidableEq
def block : Tile → List Nat
  | .tileA => [14,4,5,4]
  | .tileB => [14,4,14,4]
  | .tileC => [14,13,5,4]
  | .tileD => [14,13,14,4]
def encode : List Tile → List Nat
  | [] => []
  | b::bs => block b ++ encode bs
def pad (k : Nat) := copies [9,9,9,9] k
def source (bs : List Tile) : Word := ⟨[13,5,4,5,4] ++ encode bs,some 16⟩
def mid (k : Nat) : Word := ⟨[4,9,9,9,9] ++ pad k ++ [11],none⟩
def sink (k : Nat) : Word := ⟨[9,9,9,9,9] ++ pad k ++ [3],none⟩

theorem block_length (b : Tile) : (block b).length = 4 := by cases b <;> decide
theorem encode_length (bs : List Tile) : (encode bs).length=4*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode,block_length,ih]; omega
theorem encode_inj (a b : List Tile) (h : encode a=encode b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs =>
      have e:=congrArg List.length h
      simp [encode,block_length] at e
      omega
  | cons a as ih =>
    cases b with
    | nil =>
      have e:=congrArg List.length h
      simp [encode,block_length] at e
    | cons b bs =>
      have hh : block a=block b := by
        have e:=congrArg (List.take 4) h
        simpa [encode,List.take_append,block_length] using e
      have hab:a=b:=by cases a <;> cases b <;> simp_all [block]
      subst b
      have htail:encode as=encode bs:=by
        simpa [encode] using h
      rw [ih bs htail]
theorem source_inj (a b : List Tile) (h:source a=source b) : a=b:=by
  apply encode_inj
  simpa [source] using congrArg Word.pairs h

def loopG : State := (⟨1,0,1,5,true⟩:State)
def loopF : State := (⟨0,0,1,-1,true⟩:State)
theorem prefixG : Walk (initial 1) loopG [13,5,4,5,4] [4,9,9,9,9] :=
  (Walk.cons (t:=(⟨1,1,0,3,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,1,5,true⟩:State)))))))
theorem blockG (b : Tile): Walk loopG loopG (block b) [9,9,9,9] := by
  cases b
  · exact (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,1,5,true⟩:State))))))
  · exact (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,1,5,true⟩:State))))))
  · exact (Walk.cons (t:=(⟨1,1,1,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,3,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,0,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,1,5,true⟩:State))))))
  · exact (Walk.cons (t:=(⟨1,1,1,5,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,1,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨1,0,1,5,true⟩:State)) (by decide +kernel) (Walk.nil (⟨1,0,1,5,true⟩:State))))))
theorem repeatG (bs : List Tile):Walk loopG loopG (encode bs) (pad bs.length) := by
  induction bs with
  | nil => exact Walk.nil loopG
  | cons b bs ih => exact appendWalk (blockG b) ih
theorem stepG (bs : List Tile):CompleteStep (source bs) (mid bs.length) := by
  refine ⟨1,loopG,[4,9,9,9,9]++pad bs.length,by decide,appendWalk prefixG (repeatG bs),?_,?_,?_⟩
  · change Terminal loopG (some 16)
    decide
  · rfl
  · rfl
theorem prefixF:Walk (initial 0) loopF [4,9,9,9,9] [9,9,9,9,9] :=
  (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,1,-1,true⟩:State)))))))
theorem tileF:Walk loopF loopF [9,9,9,9] [9,9,9,9] :=
  (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,0,1,-1,true⟩:State))))))
theorem suffixF:Walk loopF (⟨0,1,1,-1,true⟩:State) [11] [3] :=
  (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide +kernel) (Walk.nil (⟨0,1,1,-1,true⟩:State)))
theorem stepF (k : Nat):CompleteStep (mid k) (sink k) := by
  refine ⟨0,(⟨0,1,1,-1,true⟩:State),[9,9,9,9,9]++pad k++[3],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk prefixF (repeatWalk tileF k)) suffixF
  · change Terminal (⟨0,1,1,-1,true⟩:State) none
    decide
  · simp [sink,mid,terminalExtra]
  · rfl
theorem pad_low (k : Nat) : ∀ x ∈ pad k, x≤9 := by
  induction k with
  | zero => simp [pad,copies]
  | succ k ih =>
    intro x hx
    simp [pad,copies] at hx
    rcases hx with h|h
    · omega
    · exact ih x h
theorem actual_family (bs : List Tile) :
    ∃ n,0<n ∧ Realizes n (source bs) ∧
      Realizes (Lychrel196.step n) (mid bs.length) ∧
      Realizes (Lychrel196.orbit n 2) (sink bs.length) ∧
      (∀ i,i<3 → ¬Lychrel196.Palindrome (Lychrel196.orbit n i)) ∧
      Lychrel196.Palindrome (Lychrel196.orbit n 3) := by
  obtain ⟨n,hn,hsource⟩:=complete_numeric_realization (stepG bs)
  have hmid:=complete_numeric_step (stepG bs) n hsource
  have hsink:Realizes (Lychrel196.orbit n 2) (sink bs.length):=
    complete_numeric_step (stepF bs.length) _ hmid
  refine ⟨n,hn,hsource,hmid,hsink,?_,?_⟩
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl|rfl|rfl
    · exact real_odd_not_palindrome _ _ hsource ⟨13,by simp [source],by decide⟩
    · exact real_odd_not_palindrome _ _ hmid ⟨9,by simp [mid],by decide⟩
    · exact real_odd_not_palindrome _ _ hsink ⟨9,by simp [sink],by decide⟩
  · apply real_low_even_doom _ _ hsink
    · intro x hx
      simp [sink] at hx
      rcases hx with h|h|h
      · omega
      · exact pad_low _ _ h
      · omega
    · rfl

theorem realizes_width {n : Nat} {w : Word} (h:Realizes n w):
    decimalLength n=2*w.pairs.length+w.center.toList.length:=by
  obtain ⟨L,d,hcan,hw⟩:=h
  rw [decimalLength_of_canonical n d L hcan,←hw]
  change L=2*(List.ofFn (fun i:Fin (L/2)=>columnSum d L i.val)).length+
    (inputCenter L (columnSum d L)).toList.length
  rw [List.length_ofFn]
  by_cases he:L%2=0
  · simp [inputCenter,he] <;> omega
  · simp [inputCenter,he] <;> omega

theorem pad_length (k : Nat) : (pad k).length=4*k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [pad,copies] at ih ⊢;omega

theorem widths {n : Nat} {bs : List Tile}
    (a:Realizes n (source bs))
    (b:Realizes (Lychrel196.step n) (mid bs.length))
    (c:Realizes (Lychrel196.orbit n 2) (sink bs.length)):
    decimalLength n=11+8*bs.length ∧
      decimalLength (Lychrel196.step n)=12+8*bs.length ∧
      decimalLength (Lychrel196.orbit n 2)=12+8*bs.length:=by
  constructor
  · rw [realizes_width a];simp [source,encode_length];omega
  constructor
  · rw [realizes_width b];simp [mid,pad_length];omega
  · rw [realizes_width c];simp [sink,pad_length];omega

theorem realizes_unique {n : Nat} {u v : Word}
    (a:Realizes n u)(b:Realizes n v):u=v:=by
  obtain ⟨L,d,hd,hu⟩:=a
  obtain ⟨M,e,he,hv⟩:=b
  have hW:L=M:=(decimalLength_of_canonical n d L hd).symm.trans
    (decimalLength_of_canonical n e M he)
  subst M
  have hD:=value_injective d e L hd.2.1 he.2.1 (hd.2.2.2.trans he.2.2.2.symm)
  rw [←hu,←hv]
  apply foldPrefix_congr
  intro i hi
  unfold columnSum reflected
  rw [hD i hi,hD (L-1-i) (by omega)]

theorem disjoint_sources {n : Nat}{bs cs : List Tile}
    (a:Realizes n (source bs))(b:Realizes n (source cs)):bs=cs:=
  source_inj _ _ (realizes_unique a b)

theorem common_second {n m : Nat}{bs cs : List Tile}
    (a:Realizes (Lychrel196.step n) (mid bs.length))
    (b:Realizes (Lychrel196.step m) (mid cs.length))
    (hlen:bs.length=cs.length):
    Lychrel196.orbit n 2=Lychrel196.orbit m 2:=by
  rw [hlen] at a
  exact Fusion196.FoldedAliasHitTime.same_next a b

def pick (a : Nat) : Tile :=
  if a%4=0 then .tileA else if a%4=1 then .tileB else if a%4=2 then .tileC else .tileD
def pickVal : Tile → Nat
  | .tileA => 0
  | .tileB => 1
  | .tileC => 2
  | .tileD => 3
theorem pickVal_pick (a : Nat) : pickVal (pick a)=a%4:=by
  unfold pick
  split
  · simp [pickVal] <;> omega
  split
  · simp [pickVal] <;> omega
  split
  · simp [pickVal] <;> omega
  · simp [pickVal];omega
def choices : Nat → Nat → List Tile
  | 0,_ => []
  | k+1,a => pick a :: choices k (a/4)
theorem choices_length (k a:Nat) : (choices k a).length=k:=by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>simp [choices,ih]
theorem choices_inj (k a b:Nat)(ha:a<4^k)(hb:b<4^k)
    (h:choices k a=choices k b):a=b:=by
  induction k generalizing a b with
  | zero=>simp at ha hb;omega
  | succ k ih=>
    simp only [choices,List.cons.injEq] at h
    have h1:=congrArg pickVal h.1
    rw [pickVal_pick,pickVal_pick] at h1
    rw [Nat.pow_succ] at ha hb
    have h2:=ih (a/4) (b/4) (by omega) (by omega) h.2
    omega
theorem arbitrary_terminating_fiber (k : Nat) :
  ∃ f:Fin (4^k)→Nat,
    (∀ a,0<f a ∧ Realizes (f a) (source (choices k a.val)) ∧
      Realizes (Lychrel196.step (f a)) (mid k) ∧
      (∀ i,i<3 → ¬Lychrel196.Palindrome (Lychrel196.orbit (f a) i)) ∧
      Lychrel196.Palindrome (Lychrel196.orbit (f a) 3)) ∧
    (∀ a b,f a=f b→a=b) ∧
    (∀ a b,Lychrel196.orbit (f a) 2=Lychrel196.orbit (f b) 2):=by
  let f:Fin (4^k)→Nat:=fun a=>Classical.choose (actual_family (choices k a.val))
  have hf (a:Fin (4^k)):=Classical.choose_spec (actual_family (choices k a.val))
  have hsource (a:Fin (4^k)):Realizes (f a) (source (choices k a.val)):=(hf a).2.1
  have hmid (a:Fin (4^k)):Realizes (Lychrel196.step (f a)) (mid k):=by
    simpa [f,choices_length] using (hf a).2.2.1
  refine ⟨f,?_,?_,?_⟩
  · intro a
    exact ⟨(hf a).1,hsource a,hmid a,(hf a).2.2.2.2.1,(hf a).2.2.2.2.2⟩
  · intro a b h
    have hs:=hsource a
    rw [h] at hs
    have e:=disjoint_sources hs (hsource b)
    exact Fin.ext (choices_inj k a.val b.val a.isLt b.isLt e)
  · intro a b
    exact Fusion196.FoldedAliasHitTime.same_next (hmid a) (hmid b)

#print axioms arbitrary_terminating_fiber
#print axioms realizes_width
#print axioms widths
#print axioms disjoint_sources
#print axioms common_second
#print axioms source_inj
#print axioms stepG
#print axioms stepF
#print axioms actual_family
end Fusion196.GrowthFiberDoom
