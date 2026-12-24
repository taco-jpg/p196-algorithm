import P196.NeutralNineCap.EightBulkPrefixLift
import P196.PeriodicCapGluing.Rotation

/-! Reuse an exact parent raw response when one displayed coefficient is
appended. Both inward carries and the low exit come from the SAME word.
Only the final scalar response is new. Target crops and complete physical
acceptance remain outside this raw calculation identity. -/
namespace NeutralNineCap.EightBulkRawSnoc

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Identify an already split first part using the accepted exact prefix
projection, rather than proving its normalization again. -/
private theorem join_from_take (f : PeriodicCapGluing.CapFrame)
    (A : List Nat) (z d : Nat) (R : List Nat) (v : Nat)
    (hraw : prefixFrame f (A++[z]) d=R++[v])
    (hlen : R.length=A.length) :
    prefixFrame f (A++[z]) d=
      prefixFrame f A ((z+d)/10)++[v] := by
  have h := prefixFrame_take_append f A [z] d
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry] at h
  have ht : (R++[v]).take A.length=R := by
    rw [List.take_append_of_le_length (by omega)]
    exact List.take_of_length_le (by omega)
  rw [hraw,ht] at h
  exact hraw.trans (congrArg (fun W : List Nat => W++[v]) h)

/-- The appended response retains the actual low exit and absorbs the
same final coefficient into the parent reverse inlet. A nonempty parent
is required only to identify its last coefficient in the one-pad case. -/
theorem prefixFrame_snoc (f : PeriodicCapGluing.CapFrame)
    (A : List Nat) (z d : Nat) (hne : A≠[])
    (hleft : f.highLeft1.length=f.highLeft0.length)
    (hpad : f.highLeft0.length≤1) :
    prefixFrame f (A++[z]) d=
      prefixFrame f A ((z+d)/10)++
        [(z+exitCarry A f.lowIn)%10+
          (if f.highLeft0.length=0 then (z+d)%10
           else (A.reverse.headD 0+(z+d)/10)%10)] := by
  let q := (z+d)/10
  let lo := (z+exitCarry A f.lowIn)%10
  let hi := (z+d)%10
  let H := if exitCarry A.reverse q=0 then f.highLeft0 else f.highLeft1
  have hH : H.length=f.highLeft0.length := by
    dsimp only [H]
    split
    · rfl
    · exact hleft
  have hn := PeriodicCapGluing.normalize_snoc A z f.lowIn d
    (exitCarry A f.lowIn) q lo hi rfl rfl rfl rfl
  have hraw : prefixFrame f (A++[z]) d=
      List.zipWith (·+·) (digits A f.lowIn++[lo])
        (H++(digits A.reverse q).reverse++[hi]) := by
    simp only [prefixFrame,hn.1,hn.2.1,hn.2.2,H,List.append_assoc]
  by_cases h0 : f.highLeft0.length=0
  · have he : H=[] := List.length_eq_zero_iff.mp (hH.trans h0)
    have hl : (digits A f.lowIn).length=
        ((digits A.reverse q).reverse).length := by
      simp only [digits_length,List.length_reverse]
    have hj := @List.zipWith_append Nat Nat Nat (·+·)
      (digits A f.lowIn) [lo] ((digits A.reverse q).reverse) [hi] hl
    have hfull : prefixFrame f (A++[z]) d=
        List.zipWith (·+·) (digits A f.lowIn)
          (digits A.reverse q).reverse++[lo+hi] := by
      rw [hraw,he]
      simpa only [List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left]
        using hj
    have hlen : (List.zipWith (·+·) (digits A f.lowIn)
        (digits A.reverse q).reverse).length=A.length := by
      simp only [List.length_zipWith,digits_length,List.length_reverse,Nat.min_self]
    have h := join_from_take f A z d _ (lo+hi) hfull hlen
    simpa only [q,lo,hi,h0,if_pos] using h
  · have h1 : f.highLeft0.length=1 := by omega
    cases hr : A.reverse with
    | nil =>
      have hA : A=[] := by
        have h := congrArg List.reverse hr
        simpa only [List.reverse_reverse,List.reverse_nil] using h
      exact (hne hA).elim
    | cons y T =>
      let hy := (y+q)%10
      let D := (digits T ((y+q)/10)).reverse
      have hs : (digits A.reverse q).reverse=D++[hy] := by
        simp only [hr,digits,List.reverse_cons,D,hy]
      have hAlen : A.length=T.length+1 := by
        have h := congrArg List.length hr
        simpa only [List.length_reverse,List.length_cons] using h
      have hl : (digits A f.lowIn).length=(H++D).length := by
        simp only [List.length_append,D,List.length_reverse,digits_length,hH,h1]
        omega
      have hj := @List.zipWith_append Nat Nat Nat (·+·)
        (digits A f.lowIn) [lo] (H++D) [hy,hi] hl
      have hfull : prefixFrame f (A++[z]) d=
          List.zipWith (·+·) (digits A f.lowIn) (H++D)++[lo+hy] := by
        rw [hraw,hs]
        simpa only [List.append_assoc,List.cons_append,List.nil_append,
          List.zipWith_cons_cons,List.zipWith_nil_left] using hj
      have hlen : (List.zipWith (·+·) (digits A f.lowIn) (H++D)).length=
          A.length := by
        rw [List.length_zipWith,←hl,Nat.min_self,digits_length]
      have h := join_from_take f A z d _ (lo+hy) hfull hlen
      simpa only [q,lo,hy,h0,if_neg,hr,List.headD] using h

/-- Concrete all-clock recurrence. The fixed eight-cell word makes the
parent nonempty even when its displayed free suffix P is empty. -/
theorem raw_snoc (t : Nat) (P : List Nat) (z d : Nat) :
    prefixFrame (rightFrameAt t) (word t++(P++[z])) d=
      prefixFrame (rightFrameAt t) (word t++P) ((z+d)/10)++
        [(z+exitCarry (word t++P) (lowIn t))%10+
          (if (tableFrame (t%76)).highLeft0.length=0 then (z+d)%10
           else ((word t++P).reverse.headD 0+(z+d)/10)%10)] := by
  have hn : word t++P≠[] := by
    intro he
    have h := congrArg List.length he
    simp only [List.length_append,existingPrefixWordLength,List.length_nil] at h
    omega
  have hl : (rightFrameAt t).highLeft0.length=
      (tableFrame (t%76)).highLeft0.length := by
    simp only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
  have he : (rightFrameAt t).highLeft1.length=
      (rightFrameAt t).highLeft0.length := rfl
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hb : (rightFrameAt t).highLeft0.length≤1 := by
    rw [hl]
    have h := hf.highSum
    omega
  have h := prefixFrame_snoc (rightFrameAt t) (word t++P) z d hn he hb
  have hlow : (rightFrameAt t).lowIn=lowIn t := rfl
  simpa only [List.append_assoc,hl,hlow] using h

#print axioms prefixFrame_snoc
#print axioms raw_snoc
end NeutralNineCap.EightBulkRawSnoc
