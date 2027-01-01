import P196.Direct196Overflow.COneAOneG42MiddleKHistory
import P196.Direct196Overflow.EighthBoundaryLift

/-! SOURCE_ONLY_UNCOMPILED. The complete SAME middle-K actual history
is retained with eight correlated coefficient8 cases and own-width carries.
No earlier N inverse row, strict return, or global exclusion is assumed. -/
namespace Direct196Overflow.COneAOneG42MiddleKPorts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem flat_fourteen_one_one
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : 1=(x+b)/10)
    (emitted : 14=(x+1)%10+(x+b)%10) :
    x=16 ∧ b=1 := by
  have lower : 9≤x := by omega
  by_cases edge : x=9
  · subst x
    omega
  · have interior : 10≤x := by omega
    omega

private theorem flat_zero_two_one_one
    (x b out : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : 1=(x+b)/10) (small : out=0 ∨ out=2)
    (emitted : out=(x+1)%10+(x+b)%10) :
    (x=9 ∧ out=0 ∧ b=1) ∨ (x=10 ∧ out=2 ∧ b=1) := by
  have lower : 9≤x := by omega
  by_cases edge : x=9
  · subst x
    omega
  · have interior : 10≤x := by omega
    omega

private theorem growing_sixteen
    (x h b : Nat) (bound : x≤18) (bitH : h≤1) (bitB : b≤1)
    (reverse : h=(x+b)/10)
    (emitted : 16=(x+1)%10+(18+h)%10) :
    (x=7 ∧ h=0) ∨ (x=16 ∧ h=1) := by
  by_cases zero : h=0
  · rw [zero] at reverse emitted
    omega
  · have one : h=1 := by omega
    rw [one] at reverse emitted
    omega

private theorem growing_middle_next
    (x z low b c out : Nat)
    (previous : x=7 ∨ x=16) (ordinary : low=x/10)
    (bound : z≤18) (bitB : b≤1) (bitC : c≤1)
    (reverse : b=(z+c)/10) (small : out=9 ∨ out=10)
    (emitted : out=(z+low)%10+(x+b)%10) :
    (z=2 ∧ out=9 ∧ b=0) ∨
    (z=3 ∧ out=10 ∧ b=0) ∨
    (z=11 ∧ out=9 ∧ b=1) ∨
    (z=12 ∧ out=10 ∧ b=1) := by
  rcases previous with seven | sixteen
  · have lowZero : low=0 := by rw [seven] at ordinary; omega
    rw [seven,lowZero,Nat.add_zero] at emitted
    by_cases zero : b=0
    · rw [zero] at reverse emitted
      omega
    · have one : b=1 := by omega
      rw [one] at reverse emitted
      omega
  · have lowOne : low=1 := by rw [sixteen] at ordinary; omega
    rw [sixteen,lowOne] at emitted
    by_cases zero : b=0
    · rw [zero] at reverse emitted
      omega
    · have one : b=1 := by omega
      rw [one] at reverse emitted
      omega

private theorem flat_seven_sixteen_zero_zero
    (x b out : Nat) (bit : b≤1)
    (reverse : 0=(x+b)/10) (choice : out=7 ∨ out=16)
    (emitted : out=x%10+(x+b)%10) :
    (x=3 ∧ b=1 ∧ out=7) ∨ (x=8 ∧ b=0 ∧ out=16) := by
  have upper : x≤9 := by omega
  omega

private theorem flat_selected_next
    (x b far out : Nat) (bound : x≤18) (bit : b≤1) (farBit : far≤1)
    (reverse : far=(x+b)/10)
    (choice : out=2 ∨ out=3 ∨ out=11 ∨ out=12)
    (emitted : out=x%10+(x+b)%10) :
    (out=2 ∧ x=1+10*far ∧ b=0) ∨
    (out=3 ∧ x=1+10*far ∧ b=1) ∨
    (out=11 ∧ x=5+10*far ∧ b=1) ∨
    (out=12 ∧ x=6+10*far ∧ b=0) := by
  by_cases zero : far=0
  · rw [zero] at reverse
    have upper : x≤9 := by omega
    omega
  · have one : far=1 := by omega
    rw [one] at reverse
    have lower : 9≤x := by omega
    by_cases edge : x=9
    · subst x
      omega
    · have interior : 10≤x := by omega
      omega

macro "reuseG42MiddlePortsLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def MiddlePortCases (k8 l8 m7 m8 v7 v8 : Nat) : Prop :=
  (k8=0 ∧ l8=9 ∧ m7=7 ∧ m8=2 ∧ v7=3 ∧ v8=11) ∨
  (k8=0 ∧ l8=9 ∧ m7=7 ∧ m8=11 ∧ v7=3 ∧ v8=15) ∨
  (k8=0 ∧ l8=9 ∧ m7=16 ∧ m8=2 ∧ v7=8 ∧ v8=1) ∨
  (k8=0 ∧ l8=9 ∧ m7=16 ∧ m8=11 ∧ v7=8 ∧ v8=5) ∨
  (k8=2 ∧ l8=10 ∧ m7=7 ∧ m8=3 ∧ v7=3 ∧ v8=11) ∨
  (k8=2 ∧ l8=10 ∧ m7=7 ∧ m8=12 ∧ v7=3 ∧ v8=16) ∨
  (k8=2 ∧ l8=10 ∧ m7=16 ∧ m8=3 ∧ v7=8 ∧ v8=1) ∨
  (k8=2 ∧ l8=10 ∧ m7=16 ∧ m8=12 ∧ v7=8 ∧ v8=6)

def MiddlePortsAt
    (k l m v : Nat → Nat) (L M V : Nat) : Prop :=
  l 7=16 ∧ (l 8=9 ∨ l 8=10) ∧
  carry l 7=1 ∧ carry l (L-7)=1 ∧
  carry l 8=1 ∧ carry l (L-8)=1 ∧
  carry l 9=1 ∧ carry l (L-9)=1 ∧
  carry m 7=1 ∧ carry m 8=m 7/10 ∧
  carry m (M-7)=m 7/10 ∧
  carry m 9=m 8/10 ∧ carry m (M-8)=m 8/10 ∧
  carry v 7=0 ∧ carry v 8=0 ∧ carry v (V-7)=0 ∧
  carry v (V-8)+m 7/10=1 ∧
  carry v 9=carry v (V-8) ∧ carry v (V-9)=m 8%2 ∧
  MiddlePortCases (k 8) (l 8) (m 7) (m 8) (v 7) (v 8)

theorem actual_middle_k_ports
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,2,1,18])
    (fourteen : columnSum d n 7=14)
    (small : columnSum d n 8=0 ∨ columnSum d n 8=2) :
    10≤n ∧ 13≤t ∧
    ∃ (l m v : Nat → Nat) (L M V : Nat),
      Canonical (orbit 196 (t-1)) l L ∧
      Canonical (orbit 196 (t-2)) m M ∧
      Canonical (orbit 196 (t-3)) v V ∧
      nextWidth (columnSum l L) L=n ∧
      nextWidth (columnSum m M) M=L ∧
      nextWidth (columnSum v V) V=M ∧
      (∀ i,i<n → nextColumns (columnSum l L) L i=columnSum d n i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      (∀ i,i<M → nextColumns (columnSum v V) V i=columnSum m M i) ∧
      L=n ∧ M+1=L ∧ V=M ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,0,10,18] ∧
      wordPrefix (columnSum m M) 7=[12,7,4,9,10,18,18] ∧
      wordPrefix (columnSum v V) 7=[6,3,12,4,5,9,9] ∧
      carry (columnSum l L) L=0 ∧
      carry (columnSum m M) M=1 ∧
      carry (columnSum v V) V=0 ∧
      MiddlePortsAt (columnSum d n) (columnSum l L)
        (columnSum m M) (columnSum v V) L M V := by
  obtain ⟨room,clock,l,m,v,L,M,V,canL,canM,canV,nextL,nextM,nextV,
    mapL,mapM,mapV,exactL,exactM,exactV,headL,headM,headV,zeroL,oneM,zeroV⟩ :=
    Direct196Overflow.COneAOneG42MiddleKHistory.actual_middle_k_ancestors
      t n d can head
  have adL := canonical_admissible _ _ _ canL
  have adM := canonical_admissible _ _ _ canM
  have adV := canonical_admissible _ _ _ canV
  have k6 : columnSum d n 6=18 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  have l0 : columnSum l L 0=3 :=
    congrArg (fun w : List Nat => w.getD 0 0) headL
  have l1 : columnSum l L 1=10 :=
    congrArg (fun w : List Nat => w.getD 1 0) headL
  have l2 : columnSum l L 2=11 :=
    congrArg (fun w : List Nat => w.getD 2 0) headL
  have l3 : columnSum l L 3=14 :=
    congrArg (fun w : List Nat => w.getD 3 0) headL
  have l4 : columnSum l L 4=0 :=
    congrArg (fun w : List Nat => w.getD 4 0) headL
  have l5 : columnSum l L 5=10 :=
    congrArg (fun w : List Nat => w.getD 5 0) headL
  have l6 : columnSum l L 6=18 :=
    congrArg (fun w : List Nat => w.getD 6 0) headL
  have m0 : columnSum m M 0=12 :=
    congrArg (fun w : List Nat => w.getD 0 0) headM
  have m1 : columnSum m M 1=7 :=
    congrArg (fun w : List Nat => w.getD 1 0) headM
  have m2 : columnSum m M 2=4 :=
    congrArg (fun w : List Nat => w.getD 2 0) headM
  have m3 : columnSum m M 3=9 :=
    congrArg (fun w : List Nat => w.getD 3 0) headM
  have m4 : columnSum m M 4=10 :=
    congrArg (fun w : List Nat => w.getD 4 0) headM
  have m5 : columnSum m M 5=18 :=
    congrArg (fun w : List Nat => w.getD 5 0) headM
  have m6 : columnSum m M 6=18 :=
    congrArg (fun w : List Nat => w.getD 6 0) headM
  have v0 : columnSum v V 0=6 :=
    congrArg (fun w : List Nat => w.getD 0 0) headV
  have v1 : columnSum v V 1=3 :=
    congrArg (fun w : List Nat => w.getD 1 0) headV
  have v2 : columnSum v V 2=12 :=
    congrArg (fun w : List Nat => w.getD 2 0) headV
  have v3 : columnSum v V 3=4 :=
    congrArg (fun w : List Nat => w.getD 3 0) headV
  have v4 : columnSum v V 4=5 :=
    congrArg (fun w : List Nat => w.getD 4 0) headV
  have v5 : columnSum v V 5=9 :=
    congrArg (fun w : List Nat => w.getD 5 0) headV
  have v6 : columnSum v V 6=9 :=
    congrArg (fun w : List Nat => w.getD 6 0) headV
  have low6L : carry (columnSum l L) 6=1 := by
    simp only [DecimalDigits.carry,l0,l1,l2,l3,l4,l5]
  have low7L : carry (columnSum l L) 7=1 := by
    change (columnSum l L 6+carry (columnSum l L) 6)/10=1
    rw [l6,low6L]
  have low7M : carry (columnSum m M) 7=1 := by
    simp only [DecimalDigits.carry,m0,m1,m2,m3,m4,m5,m6]
  have low6V : carry (columnSum v V) 6=0 := by
    simp only [DecimalDigits.carry,v0,v1,v2,v3,v4,v5]
  have low7V : carry (columnSum v V) 7=0 := by
    change (columnSum v V 6+carry (columnSum v V) 6)/10=0
    rw [v6,low6V]
  have bit7L := carry_bounded (columnSum l L) L adL.2.2.1 (L-7) (by omega)
  have emitted6L := folded_emission_no_overflow (columnSum l L) L 6
    (by omega) adL.2.2.2.1 zeroL
  rw [mapL 6 (by omega),k6,l6,low6L,show L-1-6=L-7 by omega] at emitted6L
  have far7L : carry (columnSum l L) (L-7)=1 := by omega
  have reverse7L := (folded_carry_transition (columnSum l L) L 7
    (by omega) adL.2.2.2.1).2
  rw [far7L,show L-1-7=L-8 by omega] at reverse7L
  have emitted7L := folded_emission_no_overflow (columnSum l L) L 7
    (by omega) adL.2.2.2.1 zeroL
  rw [mapL 7 (by omega),fourteen,low7L,show L-1-7=L-8 by omega] at emitted7L
  obtain ⟨lSeven,far8L⟩ := flat_fourteen_one_one (columnSum l L 7)
    (carry (columnSum l L) (L-8)) (adL.2.2.1 7 (by omega))
    (carry_bounded (columnSum l L) L adL.2.2.1 (L-8) (by omega))
    reverse7L emitted7L
  have low8L : carry (columnSum l L) 8=1 := by
    change (columnSum l L 7+carry (columnSum l L) 7)/10=1
    rw [lSeven,low7L]
  have reverse8L := (folded_carry_transition (columnSum l L) L 8
    (by omega) adL.2.2.2.1).2
  rw [far8L,show L-1-8=L-9 by omega] at reverse8L
  have emitted8L := folded_emission_no_overflow (columnSum l L) L 8
    (by omega) adL.2.2.2.1 zeroL
  rw [mapL 8 (by omega),low8L,show L-1-8=L-9 by omega] at emitted8L
  have lEightCases := flat_zero_two_one_one (columnSum l L 8)
    (carry (columnSum l L) (L-9)) (columnSum d n 8)
    (adL.2.2.1 8 (by omega))
    (carry_bounded (columnSum l L) L adL.2.2.1 (L-9) (by omega))
    reverse8L small emitted8L
  have lEight : columnSum l L 8=9 ∨ columnSum l L 8=10 := by omega
  have far9L : carry (columnSum l L) (L-9)=1 := by omega
  have low9L : carry (columnSum l L) 9=1 := by
    change (columnSum l L 8+carry (columnSum l L) 8)/10=1
    rw [low8L]
    omega
  have reverse7M := (folded_carry_transition (columnSum m M) M 7
    (by omega) adM.2.2.2.1).2
  rw [show M-1-7=M-8 by omega] at reverse7M
  have emitted7M := reuseG42MiddlePortsLift[growing_emission]
    (columnSum m M) M 7 adM (by decide) (by omega) oneM
  rw [mapM 7 (by omega),lSeven,low7M,show (7:Nat)-1=6 by decide,m6] at emitted7M
  have mSevenCases := growing_sixteen (columnSum m M 7)
    (carry (columnSum m M) (M-7)) (carry (columnSum m M) (M-8))
    (adM.2.2.1 7 (by omega))
    (carry_bounded (columnSum m M) M adM.2.2.1 (M-7) (by omega))
    (carry_bounded (columnSum m M) M adM.2.2.1 (M-8) (by omega))
    reverse7M emitted7M
  have mSeven : columnSum m M 7=7 ∨ columnSum m M 7=16 := by omega
  have far7M : carry (columnSum m M) (M-7)=columnSum m M 7/10 := by omega
  have low8M : carry (columnSum m M) 8=columnSum m M 7/10 := by
    change (columnSum m M 7+carry (columnSum m M) 7)/10=columnSum m M 7/10
    rw [low7M]
    omega
  have reverse8M := (folded_carry_transition (columnSum m M) M 8
    (by omega) adM.2.2.2.1).2
  rw [show M-1-8=M-9 by omega] at reverse8M
  have emitted8M := reuseG42MiddlePortsLift[growing_emission]
    (columnSum m M) M 8 adM (by decide) (by omega) oneM
  rw [mapM 8 (by omega),low8M,show (8:Nat)-1=7 by decide] at emitted8M
  have mEightCases := growing_middle_next (columnSum m M 7) (columnSum m M 8)
    (columnSum m M 7/10) (carry (columnSum m M) (M-8))
    (carry (columnSum m M) (M-9)) (columnSum l L 8)
    mSeven rfl (adM.2.2.1 8 (by omega))
    (carry_bounded (columnSum m M) M adM.2.2.1 (M-8) (by omega))
    (carry_bounded (columnSum m M) M adM.2.2.1 (M-9) (by omega))
    reverse8M lEight emitted8M
  have mEight : columnSum m M 8=2 ∨ columnSum m M 8=3 ∨
      columnSum m M 8=11 ∨ columnSum m M 8=12 := by omega
  have far8M : carry (columnSum m M) (M-8)=columnSum m M 8/10 := by omega
  have low9M : carry (columnSum m M) 9=columnSum m M 8/10 := by
    change (columnSum m M 8+carry (columnSum m M) 8)/10=columnSum m M 8/10
    rw [low8M]
    omega
  have bit7V := carry_bounded (columnSum v V) V adV.2.2.1 (V-7) (by omega)
  have emitted6V := folded_emission_no_overflow (columnSum v V) V 6
    (by omega) adV.2.2.2.1 zeroV
  rw [mapV 6 (by omega),m6,v6,low6V,show V-1-6=V-7 by omega] at emitted6V
  have far7V : carry (columnSum v V) (V-7)=0 := by omega
  have reverse7V := (folded_carry_transition (columnSum v V) V 7
    (by omega) adV.2.2.2.1).2
  rw [far7V,show V-1-7=V-8 by omega] at reverse7V
  have emitted7V := folded_emission_no_overflow (columnSum v V) V 7
    (by omega) adV.2.2.2.1 zeroV
  rw [mapV 7 (by omega),low7V,show V-1-7=V-8 by omega] at emitted7V
  simp only [Nat.add_zero] at emitted7V
  have vSevenCases := flat_seven_sixteen_zero_zero (columnSum v V 7)
    (carry (columnSum v V) (V-8)) (columnSum m M 7)
    (carry_bounded (columnSum v V) V adV.2.2.1 (V-8) (by omega))
    reverse7V mSeven emitted7V
  have low8V : carry (columnSum v V) 8=0 := by
    change (columnSum v V 7+carry (columnSum v V) 7)/10=0
    rw [low7V]
    omega
  have cut8V : carry (columnSum v V) (V-8)+columnSum m M 7/10=1 := by omega
  have reverse8V := (folded_carry_transition (columnSum v V) V 8
    (by omega) adV.2.2.2.1).2
  rw [show V-1-8=V-9 by omega] at reverse8V
  have emitted8V := folded_emission_no_overflow (columnSum v V) V 8
    (by omega) adV.2.2.2.1 zeroV
  rw [mapV 8 (by omega),low8V,show V-1-8=V-9 by omega] at emitted8V
  simp only [Nat.add_zero] at emitted8V
  have vEightCases := flat_selected_next (columnSum v V 8)
    (carry (columnSum v V) (V-9)) (carry (columnSum v V) (V-8))
    (columnSum m M 8) (adV.2.2.1 8 (by omega))
    (carry_bounded (columnSum v V) V adV.2.2.1 (V-9) (by omega))
    (carry_bounded (columnSum v V) V adV.2.2.1 (V-8) (by omega))
    reverse8V mEight emitted8V
  have low9V : carry (columnSum v V) 9=carry (columnSum v V) (V-8) := by
    change (columnSum v V 8+carry (columnSum v V) 8)/10 =
      carry (columnSum v V) (V-8)
    rw [low8V]
    omega
  have far9V : carry (columnSum v V) (V-9)=columnSum m M 8%2 := by omega
  have portCases : MiddlePortCases (columnSum d n 8) (columnSum l L 8)
      (columnSum m M 7) (columnSum m M 8) (columnSum v V 7) (columnSum v V 8) := by
    unfold MiddlePortCases
    omega
  have ports : MiddlePortsAt (columnSum d n) (columnSum l L)
      (columnSum m M) (columnSum v V) L M V :=
    ⟨lSeven,lEight,low7L,far7L,low8L,far8L,low9L,far9L,
      low7M,low8M,far7M,low9M,far8M,low7V,low8V,far7V,cut8V,low9V,far9V,portCases⟩
  exact ⟨room,clock,l,m,v,L,M,V,canL,canM,canV,nextL,nextM,nextV,
    mapL,mapM,mapV,exactL,exactM,exactV,headL,headM,headV,zeroL,oneM,zeroV,ports⟩

#print axioms MiddlePortCases
#print axioms MiddlePortsAt
#print axioms actual_middle_k_ports
end Direct196Overflow.COneAOneG42MiddleKPorts
