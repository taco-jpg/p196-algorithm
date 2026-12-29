import P196.Direct196Overflow.BFourFourZeroTwoReturn
import P196.Direct196Overflow.BThirteenZeroTwoExclusion

/-!
Research consumer of the complete accepted44 return and the new1302 exclusion.
The latter dependency is source-only until its own native acceptance is bound.
Preserve the entire old predicate, SAME selected row, both modes, every original
port, map, cut and width corner. Only the growing branch is strengthened: b=1,
R!=5, and v=1 implies R>=6. The v0/R4 corner remains. This removes1302 while
retaining13011 and13911. No earlier witness is selected a second time.
-/
namespace Direct196Overflow.BFourFourSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def FourFourSelectedEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  BFourFourZeroTwoReturn.FourFourEarlierAt t n v d ∧
  v<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[4,4,2*v] ∧ 5≤n ∧ 3≤t ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    4≤R ∧ 2≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧
      wordPrefix (columnSum r R) 3=[2,2,v] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=0 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [4,4,2*v,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b f l c : Nat,(a<2 ∧ b<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[13,9*a,2*v+9*b] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (9*a) b=a ∧
        SevenColumn.carry (2*v+9*b) f=b ∧
        (v=0 → a=1 ∧ b=1 ∧ f=1) ∧ (v=1 → a≤b) ∧
        l=SevenColumn.carry (columnSum r R 3) b ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+b)%10+(2*v+9*b+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (3+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,f,Int.ofNat ((2*v+9*b+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [4,2*v,columnSum d n 3]
          (segment (columnSum r R) 1 3) 13 1 1 ∧
        (v=1 → 5≤R) ∧
        (R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ columnSum r R 3=13) ∧
        (R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ columnSum r R 3=0)) ∧ b=1 ∧ R≠5 ∧ (v=1 → 6≤R)))

/-- Strengthen the supplied complete history on its SAME selected row.
The nongrowing tuple and both original short-width conditions stay literal. -/
theorem strengthen_same_four_four_return
    (t n v : Nat) (d : Nat → Nat)
    (parent : BFourFourZeroTwoReturn.FourFourEarlierAt t n v d) :
    FourFourSelectedEarlierAt t n v d := by
  refine ⟨parent,?_⟩
  rcases parent with ⟨vbit,can,head,room,clock,r,R,canR,adR,roomR,clockR,
    next,mapR,mode⟩
  refine ⟨vbit,can,head,room,clock,r,R,canR,adR,roomR,clockR,next,mapR,?_⟩
  rcases mode with nongrowing | growing
  · exact Or.inl nongrowing
  · rcases growing with ⟨one,width,a,b,f,l,c,ports⟩
    have saved := ports
    rcases ports with ⟨abit,bbit,_fbit,_lbit,_cbit,source,
      _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
      _back1,_back2,fixed0,order1,_forward,_reverse,_emission,
      _cut1,_cut2,_cut3,_cut4,_tail,minimum,_corner4,corner5⟩
    have b1 : b=1 := by
      by_cases v0 : v=0
      · exact (fixed0 v0).2.1
      · have v1 : v=1 := by omega
        by_cases different : b=1
        · exact different
        apply False.elim
        have b0 : b=0 := by omega
        have a0 : a=0 := by have order:=order1 v1; omega
        have bad : wordPrefix (columnSum r R) 3=[13,0,2] := by
          simpa only [v1,a0,b0,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
            using source
        exact BThirteenZeroTwoExclusion.actual_thirteen_zero_two_impossible
          (t-1) R r roomR canR bad
    have notFive : R≠5 := by
      intro five
      have forced := corner5 five
      omega
    have six : v=1 → 6≤R := by
      intro v1
      have lower := minimum v1
      omega
    exact Or.inr ⟨one,width,a,b,f,l,c,saved,b1,notFive,six⟩

/-- Keep the accepted original entrance signature and call the old return
exactly once. The new exclusion applies only after its actual row is selected. -/
theorem previous_four_four_zero_or_two_selected
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[4,4,2*v]) :
    FourFourSelectedEarlierAt t n v d := by
  exact strengthen_same_four_four_return t n v d
    (BFourFourZeroTwoReturn.previous_four_four_zero_or_two t n v d vbit room can head)

#print axioms strengthen_same_four_four_return
#print axioms previous_four_four_zero_or_two_selected
#print axioms FourFourSelectedEarlierAt
end Direct196Overflow.BFourFourSelectedReturn
