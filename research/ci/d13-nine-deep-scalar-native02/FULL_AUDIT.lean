import P196.UniformSixRelaxationProbe.StationaryNineDeepLargeBefore

set_option maxHeartbeats 250000
set_option maxRecDepth 4096

example (a j q k s l v : Nat)
    (_jb : j≤1) (_kb : k≤1)
    (nonzero : 2≤a ∨ (a=1 ∧ j=1))
    (_small : 0=(a+j)/10)
    (_odd : q=(a+j)%10+a%10) (_carry : k=(q+0)/10 ∨ k=(q+1)/10)
    (_even : s=(17+k)%10+(q+1)%10)
    (selected : (s=9 ∧ l=1 ∧ v=9) ∨ (s=10 ∧ l=0 ∧ v=0) ∨ (s=14 ∧ l=1 ∧ v=9)) :
    (a=5 ∧ j=0 ∧ q=10 ∧ k=1 ∧ s=9 ∧ l=1 ∧ v=9) ∨
    (a=5 ∧ j=1 ∧ q=11 ∧ k=1 ∧ s=10 ∧ l=0 ∧ v=0) ∨
    (a=3 ∧ j=0 ∧ q=6 ∧ k=0 ∧ s=14 ∧ l=1 ∧ v=9) ∨
    (a=7 ∧ j=1 ∧ q=15 ∧ k=1 ∧ s=14 ∧ l=1 ∧ v=9) := by
  exact UniformSixRelaxationProbe.StationaryNineDeepLargeBefore.large_before a j q k s l v
    _jb _kb nonzero _small _odd _carry _even selected

#print axioms UniformSixRelaxationProbe.StationaryNineDeepLargeBefore.large_before
