import SeventeenOneU26OneUpperCanonicalFilter

namespace P196.Research.SeventeenOneU26OneUpperCanonicalFilterLiteral
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111ZeroNineFutureEntry
open P196.Research.OneEightLow111ZeroPositiveMatchedReturn
open P196.Research.OneEightLow111FourteenUpperReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

theorem literal_same_u26_one_phase_b_zero_fourteen_canonical_filtered_return
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 →
    U 29=9 →
    U 31=9 →
    P 31=16 →
    U 32=6 →
    Q U L 32=9 →
    U 33=9 →
    U 35=9 →
    Q U L 35=0 →
    Q U L 36=1 →
    Q U L 37=8 →
    Q U L 40=1 →
    (((((((((
    (
    (
    (
    (
    (((((((((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
    carry P (W-39)=0 ∧ carry P 40=0 ∧
    carry U 40=0 ∧ carry (T U L) 40=1 ∧ carry (R U L) 40=0 ∧
    carry (Q U L) 39=0 ∧ nextColumns (Q U L) L 39=9 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q U L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-40)=1 ∧
    ((P 39=4 ∧ A 39=2+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=5 ∧ T U L 39=11 ∧ R U L 39=4 ∧ Q U L 39=8 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=0) ∨
     (P 39=5 ∧ A 39=3+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=6 ∧ T U L 39=13 ∧ R U L 39=8 ∧ Q U L 39=17 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=1))) ∧
    42≤V ∧ 44≤L ∧ P 39=5 ∧ Q U L 39=17 ∧
    U 40=7 ∧ T U L 40=14 ∧ R U L 40=10 ∧
    carry U (L-41)=0 ∧ carry (T U L) (L-41)=1 ∧ carry (R U L) (L-41)=1 ∧
    carry U 41=0 ∧ carry (T U L) 41=1 ∧ carry (R U L) 41=1 ∧
    carry (Q U L) 40=1 ∧
    nextColumns (Q U L) L 40=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 40=9 ∧
    carry (nextColumns (Q U L) L) 40=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 40=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-41)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-41)=1 ∧
    carry (Q U L) 41=0 ∧
    nextColumns (Q U L) L 41=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 41=9 ∧
    carry (nextColumns (Q U L) L) 41=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 41=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-42)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-42)=1 ∧
    ((P 40=2 ∧ A 40=9 ∧ carry A (V-39)=1 ∧ carry A (V-40)=0 ∧
      carry A (V-41)=0 ∧ carry A 41=1) ∨
     (P 40=11 ∧ A 40=8+9*carry A (V-40) ∧ carry A 41=carry A (V-40))) ∧
    (P 41=6 ∨ P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((U 41=8 ∧ T U L 41=16 ∧ R U L 41=13 ∧ Q U L 41=8 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=0 ∧ carry (R U L) (L-42)=1) ∨
     (U 41=9 ∧ T U L 41=18 ∧ R U L 41=18 ∧ Q U L 41=17 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=1 ∧ carry (R U L) (L-42)=0))) ∧
    (P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((P 41=7 ∧ carry P 42=0 ∧ carry P (W-41)=0) ∨
     ((P 41=15 ∨ P 41=16) ∧ carry P 42=1 ∧ carry P (W-41)=1)) ∧
    (P 41=15 → U 41=8 ∧ Q U L 41=8) ∧
    (P 41=7 ∨ P 41=16 → U 41=9 ∧ Q U L 41=17) ∧
    ((P 40=2 ∧ P 41=15 ∧ A 41=5 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=2 ∧ P 41=16 ∧ A 41=6 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=7 ∧ A 41=9 ∧ carry A (V-40)=1 ∧ carry A (V-41)=0 ∧
       carry A (V-42)=0 ∧ carry A 42=1) ∨
     (P 40=11 ∧ P 41=15 ∧ A 41=7+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=16 ∧ A 41=8+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L))) ∧
    44≤V ∧ 46≤L ∧ P 41=16 ∧ U 41=9 ∧ Q U L 41=17 ∧
    P 42=9 ∧ carry P 43=1 ∧ carry P (W-42)=0 ∧ carry P (W-43)=0 ∧
    U 42=6 ∧ T U L 42=13 ∧ carry U (L-43)=1 ∧
    carry U 43=0 ∧ carry (T U L) 43=1 ∧ carry (R U L) 43=0 ∧
    carry (Q U L) 42=1 ∧ carry (Q U L) 43=1 ∧
    carry (nextColumns (Q U L) L) 42=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 42=0 ∧
    nextColumns (Q U L) L 42+1=Q U L 42 ∧
    ((R U L 42=7 ∧ Q U L 42=15 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=7 ∧ Q U L 42=16 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=1) ∨
     (R U L 42=8 ∧ Q U L 42=17 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=8 ∧ Q U L 42=18 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=1)) ∧
    ((P 40=2 ∧ A 42=3+9*carry A (V-42) ∧ carry A 43=carry A (V-42)) ∨
     (P 40=11 ∧ A 42=1+9*carry A (V-42) ∧ carry A 43=carry A (V-42)))) ∧
    (Q U L 42=15 →
    45≤V ∧ 47≤L ∧ T U L 43=9 ∧ R U L 43=9 ∧ Q U L 43=18 ∧
    carry U (L-44)=1 ∧ carry (T U L) (L-44)=0 ∧ carry (R U L) (L-44)=0 ∧
    carry (T U L) 44=1 ∧ carry (R U L) 44=0 ∧ carry (Q U L) 44=1 ∧
    nextColumns (Q U L) L 43=15 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 43=11+carry (nextColumns (Q U L) L) ((L+1)-44) ∧
    carry (nextColumns (Q U L) L) 43=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 43=0 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 42=9 ∧
    ((U 43=9 ∧ P 43=9 ∧ carry U 44=0) ∨ (U 43=14 ∧ P 43=4 ∧ carry U 44=1)) ∧
    ((P 40=2 ∧ A 43+3=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43)) ∨
     (P 40=11 ∧ A 43+1=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43))))) ∧
    (Q U L 42=15 →
    46≤V ∧ 48≤L ∧ U 43=14 ∧ P 43=4 ∧
    9≤U 44 ∧ U 44≤11 ∧ 5≤P 44 ∧ P 44≤7 ∧ P 44+4=U 44 ∧
    carry P (W-44)=0 ∧ carry P 44=0 ∧ carry P 45=0 ∧ carry U 44=1 ∧
    carry (nextColumns (Q U L) L) 44=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 44=1 ∧
    Q U L 44≠17 ∧ Q U L 44≠18 ∧
    ((P 40=2 ∧ A 44+1=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44)) ∨
     (P 40=11 ∧ A 44+3=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44))))) ∧
    (Q U L 42=15 →
    carry U 45=1 ∧ carry (T U L) 45=0 ∧ carry (R U L) 45=0 ∧
    ((U 44=9 ∧ T U L 44=0 ∧ R U L 44=1 ∧ Q U L 44=2 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=9 ∧ T U L 44=0 ∧ R U L 44=2 ∧ Q U L 44=5 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=3 ∧ Q U L 44=6 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=3 ∧ Q U L 44=7 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=4 ∧ Q U L 44=9 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=2 ∧ R U L 44=5 ∧ Q U L 44=10 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=10 ∧ T U L 44=2 ∧ R U L 44=5 ∧ Q U L 44=11 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=7 ∧ Q U L 44=14 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=7 ∧ Q U L 44=15 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=8 ∧ Q U L 44=16 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=0)))) ∧
    (Q U L 42=15 → Q U L 44≠16)) ∧
    (Q U L 42=15 → Q U L 44=15 →
      47≤V ∧ 49≤L ∧ P 44=7 ∧ P 45=11 ∧ carry P 45=0 ∧ carry P 46=1 ∧
      carry P (W-45)=1 ∧ U 45=9 ∧ T U L 45=9 ∧ R U L 45=18 ∧ Q U L 45=17 ∧
      carry U 46=1 ∧ carry (T U L) 46=0 ∧ carry (R U L) 46=1 ∧
      carry U (L-46)=0 ∧ carry (T U L) (L-46)=0 ∧ carry (R U L) (L-46)=1 ∧
      ((P 40=2 ∧ A 45=5+9*carry A (V-45) ∧ carry A 46=carry A (V-45)) ∨
       (P 40=11 ∧ A 45=7+9*carry A (V-45) ∧ carry A 46=carry A (V-45))))) ∧
    (Q U L 42=15 → Q U L 44=15 →
      48≤V ∧ 50≤L ∧ (U 46=2 ∨ U 46=3 ∨ U 46=4) ∧
      (Q U L 46=1 ∨ Q U L 46=2 ∨ Q U L 46=3 ∨ Q U L 46=6 ∨ Q U L 46=7 ∨ Q U L 46=8 ∨ Q U L 46=10 ∨ Q U L 46=11 ∨ Q U L 46=12 ∨ Q U L 46=15 ∨ Q U L 46=16 ∨ Q U L 46=17) ∧
      nextColumns (Q U L) L 45=14 ∧
      (nextColumns (nextColumns (Q U L) L) (L+1) 45=9 ∨
        nextColumns (nextColumns (Q U L) L) (L+1) 45=10) ∧
      carry (nextColumns (Q U L) L) 46=1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 46=1 ∧
      ((U 46=2 ∧ P 46=9) ∨ (U 46=3 ∧ P 46=10) ∨ (U 46=4 ∧ P 46=11)) ∧
      carry P 47=1 ∧ carry P (W-46)=1 ∧
      ((P 40=2 ∧ A 46+5=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46)) ∨
       (P 40=11 ∧ A 46+7=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46))) ∧
      (U 46=4 → T U L 46=9 ∧ R U L 46=18 ∧ Q U L 46=17 ∧
       carry U 47=0 ∧ carry (T U L) 47=0 ∧ carry (R U L) 47=1 ∧
       carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=0))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      49≤V ∧ 51≤L ∧ P 46=11 ∧ P 47=9 ∧ carry P 48=1 ∧
      carry U 48=0 ∧ carry (T U L) 48=0 ∧ carry (R U L) 48=0 ∧
      ((U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧ Q U L 47=15 ∧
        carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=0 ∧
        carry P (W-47)=0 ∧ carry P (W-48)=0) ∨
       (U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧ Q U L 47=16 ∧
        carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=1 ∧
        carry P (W-47)=0 ∧ carry P (W-48)=0) ∨
       (U 47=2 ∧ T U L 47=4 ∧ R U L 47=8 ∧ Q U L 47=17 ∧
        carry U (L-48)=0 ∧ carry (T U L) (L-48)=0 ∧ carry (R U L) (L-48)=0 ∧
        carry P (W-47)=1 ∧ carry P (W-48)=1)) ∧
      ((P 40=2 ∧ A 47=3+9*carry A (V-47) ∧ carry A 48=carry A (V-47)) ∨
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=2 →
      48≤V ∧ 50≤L ∧ P 46=9 ∧ carry P (W-47)=1 ∧
      9≤P 47 ∧ P 47≤14 ∧ P 47=U 47+9 ∧ U 47≤5 ∧ carry P 48=1 ∧
      carry U 47=0 ∧ carry (T U L) 47=0 ∧ carry (R U L) 47=1 ∧
      ((U 46=2 ∧ T U L 46=5 ∧ R U L 46=10 ∧ Q U L 46=1 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=0) ∨
       (U 46=2 ∧ T U L 46=5 ∧ R U L 46=10 ∧ Q U L 46=2 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=1) ∨
       (U 46=2 ∧ T U L 46=5 ∧ R U L 46=11 ∧ Q U L 46=3 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=1 ∧ carry (R U L) (L-47)=0)))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → U 47=2 →
      50≤V ∧ 52≤L ∧ P 47=9 ∧ P 48=U 48+9 ∧ carry P 49=1 ∧
      carry U 49=0 ∧ carry (T U L) 49=0 ∧ carry (R U L) 49=0 ∧
      ((U 48=0 ∧ T U L 48=0 ∧ R U L 48=0 ∧ Q U L 48=1 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=0 ∧ T U L 48=0 ∧ R U L 48=1 ∧ Q U L 48=2 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=0 ∧ T U L 48=0 ∧ R U L 48=1 ∧ Q U L 48=3 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=0 ∧ T U L 48=1 ∧ R U L 48=3 ∧ Q U L 48=6 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=0 ∧ T U L 48=1 ∧ R U L 48=3 ∧ Q U L 48=7 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=4 ∧ Q U L 48=8 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=5 ∧ Q U L 48=10 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=5 ∧ Q U L 48=11 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=1 ∧ T U L 48=3 ∧ R U L 48=6 ∧ Q U L 48=12 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=3 ∧ R U L 48=7 ∧ Q U L 48=15 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=2 ∧ T U L 48=4 ∧ R U L 48=8 ∧ Q U L 48=16 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=2 ∧ T U L 48=4 ∧ R U L 48=8 ∧ Q U L 48=17 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=1)) ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      49≤V ∧ 51≤L ∧ P 47=9 ∧ U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧
      carry P 48=1 ∧ carry P (W-47)=0 ∧ carry P (W-48)=0 ∧
      carry U 48=0 ∧ carry (T U L) 48=0 ∧ carry (R U L) 48=0 ∧ 9≤U 48 ∧
      ((Q U L 47=15 ∧ carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=0) ∨
       (Q U L 47=16 ∧ carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=1)) ∧
      ((P 40=2 ∧ A 47=3+9*carry A (V-47) ∧ carry A 48=carry A (V-47)) ∨
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      50≤V ∧ 52≤L ∧ Q U L 47=15 ∧ carry P 49=0 ∧
      carry U 49=1 ∧ carry (T U L) 49=1 ∧ carry (R U L) 49=0 ∧
      nextColumns (Q U L) L 48=9 ∧
      nextColumns (nextColumns (Q U L) L) (L+1) 48=9 ∧
      carry (nextColumns (Q U L) L) 49=1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 49=1 ∧
      carry (nextColumns (Q U L) L) ((L+1)-49)=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-49)=0 ∧
      ((U 48=15 ∧ T U L 48=10 ∧ R U L 48=1 ∧ Q U L 48=3 ∧ P 48=5 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=16 ∧ T U L 48=13 ∧ R U L 48=6 ∧ Q U L 48=12 ∧ P 48=6 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0)) ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      P 49≤13 ∧
      nextColumns (nextColumns (Q U L) L) (L+1) 49=9 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 50=1 ∧
      carry (nextColumns (Q U L) L) ((L+1)-50)=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-50)=0 ∧
      ((Q U L 49=1 ∧ nextColumns (Q U L) L 49=4 ∧ carry (nextColumns (Q U L) L) 50=0) ∨
       (Q U L 49=6 ∧ nextColumns (Q U L) L 49=9 ∧ carry (nextColumns (Q U L) L) 50=1) ∨
       (Q U L 49=10 ∧ nextColumns (Q U L) L 49=4 ∧ carry (nextColumns (Q U L) L) 50=0) ∨
       (Q U L 49=15 ∧ nextColumns (Q U L) L 49=9 ∧ carry (nextColumns (Q U L) L) 50=1)) ∧
      ((Q U L 48=3 ∧ carry U 50=0 ∧ carry (T U L) 50=1 ∧ carry (R U L) 50=1 ∧
        ((U 49=6 ∧ T U L 49=14 ∧ R U L 49=10 ∧ Q U L 49=1 ∧ (P 49=1 ∨ P 49=10) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=1 ∧ carry (R U L) (L-50)=1) ∨
         (U 49=7 ∧ T U L 49=16 ∧ R U L 49=13 ∧ Q U L 49=6 ∧ (P 49=2 ∨ P 49=11) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=17 ∧ R U L 49=15 ∧ Q U L 49=10 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=18 ∧ R U L 49=17 ∧ Q U L 49=15 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1))) ∨
       (Q U L 48=12 ∧ carry U 50=1 ∧ carry (T U L) 50=0 ∧ carry (R U L) 50=0 ∧
        ((U 49=10 ∧ T U L 49=1 ∧ R U L 49=3 ∧ Q U L 49=6 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=10 ∧ T U L 49=2 ∧ R U L 49=5 ∧ Q U L 49=10 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=11 ∧ T U L 49=3 ∧ R U L 49=7 ∧ Q U L 49=15 ∧ P 49=5 ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1)))) ∧
      (∃ base, base≤3 ∧ A 48=base+9*carry A (V-48) ∧ carry A 49=carry A (V-48) ∧
        P 49≤base+10 ∧ ((A 49+base=P 49+9*carry A (V-49) ∧ carry A 50=carry A (V-49)) ∨
         (A 49=9 ∧ carry A (V-48)=1 ∧ carry A (V-49)=0 ∧ carry A (V-50)=0 ∧ carry A 50=1 ∧ P 49+1=base) ∨
         (A 49=9 ∧ carry A (V-48)=0 ∧ carry A (V-49)=1 ∧ carry A (V-50)=1 ∧ carry A 50=0 ∧ P 49=base+10))))
    ) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      U 49≠7 ∧ (Q U L 48=3 → Q U L 49≠6))
    ) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      U 49≠6 ∧
      ((Q U L 48=3 ∧ carry U 50=0 ∧ carry (T U L) 50=1 ∧ carry (R U L) 50=1 ∧
        ((U 49=8 ∧ T U L 49=17 ∧ R U L 49=15 ∧ Q U L 49=10 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=18 ∧ R U L 49=17 ∧ Q U L 49=15 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1))) ∨
       (Q U L 48=12 ∧ carry U 50=1 ∧ carry (T U L) 50=0 ∧ carry (R U L) 50=0 ∧
        ((U 49=10 ∧ T U L 49=1 ∧ R U L 49=3 ∧ Q U L 49=6 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=10 ∧ T U L 49=2 ∧ R U L 49=5 ∧ Q U L 49=10 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=11 ∧ T U L 49=3 ∧ R U L 49=7 ∧ Q U L 49=15 ∧ P 49=5 ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1)))))
    ) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
      51≤V ∧ 53≤L ∧
      U 50=4 ∧ T U L 50=9 ∧ R U L 50=9 ∧ Q U L 50=9 ∧
      carry U 51=0 ∧ carry (T U L) 51=1 ∧ carry (R U L) 51=1 ∧
      carry U (L-51)=1 ∧ carry (T U L) (L-51)=0 ∧ carry (R U L) (L-51)=0 ∧
      carry P 50=P 49/10 ∧
      ((P 50=1 ∧ carry P (W-50)=0 ∧ carry P 51=0) ∨
       (P 50=10 ∧ carry P (W-50)=1 ∧ carry P 51=1)))
    ) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
      52≤V ∧ 54≤L ∧
    52<W ∧ 9≤U (51) ∧ U (51)≤11 ∧
    carry U (L-(52))≤1 ∧ carry (nextColumns U L) (L-(52))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(52))≤1 ∧
    ((U (51)=9 ∧ nextColumns U L (51)=9 ∧
       nextColumns (nextColumns U L) L (51)=9 ∧
       nextColumns (nextColumns (nextColumns U L) L) L (51)=9 ∧
       carry U (L-(52))=1 ∧ carry (nextColumns U L) (L-(52))=0 ∧
       carry (nextColumns (nextColumns U L) L) (L-(52))=0) ∨
     (U (51)=10 ∧ nextColumns U L (51)=carry U (L-(52)) ∧
       nextColumns (nextColumns U L) L (51)=
         1+2*carry U (L-(52))+carry (nextColumns U L) (L-(52)) ∧
       nextColumns (nextColumns (nextColumns U L) L) L (51)=
         3+4*carry U (L-(52))+2*carry (nextColumns U L) (L-(52))+
           carry (nextColumns (nextColumns U L) L) (L-(52))) ∨
     (U (51)=11 ∧ nextColumns U L (51)=2+carry U (L-(52)) ∧
       nextColumns (nextColumns U L) L (51)=
         5+2*carry U (L-(52))+carry (nextColumns U L) (L-(52)) ∧
       nextColumns (nextColumns (nextColumns U L) L) L (51)=
         11+4*carry U (L-(52))+2*carry (nextColumns U L) (L-(52))+
           carry (nextColumns (nextColumns U L) L) (L-(52)))) ∧
    ((U (51)=9 ∧
       ((P (51)=8 ∧ carry P (W-(51))=0) ∨
        (P (51)=17 ∧ carry P (W-(51))=1))) ∨
     (U (51)=10 ∧
       ((P 50=1 ∧ P (51)=9 ∧ carry P (W-(51))=0 ∧ carry P (W-(52))=0) ∨
        (P (51)=18 ∧ carry P (W-(51))=1))) ∨
     (U (51)=11 ∧ P 50=1 ∧ P (51)=9 ∧
       carry P (W-(51))=1 ∧ carry P (W-(52))=1)) ∧
    carry U (52)=U (51)/10 ∧
    carry (nextColumns U L) (52)=(nextColumns U L (51)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (52)=
      (nextColumns (nextColumns U L) L (51)+1)/10 ∧
    carry P (52)=(P (51)+P 50/10)/10
    )
    ) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
    ∃ j, 50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)
    )) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
    ∃ j, 50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
    ∃ j, 50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
      ∃ j, (50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
    ∃ j, ((50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
    ∃ j, (((50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
    ∃ j, ((((50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
    ∃ j, (((((50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9)))))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
      ∃ j, ((((((50≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, 50≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(50+1))) ∧
      (∀ k, 50<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, 50≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9)))))) ∧
          ((((((((U (exit+1)=0 → (U (exit+1)=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0) ∧ carry U (L-((exit+1)+1))=1 ∧
  nextColumns U L (exit+1)=2 ∧
  ((nextColumns (nextColumns U L) L (exit+1)=5 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=11 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=0) ∨
   (nextColumns (nextColumns U L) L (exit+1)=6 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=13 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=0) ∨
   (nextColumns (nextColumns U L) L (exit+1)=6 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=14 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=1)) ∧
  carry U ((exit+1)+1)=0 ∧ carry (nextColumns U L) ((exit+1)+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) ((exit+1)+1)=0)) ∧
          (∀ k, exit+1≤k → k<W → (((P k = 9 ∧ carry P (k + 1) = 1 ∧ carry P (W - k) = 0) → carry U (L-(k+1))=1) ∧
  ((P k = 9 ∧ carry P (k + 1) = 0 ∧ carry P (W - k) = 1) → carry U (L-(k+1))=0)))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → ((nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=14 ∧
    ((exit+2)+1<W ∧ (P (exit+2) = 9 ∧ carry P ((exit+2) + 1) = 1 ∧ carry P (W - (exit+2)) = 0) ∧
  U (exit+2)=9 ∧ nextColumns U L (exit+2)=9 ∧
  nextColumns (nextColumns U L) L (exit+2)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+2)=9 ∧
  carry U (exit+2)=0 ∧ carry (nextColumns U L) (exit+2)=0 ∧
  carry (nextColumns (nextColumns U L) L) (exit+2)=0 ∧
  carry U (L-((exit+2)+1))=1 ∧ carry (nextColumns U L) (L-((exit+2)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-((exit+2)+1))=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (exit+2)=1 ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (exit+2)=
    4+carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)) ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (exit+2)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (exit+2)=1) ∧ (carry (nextColumns (nextColumns (nextColumns U L) L) L) ((exit+2)+1)=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-((exit+2)+1))=
    carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)) ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((exit+2)+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((exit+2)+1)=1 ∧
  (nextColumns (nextColumns (nextColumns U L) L) L ((exit+2)+1)=9 →
    nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((exit+2)+1)=
      (9+carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))%10))) ∧
  ((∃ base, base ≤ 9 ∧ (A (exit+2) = base + 9 * carry A (V - (exit+2)) ∧
  carry A ((exit+2) + 1) = carry A (V - (exit+2)))) ∨ (A (exit+2) = 9 ∧ carry A ((exit+2) + 1) = 1 ∧ carry A (V - (exit+2)) = 0) ∨ (A (exit+2) = 9 ∧ carry A ((exit+2) + 1) = 0 ∧ carry A (V - (exit+2)) = 1))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (∃ finish base, exit+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    ((U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((exit+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (exit+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, exit+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<finish →
      (s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        ((nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (
  ∃ finish base, (exit+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    (
  (U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((exit+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (exit+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, exit+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<finish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L finish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠17) ∧
  (
  (U finish=17 →
    ¬(carry U (L-(finish+1))=0 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1) ∧
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧
  (U finish=18 →
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=0))))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (
  ∃ finish base, ((exit+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    (
  (U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((exit+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (exit+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, exit+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<finish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L finish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠17) ∧
  (
  (U finish=17 →
    ¬(carry U (L-(finish+1))=0 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1) ∧
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧
  (U finish=18 →
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=0))))) ∧
    (U finish=14 →
      (
  ∃ upperFinish upperBase, (finish+1)<upperFinish ∧ upperFinish+1<W ∧ upperFinish<V ∧
    (upperBase=5 ∨ upperBase=7 ∨ upperBase=8 ∨ upperBase=9) ∧
    (P upperFinish = upperBase + 9 * carry P (W - upperFinish) ∧
  carry P (upperFinish + 1) = carry P (W - upperFinish)) ∧ P upperFinish=upperBase+9 ∧
    carry P (upperFinish+1)=1 ∧ carry P (W-upperFinish)=1 ∧ U upperFinish+1=upperBase ∧
    (U upperFinish=4 ∨ U upperFinish=6 ∨ U upperFinish=7 ∨ U upperFinish=8) ∧
    carry U upperFinish=1 ∧ carry (nextColumns U L) upperFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) upperFinish=0 ∧
    carry U (L-upperFinish)=0 ∧ carry (nextColumns U L) (L-upperFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-upperFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(upperFinish+1))
  let b := carry T (L-(upperFinish+1))
  let c := carry R (L-(upperFinish+1))
  (U upperFinish=4 ∧ T upperFinish=9 ∧ R upperFinish=9 ∧ Q upperFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U upperFinish=6 ∧ T upperFinish=14 ∧ R upperFinish=9 ∧ Q upperFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U upperFinish=7 ∧ T upperFinish=15+a ∧ R upperFinish=10+2*a+b ∧ Q upperFinish=4*a+2*b+c) ∨
  (U upperFinish=8 ∧ T upperFinish=17+a ∧ R upperFinish=14+2*a+b ∧ Q upperFinish=8+4*a+2*b+c) ∨
  (U upperFinish=9 ∧ T upperFinish=9 ∧ R upperFinish=9 ∧ Q upperFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A upperFinish = base + 9 * carry A (V - upperFinish) ∧
  carry A (upperFinish + 1) = carry A (V - upperFinish))) ∨ (A upperFinish = 9 ∧ carry A (upperFinish + 1) = 1 ∧ carry A (V - upperFinish) = 0) ∨ (A upperFinish = 9 ∧ carry A (upperFinish + 1) = 0 ∧ carry A (V - upperFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-upperFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L upperFinish=((nextColumns (nextColumns (nextColumns U L) L) L) upperFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) upperFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) upperFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-upperFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L upperFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) upperFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) upperFinish=1)))) ∧
    (∀ s, (finish+1)≤s → s<upperFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (finish+1)<s → s<upperFinish → U s=9))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (
∃ lowerFinish lowerBase, ((exit+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((exit+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (exit+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, exit+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (
  ∃ noSixFinish noSixBase, ((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (∃ lowerFinish lowerBase, ((exit+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((exit+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (exit+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, exit+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (∃ noSixFinish noSixBase, (((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)) ∧
    (∃ resolved, noSixFinish≤resolved ∧ resolved+1<W ∧ resolved<V ∧
    ((∃ base, base ≤ 9 ∧ (A resolved = base + 9 * carry A (V - resolved) ∧
  carry A (resolved + 1) = carry A (V - resolved))) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 1 ∧ carry A (V - resolved) = 0) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 0 ∧ carry A (V - resolved) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=((nextColumns (nextColumns (nextColumns U L) L) L) resolved+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1)))) ∧ (((∃ base, (base=8 ∨ base=9) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base+9 ∧
      carry P (resolved+1)=1 ∧ carry P (W-resolved)=1 ∧ U resolved+1=base) ∧
    (U resolved=7 ∨ U resolved=8) ∧
    carry U resolved=1 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U resolved=6 ∧ T resolved=14 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=15+a ∧ R resolved=10+2*a+b ∧ Q resolved=4*a+2*b+c) ∨
  (U resolved=8 ∧ T resolved=17+a ∧ R resolved=14+2*a+b ∧ Q resolved=8+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1)))))))))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (∃ lowerFinish lowerBase, ((exit+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((exit+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (exit+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, exit+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (∃ noSixFinish noSixBase, (((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)) ∧
    (∃ resolved, (noSixFinish≤resolved ∧ resolved+1<W ∧ resolved<V ∧
    ((∃ base, base ≤ 9 ∧ (A resolved = base + 9 * carry A (V - resolved) ∧
  carry A (resolved + 1) = carry A (V - resolved))) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 1 ∧ carry A (V - resolved) = 0) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 0 ∧ carry A (V - resolved) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=((nextColumns (nextColumns (nextColumns U L) L) L) resolved+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1)))) ∧ (((∃ base, (base=8 ∨ base=9) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base+9 ∧
      carry P (resolved+1)=1 ∧ carry P (W-resolved)=1 ∧ U resolved+1=base) ∧
    (U resolved=7 ∨ U resolved=8) ∧
    carry U resolved=1 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U resolved=6 ∧ T resolved=14 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=15+a ∧ R resolved=10+2*a+b ∧ Q resolved=4*a+2*b+c) ∨
  (U resolved=8 ∧ T resolved=17+a ∧ R resolved=14+2*a+b ∧ Q resolved=8+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L resolved=9 →
      (((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1)))))))))))) := by
  exact P196.Research.SeventeenOneU26OneUpperCanonicalFilter.same_u26_one_phase_b_zero_fourteen_canonical_filtered_return A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine

#check literal_same_u26_one_phase_b_zero_fourteen_canonical_filtered_return
#print axioms literal_same_u26_one_phase_b_zero_fourteen_canonical_filtered_return

end P196.Research.SeventeenOneU26OneUpperCanonicalFilterLiteral
