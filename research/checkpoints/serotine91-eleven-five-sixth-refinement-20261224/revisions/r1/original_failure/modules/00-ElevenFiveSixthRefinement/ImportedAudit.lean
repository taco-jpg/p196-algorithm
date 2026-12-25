import P196.Direct196Nongrowth.ElevenFiveSixthRefinement

open P196.Direct196Nongrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (h g j c b f a e u : Nat → Nat) (H G V W L : Nat)
    (hh : Admissible H h)
    (hg : Admissible G g) (hj : Admissible G j)
    (hc : Admissible G c) (hb : Admissible G b) (hf : Admissible G f)
    (ha : Admissible V a) (he : Admissible W e)
    (hH : 6 ≤ H) (hGH : G = H+1)
    (hVG : V = G+1) (hWV : W = V+1) (hLW : L = W+1)
    (hh1 : carry h H = 1)
    (hg0 : carry g G = 0) (hj0 : carry j G = 0)
    (hc0 : carry c G = 0) (hb0 : carry b G = 0)
    (hf1 : carry f G = 1) (ha1 : carry a V = 1) (he1 : carry e W = 1)
    (hhg : ∀ i, i < G → nextColumns h H i = g i)
    (hgj : ∀ i, i < G → nextColumns g G i = j i)
    (hjc : ∀ i, i < G → nextColumns j G i = c i)
    (hcb : ∀ i, i < G → nextColumns c G i = b i)
    (hbf : ∀ i, i < G → nextColumns b G i = f i)
    (hfa : ∀ i, i < V → nextColumns f G i = a i)
    (hae : ∀ i, i < W → nextColumns a V i = e i)
    (heu : ∀ i, i < L → nextColumns e W i = u i)
    (hh4 : h 4 = 6 ∨ h 4 = 15)
    (hgp : wordPrefix g 5 = [1,3,10,13,11])
    (hjp : wordPrefix j 5 = [2,7,1,8,4])
    (hcp : wordPrefix c 5 = [4,14,2,16,8])
    (hbp : wordPrefix b 5 = [9,8,6,12,17])
    (hfp : wordPrefix f 5 = [18,16,13,5,16])
    (hap : wordPrefix a 5 = [9,16,11,9,12])
    (hep : wordPrefix e 5 = [10,6,9,2,3]) :
    carry g 5 = 1 ∧ carry j 5 = 0 ∧ carry c 5 = 0 ∧ carry b 5 = 1 ∧
    carry g (G-5) = 1 ∧ carry j (G-5) = 0 ∧
    carry c (G-5) = 0 ∧ carry b (G-5) = 1 ∧
    j 5 = (g 5+1)%10 + (g 5+carry g (G-6))%10 ∧
    c 5 = j 5%10 + (j 5+carry j (G-6))%10 ∧
    b 5 = c 5%10 + (c 5+carry c (G-6))%10 ∧
    f 5 = (b 5+1)%10 + (b 5+carry b (G-6))%10 ∧
    a 5 = (f 5+1)%10 + 6 + carry f (G-5) ∧
    e 5 = (a 5+1)%10 + 2 + carry a (V-5) ∧
    u 5 = e 5%10 + 3 + carry e (W-5) ∧
    g 5 = (h 5+carry h 5)%10 + (h 4+carry h (H-5))%10 ∧
    (g 5 = 10 ∨ g 5 = 11) ∧
    (j 5 = 2 ∨ j 5 = 3 ∨ j 5 = 4) ∧
    4 ≤ c 5 ∧ c 5 ≤ 9 ∧
    (h 5 = 4 ∨ h 5 = 5 ∨ h 5 = 13 ∨ h 5 = 14) ∧
    4 ≤ u 5 ∧ u 5 ≤ 13 ∧
    (g 5 = 10 → f 5 ≤ 4) ∧
    (g 5 = 10 → h 5 = 4 ∨ h 5 = 13) ∧
    (g 5 = 11 → h 5 = 5 ∨ h 5 = 14) ∧
    (9 ≤ u 5 → g 5 = 11 ∧ (h 5 = 5 ∨ h 5 = 14)) := by
  exact P196.Direct196Nongrowth.ElevenFiveSixthRefinement.physical_r5_sixth_refinement
    h g j c b f a e u H G V W L hh hg hj hc hb hf ha he hH hGH hVG hWV hLW hh1 hg0 hj0 hc0 hb0 hf1 ha1 he1 hhg hgj hjc hcb hbf hfa hae heu hh4 hgp hjp hcp hbp hfp hap hep

example
    (t : Nat) (c b f a e d : Nat → Nat) (C B U V W L : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,5]) :
    ((((5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1 ∧
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
    (columnSum e W) W L 11 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,
    columnSum e W 3,columnSum e W 4] = [10,6,9,2,5-2] ∧
  carry (columnSum a V) V = 1 ∧
  carry (columnSum e W) 5 = 0 ∧ carry (columnSum e W) (W-4) = 0 ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,
    columnSum a V 3,columnSum a V 4] ∈
      [[9,16,2,0,5-2],[9,16,2,0,5+7],
       [9,16,11,0,5-2],[9,16,11,0,5+7],[9,16,11,9,5+7]]) ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,5+7] ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 ∧
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈
        ([([9,16,11,9,12],[18,7,4,5,7]),([9,16,11,9,12],[18,7,4,5,16]),([9,16,11,9,12],[18,7,4,14,7]),([9,16,11,9,12],[18,7,4,14,16]),([9,16,11,9,12],[18,7,13,5,7]),([9,16,11,9,12],[18,7,13,5,16]),([9,16,11,9,12],[18,7,13,14,7]),([9,16,11,9,12],[18,7,13,14,16]),([9,16,11,9,12],[18,16,4,5,7]),([9,16,11,9,12],[18,16,4,5,16]),([9,16,11,9,12],[18,16,4,14,7]),([9,16,11,9,12],[18,16,4,14,16]),([9,16,11,9,12],[18,16,13,5,7]),([9,16,11,9,12],[18,16,13,5,16]),([9,16,11,9,12],[18,16,13,14,7]),([9,16,11,9,12],[18,16,13,14,16]),([9,16,11,9,13],[18,7,4,5,8]),([9,16,11,9,13],[18,7,4,5,17]),([9,16,11,9,13],[18,7,4,14,8]),([9,16,11,9,13],[18,7,4,14,17]),([9,16,11,9,13],[18,7,13,5,8]),([9,16,11,9,13],[18,7,13,5,17]),([9,16,11,9,13],[18,7,13,14,8]),([9,16,11,9,13],[18,7,13,14,17]),([9,16,11,9,13],[18,16,4,5,8]),([9,16,11,9,13],[18,16,4,5,17]),([9,16,11,9,13],[18,16,4,14,8]),([9,16,11,9,13],[18,16,4,14,17]),([9,16,11,9,13],[18,16,13,5,8]),([9,16,11,9,13],[18,16,13,5,17]),([9,16,11,9,13],[18,16,13,14,8]),([9,16,11,9,13],[18,16,13,14,17]),([9,16,11,9,14],[18,7,4,5,9]),([9,16,11,9,14],[18,7,4,5,18]),([9,16,11,9,14],[18,7,4,14,18]),([9,16,11,9,14],[18,7,13,5,9]),([9,16,11,9,14],[18,7,13,5,18]),([9,16,11,9,14],[18,7,13,14,18]),([9,16,11,9,14],[18,16,4,5,9]),([9,16,11,9,14],[18,16,4,5,18]),([9,16,11,9,14],[18,16,4,14,18]),([9,16,11,9,14],[18,16,13,5,9]),([9,16,11,9,14],[18,16,13,5,18]),([9,16,11,9,14],[18,16,13,14,18]),([9,16,11,9,15],[18,7,4,5,9]),([9,16,11,9,15],[18,7,13,5,9]),([9,16,11,9,15],[18,16,4,5,9]),([9,16,11,9,15],[18,16,13,5,9])] : List (Word × Word)) ∧
      6 ≤ B ∧ U = B ∧ columnSum b B 0 = 9 ∧
      carry (columnSum b B) B = 0 ∧ carry (columnSum b B) (B-1) = 0 ∧
      [carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1]) ∧
    (6 ≤ C ∧ 6 ≤ B ∧ U = B ∧ B = C ∧
      carry (columnSum c C) C = 0 ∧ carry (columnSum b B) B = 0 ∧
      columnSum f U 0 = 18 ∧ columnSum b B 0 = 9 ∧ columnSum c C 0 = 4 ∧
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) ∈ ([([18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([18,16,4,14,18],[9,8,2,7,9],[4,14,0,13,14]),([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8])] : List (Word × Word × Word))) ∧
    L = C+3 ∧
    [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
      carry (columnSum a V) V,carry (columnSum e W) W] = [0,0,1,1,1] ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ([([9,16,11,9,12],[18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([9,16,11,9,12],[18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,12],[18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,13],[18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,14],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,14],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([9,16,11,9,14],[18,16,4,14,18],[9,8,2,7,9],[4,14,0,13,14]),([9,16,11,9,14],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([9,16,11,9,14],[18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,15],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,15],[18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([9,16,11,9,15],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6])] : List (Word × Word × Word × Word))) ∧
    (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
      wordPrefix (columnSum c C) 5) ∈ ([([18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8])] : List (Word × Word × Word)) ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ([([9,16,11,9,12],[18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([9,16,11,9,12],[18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,12],[18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,13],[18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,14],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,14],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([9,16,11,9,14],[18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8]),([9,16,11,9,15],[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([9,16,11,9,15],[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6])] : List (Word × Word × Word × Word)) ∧
    columnSum f U 3 = 5 ∧
    ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4) ∨
      (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13))) ∧
    (4 ≤ columnSum d L 5 ∧ columnSum d L 5 ≤ 13) ∧
    ∃ (j g h : Nat → Nat) (J G H : Nat),
      Canonical (orbit 196 (t-6)) j J ∧
      Canonical (orbit 196 (t-7)) g G ∧
      Canonical (orbit 196 (t-8)) h H ∧
      9 ≤ H ∧ J = C ∧ G = J ∧ U = G ∧
      G = H+1 ∧ V = G+1 ∧ W = V+1 ∧ L = W+1 ∧
      wordPrefix (columnSum h H) 5 ∈ ([[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] : List Word) ∧
      wordPrefix (columnSum g G) 5 = [1,3,10,13,11] ∧
      wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
      wordPrefix (columnSum b B) 5 = [9,8,6,12,17] ∧
      wordPrefix (columnSum f U) 5 = [18,16,13,5,16] ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,12] ∧
      wordPrefix (columnSum e W) 5 = [10,6,9,2,3] ∧
      carry (columnSum h H) H = 1 ∧ carry (columnSum g G) G = 0 ∧
      carry (columnSum j J) J = 0 ∧ carry (columnSum c C) C = 0 ∧
      carry (columnSum b B) B = 0 ∧ carry (columnSum f U) U = 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
      [carry (columnSum h H) H,carry (columnSum g G) G,carry (columnSum j J) J,
        carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,0,0,1,1,1] ∧
      carry (columnSum g G) 5 = 1 ∧ carry (columnSum j J) 5 = 0 ∧ carry (columnSum c C) 5 = 0 ∧ carry (columnSum b B) 5 = 1 ∧
      carry (columnSum g G) (G-5) = 1 ∧ carry (columnSum j J) (J-5) = 0 ∧
      carry (columnSum c C) (C-5) = 0 ∧ carry (columnSum b B) (B-5) = 1 ∧
      (columnSum j J) 5 = ((columnSum g G) 5+1)%10 + ((columnSum g G) 5+carry (columnSum g G) (G-6))%10 ∧
      (columnSum c C) 5 = (columnSum j J) 5%10 + ((columnSum j J) 5+carry (columnSum j J) (J-6))%10 ∧
      (columnSum b B) 5 = (columnSum c C) 5%10 + ((columnSum c C) 5+carry (columnSum c C) (C-6))%10 ∧
      (columnSum f U) 5 = ((columnSum b B) 5+1)%10 + ((columnSum b B) 5+carry (columnSum b B) (B-6))%10 ∧
      (columnSum a V) 5 = ((columnSum f U) 5+1)%10 + 6 + carry (columnSum f U) (U-5) ∧
      (columnSum e W) 5 = ((columnSum a V) 5+1)%10 + 2 + carry (columnSum a V) (V-5) ∧
      (columnSum d L) 5 = (columnSum e W) 5%10 + 3 + carry (columnSum e W) (W-5) ∧
      (columnSum g G) 5 = ((columnSum h H) 5+carry (columnSum h H) 5)%10 + ((columnSum h H) 4+carry (columnSum h H) (H-5))%10 ∧
      ((columnSum g G) 5 = 10 ∨ (columnSum g G) 5 = 11) ∧
      ((columnSum j J) 5 = 2 ∨ (columnSum j J) 5 = 3 ∨ (columnSum j J) 5 = 4) ∧
      4 ≤ (columnSum c C) 5 ∧ (columnSum c C) 5 ≤ 9 ∧
      ((columnSum h H) 5 = 4 ∨ (columnSum h H) 5 = 5 ∨ (columnSum h H) 5 = 13 ∨ (columnSum h H) 5 = 14) ∧
      4 ≤ (columnSum d L) 5 ∧ (columnSum d L) 5 ≤ 13 ∧
      ((columnSum g G) 5 = 10 → (columnSum f U) 5 ≤ 4) ∧
      ((columnSum g G) 5 = 10 → (columnSum h H) 5 = 4 ∨ (columnSum h H) 5 = 13) ∧
      ((columnSum g G) 5 = 11 → (columnSum h H) 5 = 5 ∨ (columnSum h H) 5 = 14) ∧
      (9 ≤ (columnSum d L) 5 → (columnSum g G) 5 = 11 ∧ ((columnSum h H) 5 = 5 ∨ (columnSum h H) 5 = 14)) := by
  exact P196.Direct196Nongrowth.ElevenFiveSixthRefinement.actual196_r5_sixth_refinement
    t c b f a e d C B U V W L hc hb hf ha he hd hL hcurrent

#print axioms P196.Direct196Nongrowth.ElevenFiveSixthRefinement.physical_r5_sixth_refinement
#print axioms P196.Direct196Nongrowth.ElevenFiveSixthRefinement.actual196_r5_sixth_refinement
