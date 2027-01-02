# Dual nested parity-defect support relay

Analytic proof and literal arithmetic audit only; no new Lean theorem, recurrent component, or Lychrel existence claim. Extends the opposite-orientation support-repick note in this directory.

Let x=10, U_r=(x^r−1)/9. Let m,u even, u>=4, i odd with i>=u+5, and k even with k>=i+7 and k<m/2−3. Put j=m−1−i (even), l=m−1−k (odd), v=m+1−u. Define I=x^i,J=x^j,K=x^k,L=x^l; g=j−i,h=l−k; D=(J−I)−(L−K). The guard gives h>=7 and separation of the four contact collars. The core complementary binary B is 1 on even positions >=u and odd positions >=v, 0 otherwise, length m. Let z0=99(6U_m−3B), z_t actual original clock orbit. Core z1 is palindrome and not used as safe source.

Actual source n0=99(6U_m−3(B+I−J−K+L)); first defect reverses B_i0→1 and B_j1→0; nested opposite reverses B_k1→0,B_l0→1. True n_t=f^t(n0) has
  n1=z1+99[−6I+6J+I U_g+6K−6L−K U_h]
  n2=z2+1199D
  n3=z3+2288D
  n4=z4+4466D
  n5=z5+48026D.

Widths m+2,m+2,m+3,m+3,m+4,m+4 respectively. All rows safe: n0 leading3/units4; n2 leading1/units4; n3 high59/end85; n4 leading1/units0; n5 leading2/units1. For n1, n2−2n1=−99(I U_g−K U_h)<0 because the nested interval is strictly inside the outer. All caps separated from modifications by guard.

## Source-local carry proof

For full normalized n=99E of quotient width t, define q_k=e_(k−2)−e_k, beta_k=[q_k−beta_(k−1)<0], outside e zero. Then f(n)/99=E−R_t(E)+B*, B*=sum beta_k x^(t−k), k=0..t. Core and single-opposite orientation carry formulas are in the previous note.

Outer opposite defect contributes +[i+2,j+1] to beta0. Within that stock beta is1, so the inner opposite perturbation removes [k+2,l+1], whose reflection is [k,l−1]. Relative to outer-only, delta E1=6K−6L−K U_h.

Outer-only E1 in nested region alternates even8/odd3. Inner normalized effect makes k,k+1=(3,3), middle alternating7/2, l,l+1=(7,7), as carries +1 and −1 occur only at these caps. Relative beta1 removes [k,k+1],[k+3,l−1],{l+2}, and reflected digit effect is −5L−x^(k+1)U_(h−2)+4K−x^(k−1). Substituting gives delta E2=12K−12L−K U_h.

Let S(p,q)=x^p U_(q−p+2) on [p,q+1], pal under quotient axis m. At n2, combined repick M2=n2−99[S(i,j)−S(k,l)] has same f. In inner region actual pre-repick digits are k,k+1=(6,6), middle alternating4/5 and l,l+1=(4,4), in outer-only baseline even5/odd6. Subtract outer S/add inner S restores exactly these markers against core alternating4/5. The lag2 beta1/0 thresholds at k,k+1,k+2,k+3,l,l+1,l+2,l+3 remain identical before/after; outer boundaries unaffected. Both shifts pal, digitwise carry-free. In M2 inner delta digits against outer-only M2: +2,+1 at k,k+1 and −1 at l, beta gain outer [i+2,j+1], removal inner [k+2,l+1]. Thus exact n3 pure coefficient2288D.

At n3, M3=n3−198[S(i,j)−S(k,l)] same-next. Inner event relative outer-only n3 plateau1 normalizes to local 32,0^(h−2),880 (k..l+2); relative outer-only M3 plateau8 it becomes 22,0^(h−2),888. The extra difference of E−R(E) over outer-only repick is x^(l+1)+x^(l+2)−x^k−x^(k−1), since the additional digit-change profile is −8 at k, −7 on [k+1,l+1], +1 at l+2, and numeric change 2S(k,l). Extra beta changes − at k,k+1 and + at l+2,l+3, whose reflection is its negative. Outer-only M3 delta in the zero core is 66,8^(g−2),00. Inner local defect is its complement within plateau8, removing exactly the reflected beta/antisym contribution of one corresponding pulse. Thus exact n4 pure coefficient4466D.

At n4, quotient axis m+1. Let T(p,q)=x^(p+1)U_(q-p+1)+x^(p+2)U_(q-p−1), sum of nested pal intervals [p+1,q+1], [p+2,q]. Combined M4=n4−198[T(i,j)−T(k,l)] same-next and M4=z4+2046D. Inner event relative outer-only n4 plateau1 normalizes to 54,0^(h−2),660; relative outer-only M4 plateau6 it becomes 02,0^(h−2),646. The extra digit-change profile is −10 at k, −7 at k+1, −5 on [k+2,l], −7 at l+1,+1 at l+2; numeric change 2T(k,l). Hence extra E−R change x^(l+2)+x^(l+3)−x^k−x^(k+1). Extra beta − at k,k+1 and + at l+2,l+3 reflect exactly to its negative. In M4, outer local 64,6^(g−2),02 is complemented by inner local 02,0^(h−2),64 within plateau6. The inner digit and beta differences against outer-only are exact negatives of the corresponding outer zero-core pulse. Consequently n5 pure coefficient48026D.

## Simultaneous support shifts

Outer original correction p(i,j)=99[x^i+4x^(i+1)−x^(i+2)+5x^(j+1)+x^(j+2)] is the two reflected bit swaps proved in previous note. It gives N″ outer support growth.

For inner complementary layer apply the NEGATIVE same correction p(k,l). M4 local inner digits 02 0^(h−2) 646 (k..l+2), beta0 on [k,l−1]. Subtracting correction in quotient normalizes to 97 0^(h−2) 694: at k −1 borrows, k+1 becomes7, k+2 absorbs borrow; l+1 −5 borrows,l+2 absorbs. Actual digit changes +9 at k,+5 at k+1,+5 at l+1,−2 at l+2. At axis m+1 this gives delta E−R=11K−11x^(l+2). Beta gains k,k+1, loses l+2,l+3; their reflection about m+2 is negative of that delta. Thus N″dual=M4+p(i,j)−p(k,l) actual same-next n5, width m+4, source safe:
  N″dual=z4−7887I+16896J+7887K−16896L.
All four support labels can be shifted by +1 simultaneously to reframe main terms with bounded residuals (−7,+6,+7,−6) at old support labels; i+j and k+l become m+1, the actual quotient axis. Pairwise gaps unchanged. This is exact local translation, not a repeated global map.

The output n5/11 is literal palindrome P=P0+4366D, P0=z5/11 pal with centered zero stock. Each isolated (J−I) pulse times4366 has mirrored halves 4365/5634 and same axis as P0 (4366−1 is 9-complement anti-pal). Inner subtraction creates genuine centered hole while preserving outer markers; 10P has same next n5. This fixed marker does NOT match the alternate 68/40 centered-hole target in another family.

## Scope
Simultaneous retained layer movement spends no additional stock per layer; actual new layer birth and whole-core cap renewal remain unresolved. Matched beta pairs cannot be changed by same-next alone, since equal full quotient outputs force Delta B* antisymmetric. The separate old core's zero stock shrinks from m−2u+1 at z3,z4 to m−2u at z5,z6. Therefore no all-time recurrence claimed.

Checker: 2,366 guarded quadruples, 23,660 safe true-width vertices, all formulas/common futures and literal Pal1 alias pass.
