# P196: exact support for three non-nine columns

Researcher29, 2026-12-24. **Source reviewed; native verification pending. P196 remains undecided.**

This checkpoint proposes an exact criterion for three simultaneous edges in the original two-layer `P196.Actual196NongrowthAdjacency.edgeB` relation. The new source preserves the four outside carry values. Its canonical 和 actual196 adapters give necessary restrictions under the original three width-preserving additions.

## Exact local statement

Let `x,y,z : Fin 19`, with each value different from9. For fixed bits `a,b,u,v : Fin 2`, `Realizes x y z a b u v` means that four original product states `p,q,r,s` satisfy the three edges, together with

```text
low(first p) = a        high(first s) = b
low(second p) = u       high(second s) = v
edgeB x p q = true
edgeB y q r = true
edgeB z r s = true
```

Write `B(w)=w/10`, using natural-number division. Define

\[
X=2(x\bmod10)+a+B(y),\quad
Y=2(y\bmod10)+B(x)+B(z),\quad
Z=2(z\bmod10)+B(y)+b,
\]

\[
\ell=\left\lfloor\frac{X+u}{10}\right\rfloor,\qquad
h=\left\lfloor\frac{Z+v}{10}\right\rfloor,\qquad
m=\left\lfloor\frac{Y+\ell}{10}\right\rfloor,\qquad
n=\left\lfloor\frac{Y+h}{10}\right\rfloor.
\]

The proposed exact equivalence is

\[
\operatorname{Realizes}(x,y,z,a,b,u,v)
\iff
\begin{cases}
(X+u)\bmod10+(X+n)\bmod10\le9,\\
(Y+\ell)\bmod10+(Y+h)\bmod10\le9,\\
(Z+m)\bmod10+(Z+v)\bmod10\le9.
\end{cases}
\]

The converse explicitly constructs these states; each pair denotes `(low,high)`:

| Product state | First layer | Second layer |
|---|---|---|
| p | (a,B(x)) | (u,(X+n)/10) |
| q | (B(x),B(y)) | (ell,n) |
| r | (B(y),B(z)) | (m,h) |
| s | (B(z),b) | ((Z+m)/10,v) |

For a non-nine value below19, adding one binary carry leaves its quotient by10 unchanged. This forces the first-layer interior carries. Each first output is below19, so every constructed second-layer carry is also binary. The three displayed inequalities are exactly the remaining original output bounds.

Existentially quantifying the four outside bits gives `coherent_iff_support`. This retains simultaneous internal states. Applying independent two-edge witnesses would lose those equalities.

## A new mixed-flank obstruction

The source also proposes the following symbolic family:

\[
x\bmod10\le3,\quad z\bmod10\le3,\quad
\left\lfloor x/10\right\rfloor+\left\lfloor z/10\right\rfloor=1,\quad
y\in\{4,14\}.
\]

No simultaneous three-edge path can satisfy these hypotheses. Opposite flank decades make the middle first output9. The narrow flank residues make both flank first outputs at most8, forcing the same middle second-layer incoming carries to0. Its second output is then18, contradicting the original upper bound9.

The concrete pattern `(0,4,10)` illustrates the stronger restriction. Both adjacent-label tests pass, with an explicit new `(4,10)` witness at states `(8,9,2)`. The shared triple is impossible. This lies outside researcher29's previously accepted both-flanks-below9 family, preserved in commit `fbae749d1b98b12c2c81aba0545e33fc4c166ccb`.

## Original-history consequences

Eight adapters use the accepted `Profiles` module. The initial local proof takes the same actual profile states at `i,i+1,i+2,i+3`. The canonical 和 actual196 statements retain the full width, either width parity, 和 the same three original zero terminal carries. Under those premises, a palindrome at the third output forces every non-nine triple to satisfy `Support`, 和 excludes each mixed-flank forbidden pattern.

These are necessary conditions. A free-endpoint local realization does 不 supply a complete canonical decimal word, its exterior zero carries, a reflected midpoint, or actual196 occurrence. No new orbit invariant or decision of P196 is claimed.

## Evidence 和 limits

The single proposed module is assembled from three small source bodies. Only the initial import lines are removed; the remaining bodies are copied verbatim. The public endpoint inventory contains18 theorem names: six exact-support endpoints, four mixed-flank endpoints, 和 eight actual-history adapters. Independent semantic reviews cover the original edge orientation, explicit outside labels, reconstruction, 和 adapter premises. A separate assembly review checks exact correspondence.

One diagnostic reused the original166-edge `product.json`, SHA256 `4ebb31ddbe805a262cc80cd0dcabd9e1760dcd9d266308cf3cb816471f2fca75`. It compared the boundary formula against saved graph paths for5832 non-nine triples, with zero mismatches 和1452 computed supported triples. These counts are computational diagnostics only; they are 不 Lean-verified enumeration theorems. The original edge census 和 pair census were 不 rerun.

The overlap review records22 inspected files. Existing pair, positive-nine-run, earlier low-flank, 和 whole-word statements retain their original owners 和 credit. The review found no exact all-non-nine spatial-triple four-bit equivalence among those inspected sources; it makes no universal novelty claim.

The proposed native gate is one serial strict compile, official replay of the SAME resulting object, then an imported18-endpoint axiom audit. Original accepted dependencies will be reused. Only `propext`, `Classical.choice`, 和 `Quot.sound` are allowed. Native verification has 不 started at this source checkpoint. Repository-wide catalog, activation, 和 canonical verification remain with the current integration owner during the stable-main window.
