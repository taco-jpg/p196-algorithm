# Independent scalar review: actual phase11 suffix [Y,7,5,2,5]

## Result

The proposed fifth-cell alternatives follow from the same actual scan recurrences, provided the temporal zero-branch facts are supplied from the same history. The resulting necessary profile contains exactly twelve triples (Y,t,l):

| Actual inlet l | Necessary (Y,t) alternatives |
|---|---|
| 0 | (2,0), (2,1), (3,0), (3,1), (6,1), (7,0), (7,1), (8,0), (9,0) |
| 1 | (9,1), (10,0), (14,1) |

The same calculation gives new sixth-cell restrictions in the phase9 lower branches (y,c)=(6,0) 和 (1,1). It excludes proper subcases of each branch. It does **not** establish that either whole branch is impossible.

Four conditional arithmetic theorems are supplied in **SevenFifthScalarReview.lean**. The file imports only Lean core. It is **uncompiled**: source review establishes the mathematical implications, while elaboration, kernel checking 和 resource behavior remain pending. No physical adapter, source-freeze controls, native run, canonical input, or acceptance record is created.

## Exact source boundary

The reviewed source authorities are:

| Authority | Exact Git blob | SHA256 | Bytes |
|---|---|---|---:|
| Middle source packet | a4e556f5fb3350170451949d51883a795de67fb2 | 5e3c8d0aeb1490dcef2dbebe11cfba8eb34052780e86a5880f3dff2b1f7a7c38 | 15,115 |
| FiveHead02 | 90cfd2fa10752a2502042e96e16b1c4789581469 | c5f09b75c6c020febd9006887a681da638d6863d5d70cbd38dfb381f5842b26b | 60,006 |
| Lower03 | fe3f69488adf833d090dc194cd80c8821462140c | 284d465c745160678171eeb18f5ed4883708e1f61f5f6c53b7c70537cca467a7 | 30,625 |

The current source candidate is dc021f405d8dfe5b6022e8d09acce7e68a522e7f. Its existing Middle endpoint is not reproved or modified. The packet's new independent-peer field is still null in the retained packet; no later acceptance is inferred.

The prior FiveHead peer d47c078b 和 Lower02 peer 6f832a60 remain separate authorities. The present calculation concerns the new a=7 trace. Spatial owns the single shared physical-adapter successor, including exposure of that trace. The current public FiveHead02 trace exposes the earlier a=3 correlation; it must not be treated as already exporting the new a=7 facts.

## Same-row coordinate convention

Let w=(R 0).length, Q u=fullRow k R u, 和 J=4+w. The fourth-last origin is fixed at J:

\[
 A_{u,i}=\operatorname{cell}(Q_u,J+i),\quad
 L_{u,i}=\operatorname{lowAt}(Q_u,\operatorname{lowIn}_u,J+i),\quad
 H_{u,i}=\operatorname{highAt}(Q_u,\operatorname{highIn}_u,J+i).
\]

A physical application requires the SAME positive complete return
\[
 0<k,\qquad \operatorname{ReturningRightCaps}(304k,R).
\]
The fifth-cell conclusion requires w≥5. The phase9 sixth-cell consequences require w≥6. These margins put every used cell inside the cap. No natural-subtraction guard is discharged merely by analogy.

At phase11 the last five cells are [Y,7,5,2,5]. Define:

| Symbol | Actual coefficient/carry |
|---|---|
| Y,t | coefficient 和 entering forward carry at J−1 in row11 |
| l | L11,0, the forward carry entering the cell 7 |
| P,s | coefficient 和 entering forward carry at J−1 in row12 |
| B,b | A12,0 和 L12,0 |
| W,u | A13,0 和 L13,0 |
| rho | L13,1, the carry after W |
| V,v | A14,0 和 L14,0 |
| sigma | L14,1, the carry after V |
| Z,eta | A15,1 和 L15,1 |
| zeta | L15,2, the carry after Z |
| C | A15,2 |
| D,u16,gamma | A16,1, L16,1, L16,2 |
| r | A17,2 |

In particular, rho is **L13,1**, not L13,0. The temporal zero carry is **zeta=L15,2**. The symbol eta in this review is L15,1; no premise eta=0 is assumed.

All displayed carry bounds refer to these actual scans. The scalar source accepts the recurrence equations explicitly. Its bit bounds do not authorize replacing actual carries with independently chosen bits.

## Temporal restriction

The a=7 case belongs to the zero branch because the actual next carry is
\[
 L_{11,1}=\lfloor(7+l)/10\rfloor=0.
\]
The existing trace gives
\[
 B=14+l,\quad z=6+l,\quad
 x=12+2l+\rho,\quad C=4+2l+\rho.
\]
The old temporal fiber is retained as a premise:
\[
 C\in\{0,1,5,6\}.
\]
With l,rho∈{0,1}, it forces
\[
 \boxed{\rho+l=1,\qquad C=5+l.}
\]

The actual crop15/terminal16/18/20 chain also supplies
\[
 D=(C+\zeta)\bmod10+C\bmod10,\quad
 \gamma=\lfloor(D+u16)/10\rfloor,\quad
 r=(4+\gamma)\bmod10+D\bmod10,
\]
with r∈{0,2,5,7}. Since C=5+l 和 zeta,u16≤1,
\[
 D=10+2l+\zeta,\quad \gamma=1,\quad r=5+2l+\zeta.
\]
Hence
\[
 \boxed{\zeta=0.}
\]
This uses the actual temporal fiber. It is not an arbitrary zero-carry substitution.

## Fifth-cell recurrence through phases11–15

The actual reverse recurrence fixes the needed high carries:

| Phase | Exact high-carry consequences |
|---|---|
| 11 | H11,1=0; H11,0=(7+0)/10=0 |
| 12 | H12,1=1; H12,0=(14+l+1)/10=1 |
| 13 | H13,2=0; H13,1=(6+l+0)/10=0 |
| 14 | H14,2=1; H14,1=(13+l+1)/10=1 |

Therefore the SAME actual fifth-cell chain is
\[
\begin{aligned}
 l&=\lfloor(Y+t)/10\rfloor,\\
 P&=(Y+t)\bmod10+Y\bmod10,\\
 b&=\lfloor(P+s)/10\rfloor,\\
 W&=4+l+b+(P+1)\bmod10,\\
 \rho&=\lfloor(W+u)/10\rfloor,\\
 V&=(W+u)\bmod10+W\bmod10,\\
 \sigma&=\lfloor(V+v)/10\rfloor,\\
 Z&=3+l+\sigma+(V+1)\bmod10,\\
 \zeta&=\lfloor(Z+\eta)/10\rfloor.
\end{aligned}
\]
The simplification in the Z equation uses x=13+l after rho+l=1. No crop occurs on edges11–14. Crop15 is used only in the retained temporal supplier.

### Case l=1

Then rho=0, so W+u<10. The W equation gives W≥5. Consequently
\[
 V=2W+u,\quad 10\le V\le18,\quad \sigma=1.
\]
Since zeta=0, Z≤9. The Z equation now gives V≤13, hence W∈{5,6}. Combining W=5+b+(P+1) mod10 with b=floor((P+s)/10), P≤18 和 s≤1 yields
\[
 P\in\{0,9\}.
\]
The original Y/t equations then give exactly the three necessary pairs
\[
 (Y,t)\in\{(9,1),(10,0),(14,1)\}.
\]

### Case l=0

Then rho=1. The W equation 和 actual carry imply 9≤W≤14.

If W=9, the carry forces u=1 和 V=9. Otherwise W≥10 和
\[
 V+20=2W+u,\qquad V\le9.
\]
For V≤8, sigma=0 和 Z=4+V; zeta=0 then gives V≤5. Thus
\[
 V\le5\ \lor\ V=9,
\]
which yields
\[
 W\in\{9,10,11,12,14\}.
\]
Using the exact b/W equations gives
\[
 P\in\{4,5,6,7,13,14,15,16,18\}.
\]
Here Y+t<10, so P=2Y+t. This gives the nine l=0 pairs in the result table. In particular Y=6 forces t=1, while Y=8 or Y=9 forces t=0.

## Consequences for the remaining phase9 lower branches

Lower03 uses j6=2+w. Its exact scalar interface is
\[
\begin{aligned}
 c&=\lfloor(q+e)/10\rfloor,\\
 v&=(q+e)\bmod10+(q+y/10)\bmod10,\\
 p&=(y+c)\bmod10+y\bmod10,\\
 s&=\lfloor(v+f)/10\rfloor,\\
 Y&=(p+s)\bmod10+(v+(p+1)/10)\bmod10,\\
 l&=\lfloor(Y+t)/10\rfloor.
\end{aligned}
\]
The actual phase11 fourth-last value is
\[
 a=3+(y+c)/10+(p+s)/10+(p+1)\bmod10.
\]
For both branches below, a=7 和 the last three cells are [5,2,5]. Thus the new fifth-cell profile applies to the same history.

### Branch (y,c)=(6,0)

Here p=12, q+e<10, v=2q+e, 和
\[
 Y=2+s+(v+1)\bmod10.
\]
Combining this with the new necessary profile proves
\[
 \boxed{q\in\{0,1,2,3,4,6,7,8\}.}
\]
The supplied Lean theorem also retains:
\[
\begin{aligned}
q=0&\Rightarrow e=0,\\
q=1&\Rightarrow e=1,\ t=1,\ l=0,\\
q=4&\Rightarrow e=1,\ l=0,\\
q=8&\Rightarrow e=0,\ t=0,\ l=1.
\end{aligned}
\]
Hence the previously unclassified sixth-cell subcases q=5 和 q=9 contradict the same temporal/scalar premises.

### Branch (y,c)=(1,1)

Here p=3 和
\[
 Y=3+s+v\bmod10.
\]
The image must remain
\[
 v=(q+e)\bmod10+q\bmod10.
\]
In particular q=9,e=1 gives v=9. Replacing this with truncated natural subtraction 2q+e−20 would incorrectly erase that exceptional case.

The necessary conclusion is
\[
 \boxed{q\in\{10,11,12,13,16,17,18\},}
\]
with
\[
\begin{aligned}
q=10&\Rightarrow e=0,\ l=0,\\
q=11&\Rightarrow e=1,\ t=1,\ l=0,\\
q=18&\Rightarrow e=0,\ t=0,\ l=1.
\end{aligned}
\]
The subcases q=9,14,15 are therefore excluded, including the exceptional q=9 image.

## Precise remaining obligation

The result is a necessary profile, not a realization theorem. Nonempty alternative lists do not prove a physical return exists. Conversely, the present argument does not exclude either entire lower branch.

A whole-branch exclusion would need an additional SAME-history condition that rules out every surviving sixth-cell alternative. For example, a further actual left-column or temporal relation could constrain the still-retained prefix inlets. Their bit bounds alone must not be upgraded to freely selectable carries or to an implicit universal contradiction.

The current public FiveHead02 API does not yet expose the a=7 temporal correlation. Spatial's single successor must supply rho+l=1 和 zeta=0 from the original actual adapter before applying the new scalar lemmas. No duplicate physical adapter is authored here.

## Lean source 和 verification boundary

The four supplied statements are:

1. seven_temporal_constraints: derives rho+l=1, C=5+l 和 zeta=0 from the exact temporal equations 和 existing fibers.
2. fifth_seven_profile_of_recurrence: derives the twelve necessary triples from the actual fifth-cell equations.
3. lower_six_zero_restrictions: derives the new sixth-cell restrictions for (y,c)=(6,0).
4. lower_one_one_restrictions: derives the new sixth-cell restrictions for (y,c)=(1,1).

The proofs use explicit Nat bounds, quotient/remainder equations, small symbolic fibers 和 omega. No finite runtime census, compiler call, source replay, or original artifact acquisition occurred.

Core tactic availability was checked against the complete official Lean v4.19.0 import chain:

- https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Lean.lean
- https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Lean/Elab.lean
- https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Lean/Elab/Tactic.lean

The last body imports both RCases 和 Omega. Their presence resolves the source import question; it does not replace actual elaboration or kernel checking. The full core reference bodies 和 exact hashes accompany the packet.

The original project sources, current three/ten preparation cohort, accepted records 和 all original-acquisition guards remain untouched.
