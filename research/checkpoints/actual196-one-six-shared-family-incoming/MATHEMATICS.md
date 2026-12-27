# Shared actual H family and guarded full-history composition

Status: SOURCE_ONLY_UNCOMPILED. Author source checks54/0 are not Lean elaboration. P196 remains UNDECIDED.

## Exact new conditional predecessor

For h<=1, Canonical (orbit 196 k) d W, W>=5, and exterior [1,6,10+h,14+h], the new endpoint selects the SAME predecessor e at k-1, width W-1. It is growing. There are binary a,b,c,t with b<=c and t<=c, and

* exterior [10,5+9*a,5+h+9*b,9+9*c];
* low carry array [0,1,a,b,c];
* high carry array [1,a,b,c,t].

The full result includes Canonical orbit membership, admissibility, nextWidth=W, every nextColumns equality for i<W, and strict clock decrease. It does not assert that any selected target occurs.

Head1 rules out nongrowth using the existing PrefixObstruction API. The growing head equation yields source10 and low carry1=1. Three explicit scalar lemmas, each proved by omega in the Lean draft, give the remaining columns. Writing reverse carries a,b,c,t, the equations are:
6=(x+1)%10+(10+a)%10 with a=(x+b)/10;
10+h=(x+a)%10+(5+9*a+b)%10 with b=(x+c)/10;
14+h=(x+b)%10+(5+h+9*b+c)%10 with c=(x+t)/10.
With the digit-column bound18 and binary carries these imply x=5+9*a, x=5+h+9*b, and x=9+9*c together with b<=c,t<=c. The lower carry equations are then recovered directly.

The new h0 algebraic records have ten forms. Root's existing ten h1 records are copied from the immutable4b323 LOCAL_EVIDENCE.json, without another h1 census. The author checker validates the retained local equations and the new h0 scalar obligations. Neither data set supplies full-word feasibility or actual occurrence; the Lean draft derives its conclusion from canonical actual predecessors.

## Complete guarded compositions

The second endpoint consumes Root's complete three-step bridge0390, whose independent source/API review is sealed4330ac97 (91/0, native pending). It retains all original p/q/r at k-1,k-2,k-3, all widths, maps and carry arrays, then applies the generic h=1 result to the SAME r. Its new growing row is at k-4,width W-1. One exact +942-byte conclusion insertion extends the entire original2279-byte type to3221 bytes.

The third endpoint consumes the entire h0-parent type13202 from69db3921/final5d756655. It makes only two reversible conclusion insertions:

| Existing guard | Retained H row | New growing row |
| --- | --- | --- |
| v0 and u0=1 | [1,6,11,15] at k-10,width W-3 | [10,5+9*uZ,6+9*bZ,9+9*cZ] at k-11,width W-4 |
| v1 nongrowing and bE=0 | [1,6,10,14] at k-10,width L-1, with L=W-2 | [10,5+9*uH,5+9*bH,9+9*cH] at k-11,width L-2=W-4 |

In the first guard the SAME e0 at k-7 is passed to the new full Root consumer, retaining the intervening [5,6,8,4] and [2,13,3,12] rows. In the second, the existing full h0 bridge supplies the SAME gF/hF at k-9/k-10, and the generic h=0 theorem is applied directly to that hF. No independent projected row is substituted.

The generic family parameter h is separate from the older full-parent carry parameter also spelled h. The full composition passes literal1 in the v0 guard and literal0 in the v1 guard. All new carry binders use distinct Z/H suffixes. The previous outer t and the older growing-arm inner t remain unchanged.

The full B type grows13202→17633 by +3453 and +978 bytes. Exact inverse frames recover the whole original type. The original growing-v1 alternative and all other old clauses remain literal. The full proof returns the original outer p/q/r payload verbatim.

## Verification boundary and missing closure

The three exported types are1143/3221/17633 bytes, with11/9/9 explicit callers. The complete imported audit contains three fully expanded examples. Nine private utilities are literal donor reuse; their pending native status is preserved. Root's21 author checks and91 genuine checks, and the h0 parent's37 author checks, are attributed separately from this packet's54 checks.

No strict Lean compiler, native replay, original endpoint, archive, workflow or ref action is performed. Full compilation and independent review of this new source remain pending. This result identifies a shared guarded predecessor family; it does not establish a full guard cover or a return to an earlier complete B obstruction. The other v0 guard is owned by Root/native117_retry, and the remaining selected/growing v1 guards remain explicit in the full parent. A uniform clock induction still needs valid actual transitions closing every surviving guard.
