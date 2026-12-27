# ThreeSixFourteen: narrow carry-index repair

## F01 — Exact revision

The complete 8,804-byte source is the measured failed 8,767-byte source plus exactly one 37-byte line: simp only [Nat.reduceAdd] at hquot. Removing the unique line restores every original byte. No declaration, import, hypothesis or public proof was edited.

## F02 — Carry-index normalization

At high_transition p L 1, the reflected quotient contains carry p (L-(1+1)). Nat.reduceAdd computes the closed numeral addition to 2, exposing exactly the carry p (L-2) occurrence already bounded by hc. The tactic acts only at hquot and does not replace any arbitrary carry value.

## F03 — Measured failure

The saved line155:6 diagnostic presents b := carry p (L-2) bounded by one and c := carry p (L-(1+1)) with possible range 8..17. This supports the missing-normalization diagnosis. Static checking is not compilation evidence; the repaired source remains uncompiled in this review.

## F04 — Other subtraction occurrence

The diagnostic also retains p (1-1) in an auxiliary atom. The unchanged hsecondn proof already uses Nat.reduceSub to produce the normalized second-emission equality, and hthirdn does so at the next column. No claim is made that every unused context expression has been normalized.

## F05 — Both growing cases

Let b=carry p(L-1), c=carry p(L-2), x=p1. Both carries are bits, x<=18, b=(x+c)/10, and 6=(x+1)%10+(12+b)%10. If b=0, x+c<10 and the remainder equation force x=3. If b=1, 10<=x+c<20 and the remainder equation force x=12. The unchanged assertion x=3+9*b retains both cases. This is symbolic source assessment, not scalar enumeration or proof execution.

## F06 — Growing contradiction

With the correlated second-cell result, the delayed residue (3+9*b+c)%10 is at most four. The other residue is less than ten, so their sum cannot equal fourteen. The hdelay, hrem, hthirdn and final contradiction bytes are unchanged.

## F07 — Complete public API

The sole endpoint retains all nine explicit callers k,W,d,hk,hcanon,hW,h0,h1,h2, its 204-byte raw type and 198-byte trimmed type. The standalone example matches the entire raw type and applies the endpoint directly in that order. Its namespace opens and strict options are present and unchanged.

## F08 — Same actual history

The unchanged public proof excludes W=4 by reflection, chooses one canonical predecessor at k-1 with L>=4 and uses its full column join in all three emissions. The nongrowing mode still applies accepted Global to that same row. No caller, earlier clock or width boundary is dropped.

## F09 — Inherited genuine review

All thirteen declaration headers and twelve other entire declarations match the prior source. Incoming's complete original source/API review is authenticated against the former source/audit and reused only for literally unchanged portions. Its 216 source and 36 contract checks are historical, not current checks or evidence overriding the measured compile failure.

## F10 — Saved native partition

The saved original result has400 transcript checks and zero parser failures: ThirteenSevenZero and SixThirteenNine passed their six combined stages; ThreeSixFourteen failed first compilation with a rejected sorryAx diagnostic; thirteen later modules were unattempted. None of these results accepts the repaired module.

## F11 — Actual publication and custody

Source and unchanged audit are bound to actual73924, whose sole parent is the failed head. The exact delta is twenty checkpoint additions plus workflow removal. Saved terminal/parser latches are closed once, and all three artifact payloads remain unread. This reviewer reads only saved text and metadata.

## F12 — Independent roles and limits

R134 authored the original source, Incoming performed its original genuine review, and Root authored this normalization repair. R126 independently checks the current delta, full API and saved evidence; historical native-control authorship is disclosed. No Lean parsing, compilation, accepted proof replay, scalar census, original acquisition, binary read or ref mutation occurs.
