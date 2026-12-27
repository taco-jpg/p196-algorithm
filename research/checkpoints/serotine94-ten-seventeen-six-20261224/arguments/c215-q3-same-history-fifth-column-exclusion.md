# Same-history exclusion of the middle-three branch

Status: complete Lean source and full23 audit supplied; native compilation/replay/audit pending. This argument is conditional on the original same-history hypotheses. It does not assert an actual orbit occurrence or resolve P196.

Keep the complete fifth-refinement parent on the identical words c,b,a,u,v,w,q,r and widths. Assume q(3)=3 only inside the contradiction proof. The parent gives u(4)=9 or10, u.low4=0, u.high4=1, v(3)=18, v.low4=1, v.high3=1, w.low4=w.high4=q.high4=1. It gives u→v nongrowing, v→w growing, and w→q nongrowing. Every fourth-index fit follows from retained width statements.

Write H for each word's fifth reflected carry; all such H are bits by admissibility. The exact u→v equation is
v(4)+10(floor(u(4)/10)+1)=2u(4)+H.
Its high law is1=floor((u(4)+H)/10).
For u(4)=9, H=1 and v(4)=9. For u(4)=10, v(4)=H≤1.

For v→w, put X=v(4), K=v.high5, and H=v.high4=floor((X+K)/10). The growing equation, using v(3)=18 and v.low4=v.high3=1, is
w(4)+10(floor((X+1)/10)+1)=X+19+H.
If X=9, w(4)=8+H≤9. If X≤1, H=0 and w(4)=X+9≤10. Hence w(4)≤10.

For w→q, put X=w(4), H=w.high5. The retained high law1=floor((X+H)/10) forces X≥9. Thus X is9 or10 and w.low5=floor((X+1)/10)=1. The nongrowing equation is
q(4)+20=2X+1+H,
so q(4)≤2.

The same q.high4=1 and q.high5≤1 give1=floor((q(4)+q.high5)/10), forcing q(4)≥9, a contradiction. The endpoint returns the entire fifth parent conjoined with q(3)≠3, under exactly the original23 explicit arguments.

Three private Lean arithmetic lemmas isolate the small quotient calculations. The published finite scalar checks corroborate those lemmas only; they are not kernel evidence. Exact full-source context selects the independently reviewed head5 proof decomposition781322 in place of the failed acc284 body, with all public declarations unchanged and all other39 parent records literal. The existing extended911fb dependency still lacks native acceptance.
