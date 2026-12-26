# Incoming obstruction for folded prefix [11,14,0]

Status: SOURCE_ONLY / NATIVE_PENDING. Source pair5eddea3eafe16d159e8235a7e28c8757a9dc6ffb. Original196 remains UNDECIDED.

## Exact generic obstruction

An admissible predecessor p of width L>=3 cannot emit first three folded columns[11,14,0]. If its output grows, the outer equation is q0+10*carry(p,1)=p0+1, and the low carry is exactly floor(p0/10). Consequently q0=(p0 mod10)+1<=10, contradicting11. This quotient identity is explicitly present in the Lean proof; bounded abstract GrowingHead data alone would not suffice.

For a nongrowing output, the first exact cell with outer11 forces predecessor coefficient5, lower carry1=0 and reflected carry1=1. The next cell with output14 forces predecessor coefficient17, lower carry2=1 and reflected carry2=0. A third cell with these boundary carries cannot output0. Its equations would be 10a=2x+1+b, a=floor((x+1)/10), and0=floor((x+b)/10), with bounded x,a,b. If x<=8, a=0 makes the right side positive; if x=9 then b=0,a=1 yields10=19. The three new scalar implications are proved by omega in the source.

## Actual196 corollary

The actual endpoint retains k>0, canonicality of the supplied original196 row, W>=4, and its three exact coefficients. At W=4, reflection would identify14 and0, so W>=5 follows internally. The credited actual-predecessor adapter yields the SAME actual canonical predecessor at k-1, width at least4, and all next-column joins. Applying the generic obstruction to those exact joins gives False. There is no constructed foreign predecessor, assumed orbit entry, or additional width premise.

## Growing-family bit selector

The third full endpoint applies this actual obstruction to a canonical row [11,5+9z,v+9h]. Only z<=1 is needed; v,h remain unrestricted natural numbers. If z>v+h, nonnegativity forces z=1,v=h=0 and produces the forbidden prefix. Thus z<=v+h.

In TwoFourSeven's existing proposed growing cover, h<=v+z is already retained. Together these implications give z=h when v=0; the bad z=1,v=h=0 arm is removed. The actual-row time and width hypotheses must still be supplied when composing the two results. TwoFourSeven itself was unattempted in original51954599905, whose first FourEleven compile failed; neither source is promoted to native acceptance here.

## Exact reuse and evidence

NgCell, ng_cell, same_canonical_columns, and actual_predecessor are literal credited utilities from accepted3990. They are not new mathematical credit. The only import is the accepted Foundation module. Full3 source/audit types retain all7/9/13 callers. The audit directly applies the complete statements and prints axioms.

The new scalar-only diagnostic was executed once:228 assignments,2 satisfying antecedents,0 failures. It is not a Lean acceptance. The39-check author source review, exact inputs, reproduction entry, and both source readbacks are included. Independent R134 review is in progress; all three endpoints still require native compile, same-object replay, and imported type/axiom verification. No native error has yet been observed for this new module because it has not been attempted.
