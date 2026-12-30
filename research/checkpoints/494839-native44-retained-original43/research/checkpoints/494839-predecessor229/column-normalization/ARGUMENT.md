# Actual column normalization supplier

Source `ColumnNormalization` supplies one common interface for the incoming71→72→73 和 outgoing73→74→75→76 whole-row automata. It does not assert either language is empty or inhabited.

For a coefficient wordq, input carriesl,c, 和 columni, define L_i=exit(norm(take_i(q),l)) 和 H_i=exit(norm(reverse(drop_i(q)),c)). These are actual carries of the same word. For0<=i<length(q), with x_i=q[i], the four identities are

L_(i+1)=floor((x_i+L_i)/10),
H_i=floor((x_i+H_(i+1))/10),
u_i=(x_i+L_i) mod10,
v_i=(x_i+H_(i+1)) mod10.

Here u is the forward-normalized output 和 v is the reverse-normalized output returned to original coefficient order. The high carry uses suffix i+1 at the current digit; reversing this orientation would change the relation.

The forward identities follow by structural induction on q 和 i. The reverse identities reuse accepted `norm_append_eq` after `(x::q).reverse=q.reverse++[x]`. The private highWord_cons lemma identifies the whole reversed-normalized output, so the digit theorem does not assume an arbitrary carry trace. Accepted `norm_carry_le_one` proves all carry bounds from coefficient<=18 和 binary input. Both digit outputs are<10. Endpoints identify L0=l, Llen=exit(norm(q,l)), H0=exit(norm(reverse(q),c)), Hlen=c.

`edge_ports` unfolds only the existing actual `edgeB` predicate. It retains the same src/dst, source 和 destination lengths, all source coefficient bounds, all-column binary carries, actual left ports, 和 scalar right ports. It neither introduces inward carries nor uses a fixed width. The automaton consumers must separately retain actual temporal coefficient equations, crop alignment, final scalar emissions, 和 equal row73 words/lengths before any language intersection can imply a cap restriction.

The source imports accepted Tail97668d, whose source SHA256 agrees with the already authenticated foundation original. Tail imports Specde7351. Their accepted original objects are restore-only; no accepted proof or native source is replayed. All19 own declarations,10 complete public calls,3 whole sources, 和14 audit selectors are byte-bound in COMPLETE_API.json. Native invocation 和 independent peer are pending.
