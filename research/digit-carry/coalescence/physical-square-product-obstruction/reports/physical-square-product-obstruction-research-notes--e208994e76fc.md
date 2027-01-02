# Physical-square product invariant obstructions

These are exact finite graph computations over the original ordinary folded carry transitions, positive head and real parity/center terminal, including the newborn ordinary cell at an odd growth. They concern a specific class of candidate invariants for actual decimal reverse/add, not a proof of Lychrel existence or its negation.

## Group-valued invariants

Associate a label (H_e) with each ordinary row transition, (V_s) with each simultaneous source/target physical cut, (A_g) with the head, and (Z) with the true terminal. Impose the local equations
[
H_e V_{s'}=V_s H_f,quad A_g V_{s_0}=A_{g'},quad Z_s=V_{s_m}H_{extra}Z_{s'},
]
where the (H_{extra}) factor is omitted unless the actual growth inserts the extra ordinary cell. They telescope to equality of the source and target complete row products. Impose identity on every positive palindrome row by auxiliary palindrome-prefix products; a row of even raw pair sums is realizable by a positive palindrome. A vertex gauge can normalize the head and a rooted forest in the physical row graph without changing the complete products.

The exact synchronized graph has 1,258 live cut states; the palindrome reader has 26. [group-collapse.js](group-collapse.js) constructs 28,011 distinct reduced relations involving 2,366 generators. Repeated cancellation, length-one identity substitution, and length-two signed generator identification suffice to eliminate every generator. There is no nontrivial group-valued invariant in this local square-factorization class whose palindrome products are identity. This does not exclude arbitrary group-valued invariants.

## Forward-only Boolean product support

For a true local square replace equality by just the sufficient forward implications:
- (H_e\land V_{s'}\Rightarrow V_s\land H_f).
- A true terminal label forces the corresponding terminal-cut label, extra edge when present, and true successor terminal label.
- (A_g\land V_{s_0}\Rightarrow A_{g'}).

Any complete accepted row then yields another accepted row, by processing clauses from its terminal to its head. Unlike a group action this is noninvertible and assumes no converse. [forward-boolean-collapse.js](forward-boolean-collapse.js) builds 57,745 clauses on 2,338 labels. Each of 251 live terminal choices forces all 2,336 non-head labels; adding either head forces all labels and admits a palindrome. Thus even this forward-only support architecture has no nonempty safe accepted language.

[parity-context-collapse.js](parity-context-collapse.js) conditions the labels on two exactly accumulated prefix flags: raw sum parity and parity of opposite-port nine cells. A vertical label retains both rows' flags; a growth extra updates the target flags. There are 10,036 reachable/coaccessible synchronized augmented states, 178 row states, 26 palindrome states, 14,350 labels, and 461,547 clauses. Each of the 968 distinct live terminal labels forces all 14,348 non-head labels. Either head then permits a palindrome. This is the fixed two-flag contextual architecture, not an exclusion of arbitrary finite-context or matrix invariants.

Run `node group-collapse.js`, `node forward-boolean-collapse.js`, and `node parity-context-collapse.js`. Exact source independently replayed by the root researcher. No width or time cutoff is used.
