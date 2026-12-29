# P196: first-hit depth — exact padding obstruction and a conditional pump criterion

**Status (2026-12-29):** No unconditional family of positive original decimal folded words with finite first-palindrome times tending to infinity is established here. No implication for the 196 orbit, a nonregular basin, or `no_finite_dfa_196`.

## Definitions

For positive decimal integer n, let R(n)=n+rev10(n), with ordinary canonical decimal reversal (leading zeroes in the reversed numeral discarded). Define tau(n)=min {t>=1 : R^t(n) is a palindrome}, if such t exists, and infinity otherwise. A folded word is the list of sums of mirrored digit pairs from exterior inward, terminated by E (even width) or C(v) (odd width, center digit v). It determines the first R image and all later images.

## A uniform all-exponent zero-gap obstruction

For any m>=2 let n_m=10^m+9, decimal expansion 1 followed by m-1 zeroes and a 9. Its first folded outer coefficient is 10; all other mirrored coefficients are zero. The precise folded encoding is `[10, 0^(h-1), E]` when L=m+1=2h, and `[10, 0^(h-1), C(0)]` when L=2h+1.

The decimal reversal is rev10(n_m)=9*10^m+1, so
R(n_m)=10^(m+1)+10,
rev10(R(n_m))=10^m+1,
R^2(n_m)=11*10^m+11.
The second iterate has digits 11, then m-2 zeros, then 11, hence is a palindrome. The first iterate has last digit zero and leading digit one, hence is not a palindrome. Therefore tau(n_m)=2 for every m>=2, despite arbitrary central zero padding.

For 1<=c<=8 and m>=2, R(10^m+c)=(c+1)*(10^m+1), a palindrome (two equal nonzero endpoint digits and zeros inside), giving tau=1.

This rules out the *naive assertion* that inserting more zero columns necessarily increases the first-hit time. It does not rule out delayed collisions in other repeating folded cores.

## Fixed-horizon unary pumping criterion (conditional on the cited fixed-D regularity provider)

Let W_m=u v^m z be a legal folded-word family for each m>=m0, with u,v,z fixed and with one terminal symbol in z. For each fixed D, suppose the exact original-palindrome predicate at each time 1,...,D is recognized by a finite automaton on the folded input (as in the #790 fixed-D provider). Then the set
S_D={m>=m0 : some t in [1,D] has a palindrome at R^t(W_m)}
is ultimately periodic.

Proof: the finite union of the D regular hit languages is regular. For its DFA, let p be the state after u, let T be the transition induced by v, and let A be the accepting state set pulled back through z. Membership is T^m(p) in A. The orbit of p under a function on finitely many states has a finite preperiod and period; membership is therefore ultimately periodic. The same applies to exact first-hit time t by intersecting the time-t hit language with the complements of all earlier hit languages.

**Sufficient construction criterion:** if every W_m has some finite palindrome hit, while for every fixed D there exists M_D with all m>=M_D outside S_D, then tau(W_m)->infinity. This is conditional and makes no actual-occurrence assertion.

The converse also holds for finite-hit families: divergence of tau exactly means each fixed finite horizon is eventually hit-free. Ultimately periodicity alone does **not** imply eventual emptiness; it permits persistent residue classes with early hits. Thus fixed-D regularity by itself cannot construct the desired family.

## Scope and next proof obligation

An actual unbounded-first-hit theorem requires BOTH a parametric lower bound ruling out every earlier hit and a parametric upper bound exhibiting an eventual genuine palindrome; a pattern-loss clock or an unchecked eventual hit is insufficient. The separate W20 exterior-loss delay clock is not a first-palindrome upper bound.

No Lean kernel replay or all-exponent positive first-hit construction is claimed for this research note.
