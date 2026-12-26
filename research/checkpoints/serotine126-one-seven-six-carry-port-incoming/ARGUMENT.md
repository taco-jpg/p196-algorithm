# SAME one-seven-six carry-port incoming profile

## Result and scope

The source proves one necessary incoming statement for the supplied canonical row of orbit196 at positive time. The caller retains width at least seven, prefix [1,7,6], current low cuts [0,0,0,0], and current reflected cuts [0,0,0,1]. The result derives width at least eight and returns the SAME canonical predecessor at time k-1, with width L at least seven, L+1=W, an admissible folded row, growth carry one, and the full nextColumns join.

The returned prefix is [10,6+9b,9c], with low cuts [0,1,b,c] and reflected cuts [1,b,c,h]. All three bits are bounded by one; c≤b and c≤h are retained. The (b,c) possibilities (0,0), (1,0), and (1,1) are all preserved. In particular, the third-column value nine and its carry wrap are not discarded.

This is a necessary actual-history statement. It does not assert occurrence, generic prefix impossibility, a first-palindrome result, or elimination of the remaining bit arms. The current source is native pending.

## Existing APIs and exact reuse

The accepted Global inequalities permit the pair (7,6). The accepted OuterOne numeric-realization interface also supplies permitted generic tails for other seeds. Neither public interface yields the incoming canonical witness and exact cuts required here, so a blanket exclusion would be unsupported.

Eight private declarations are copied literally from authenticated accepted source text: three OuterOne declarations and five structural declarations from NineFourteenTenTwo. Their complete bodies, source pins, and saved original acceptance/custody text ties are in REUSE_AND_DEPENDENCY_BINDINGS.json. This packet claims no new credit for them. The new module imports Foundation only.

## Incoming equations

The literal accepted nongrowing outer-one obstruction excludes a nongrowing predecessor. The growing head equation then forces predecessor coefficient ten and low carry one.

Let b, c, and h denote the actual reflected predecessor cuts at L-1, L-2, and L-3. The second emission and backward quotient force coefficient 6+9b; the literal accepted low-carry helper gives low2=b. The third emission and backward quotient force coefficient 9c, low3=c, c≤b, and c≤h. The two new scalar lemmas split only their binary proof parameters inside Lean and construct the third lemma's conjunction before simplifying its hypotheses. No accepted scalar predicate or new finite census was executed in this packet.

## Why the supplied carry port forces width at least eight

If the current width were seven, the SAME growing predecessor would have width six. Its reflection equates coefficients two and three, both 9c. Its reflected cut at depth three and low cut at index three are literally the same carry, so h=c.

The exact growing emission at current column three is twice (9c+c) mod 10, zero for either bit c. The full SAME-row column join gives current coefficient q3=0. The supplied current low3=0 forces current carry4=0. The supplied reflected depth-three cut is also carry4 at width seven and equals one. This contradiction derives W≥8 and then L≥7.

Both supplied current cuts are used explicitly. This proof does not give that width bound for an arbitrary row having only prefix [1,7,6].

## Preserved compatibility finding

The first paired source fc996a597a38cd9ed86437ab579e9944c2ad4bdf used a by_contra tactic in the width argument. R134 identified a Foundation-only compatibility concern. Current pair 459faa47062958bdecb4e0a981b0a9ba2c7cd331 replaces that one line with the explicit core Decidable.byContradiction application followed by intro hnot. The complete source delta is +32 bytes; the full public proposition, audit, and every other proof byte are unchanged.

SOURCE_COMPATIBILITY_DELTA.json preserves the whole before/after source and exact forward/inverse replacement. This was a static source finding, not an observed native failure or mathematical correction. The original candidate remains in ancestry.

## Verification status

Both paired source/audit versions have complete exact Git readbacks. The final author checker executes 103 static, API, literal-reuse, saved-acceptance identity, and compatibility-delta checks with zero failures. Earlier 74- and 94-check results are retained as history and are not added to the final count. The literal audit applies the sole endpoint with all eleven arguments and prints its axioms by complete qualified name.

These checks are not Lean compilation, kernel acceptance, or independent source approval. No native run, original endpoint, binary read, production intake, accepted proof replay, or ref mutation occurred. The current source/audit remains fixed for genuine review and future native verification.
