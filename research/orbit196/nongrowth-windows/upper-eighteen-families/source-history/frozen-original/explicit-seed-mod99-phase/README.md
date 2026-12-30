# Explicit decimal U18 seeds: exact all-time modulo99 alignment

Status: **Lean verified**, with unchanged-object official kernel replay and complete five-endpoint imported type/axiom audit. This does not resolve decimal P196.

## The precise result

Let seed(n) be the positive decimal integer written as1499, followed by n+7 copies of8, followed by n+7 copies of7, followed by5300. The source uses least-significant-first decimal digits and proves canonical width22+2n.

For every natural r,
    seed(2*r) %99 = (55+66*r) %99
                 = orbit196(38+8*r) %99.
For every natural r and t,
    orbit(seed(2*r),t) %99 = orbit196(38+8*r+t) %99.

The five public declarations are canonical_seed, seed_positive, seed_mod99, seed_phase_matches196 and all_orbit_phases_match196 in namespace P196.Direct196Nongrowth.U18Explicit599.

## Proof content

For the even subfamily, group least-significant-first digits in adjacent pairs. Their weighted contributions are0,53, r+3 copies of77,87,r+3 copies of88,99,14. Since100 is1 modulo99, their sum748+165*r gives residue55+66*r. The actual196 row at age38+8*r has residue(1+3*r) modulo9 and is divisible by11 by the existing uniform six-step theorem. These two facts determine its residue modulo99. Ordinary reverse-and-add doubles modulo9 and preserves divisibility by11, giving the all-time alignment.

The accepted Foundation is reused as its original exact object. No accepted provider compile or replay occurs in this packet.

## Verification

Final source SHA256 f5917e073680238d011f02f8b700b3557fa6c7d5b127a9fdce477a3e03bf4303.
Final object SHA256853d44f33727aa06d9839625ae95edb7688c7e48a04d3ace449a2671ef3df58e.

Actual terminal stages06/07/08 all exit0:
- compile32.337649573s;
- unchanged-object default official replay5.566186677s;
- separately imported complete audit1.896430724s.

The first three endpoints depend only on propext and Quot.sound. The last two additionally use Classical.choice through accepted Foundation theorems. No sorry, admit, custom axiom or native_decide is accepted.

Independent mathematics/scope review f939f4a2 binds the earlier proof draft. The final bounded source supplement4e8e04a8 verifies that all five public statements, all three seed definitions and private pairTotal are unchanged; it does not rerun accepted proof stages.

## Actual failures retained

phase01 timed out after210.020375721s with no emitted object. phase02 was an unsuccessful diagnostic revision: its IO markers had type/doc-comment errors, two arithmetic proof searches exceeded their heartbeat budgets, and modular simplification exposed genuine proof-script errors. phase03 preserved concrete branch and rewrite-order errors, a counting-lemma timeout and a simplifier recursion failure. phase04 retained the final branch simplification and counting proof failure. phase05 had only two redundant tactics after solved goals. Their exact sources, complete logs and actual terminal records remain here.

The successful repair proves the counting recurrence by its explicit disjoint intervals and uses controlled modular congruence lemmas. No public statement was weakened.

## Relationship to the accepted folded family

Commit83253aed separately verifies the arbitrary-width folded family F_n=([1,4,12,14]++15^(n+7),none), with eight real ancestors to U_n and first palindrome at15. The explicit-seed-to-folded-family join is still uncompiled. Thirty-six original objects in that separate37-provider closure remain unlocated by the documented bounded custody reads; Foundation is recoverable. Do not upgrade that pending join or claim that this packet establishes an explicit first palindrome.

This residue theorem does not identify either numeric orbit with the other, imply actual196 membership of a control family, or prove/disprove P196. It supplies an exact arithmetic condition that any proposed exclusion of this particular control family must respect.

## Recovery

Restore Foundation source Git8a865176625283648a8a20dd2411ed77670eb0a2 and original object Git63f80c5d3211e3835241337b7622593246519fb3 via the public Git API JSON/base64 endpoint; verify the pinned identities in RESULT.json. The original source/object bodies are not duplicated here. Lean4.19.0 compiler and official lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f are pinned in that result. Archived .lean.in files are complete source bodies, excluded from the main build.
