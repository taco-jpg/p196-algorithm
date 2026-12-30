# Lean formalizations

[Project overview](../README.md) · [Topics](../results/README.md) · [All registered results](../docs/RESEARCH_INDEX.md) · [Drafts](../docs/DRAFT_INDEX.md)

**Does 196 ever reach a palindrome?** This question remains open.
Starting at time zero, reverse the decimal digits and add the result to the current number.
The [first three steps](P196/Foundations/LychrelDigitSums.lean#L227-L231) give `196 → 887 → 1675 → 7436`.

The [definitions](P196/Foundations/LychrelDigitSums.lean#L116-L138) distinguish two goals.
`Decimal196Conjecture` says every term starting from 196 avoids palindromes.
`DecimalLychrelExistence` asks for **some** starting number with that property.
[A proof for 196 would answer both](P196/Foundations/LychrelDigitSums.lean#L163-L165). A construction starting elsewhere still leaves 196 open.

| Follow a proof | What to look for |
| --- | --- |
| [The orbit of 196](#the-orbit-of-196) | Which time indices does the statement cover? |
| [A finite automaton for 196](#a-finite-automaton-for-196) | Which checks must pass, and why did a saved candidate fail? |
| [Constructing a decimal example](#constructing-a-decimal-example) | Where does the proof require a repeating boundary? |
| [A witness in base 20](#a-witness-in-base-20) | What does a completed construction look like? |
| [Checking the evidence](#checking-the-evidence) | How do I find the exact declaration and the run that checked it? |

## The orbit of 196

The [Orbit196Basics registry entry](registry.json#L10981-L11003) gives two theorems with different quantifiers.

- [`no_palindrome_through_100`](P196/Foundations/LychrelDigitSums.lean#L239-L248) checks 101 values, including 196 itself. The conclusion stops at `k ≤ 100`.
- [`digitSum_196_unbounded_after`](P196/Foundations/LychrelDigitSums.lean#L5271-L5275) says that for every bound and every starting time, some term at or after that time has a larger digit sum. This allows individual terms to be palindromes.

Try these imports in Lean 4.19.0 with the corresponding modules built. Read the type after each `#check`, especially the hypothesis of the last theorem.

```lean
import P196.Foundations.LychrelDigitSums
import P196.FoldedDFAMonitor.Actual196Certificate

#eval Lychrel196.step 196
#check Lychrel196.no_palindrome_through_100
#check DecimalUnboundedMass.digitSum_196_unbounded_after
#check Agent104.DFASafety.checkBooleanCertificate196_sound
```

## A finite automaton for 196

1. The [invariant principle](P196/Foundations/LychrelDigitSums.lean#L167-L176) explains the strategy. Include the seed, stay inside the accepted set after every step and exclude palindromes.
2. The [Boolean checker and soundness theorem](P196/FoldedDFAMonitor/Actual196Certificate.lean#L93-L110) require one-hot transitions, safety, successor closure and acceptance of the folded seed. The hypothesis `hcheck` is where a passing certificate is needed. See the [contract](registry.d/Actual196BooleanCertificate.json) and [verification report](../reports/research/Actual196BooleanCertificate/verification.json).
3. [Candidate 110](P196/FoldedDFAMonitor/NativeRefinements/Candidate110Closure.lean#L90-L107) accepts the seed. It also accepts a word whose successor it rejects, so closure fails.
4. [`passing_requires_46`](P196/FoldedDFAMonitor/FortySixStateLowerBound/All.lean#L41-L51) proves that a passing certificate needs **at least 46 states**. The [registry](registry.d/Actual196FortySixStateLowerBound.json), [run log](../research/checkpoints/folded-dfa-196-fusion/evidence/gate46.log) and [endpoint audit](../research/checkpoints/folded-dfa-196-fusion/evidence/check46.json) cover that bound. The [search report](../research/checkpoints/folded-dfa-196-fusion/sixth-state/README.md) separates the computational bound of 49 and a restriction on one transition table. Whether a certificate exists remains open.

## Constructing a decimal example

A **cap** specifies the boundary of a repeating digit pattern. To reuse a block of steps indefinitely, its final step must match the start of the next block.

- In the [W20 construction](../reports/boundaries/scalar-240/complete-raw-return-assembly.md), [`capsB`](P196/ScalarCapChecks240/Spec.lean#L81-L88) checks all 240 rows, including row 239 back to row 0. [`caps_lychrel_at_reserve`](P196/ScalarCapChecks240/AssemblySafety.lean#L62-L76) gives a positive decimal example for any reserve of at least one **if** those rows pass. Finding such rows remains open. [Contract](registry.d/W20Assembly.json) · [Verification](../reports/research/W20Assembly/verification-fresh-e5c5b8d.json)
- A different [684-row construction](../results/boundaries/periodic-caps/spatial-three-left-five-exclusion.md) has a proved obstruction. [`no_left_caps684_width5`](P196/PeriodicCapReturn/LeftFive.lean#L67-L75) excludes a width-five left root at each of three cuts of the specified pattern. Other widths remain outside that theorem. The [registry](registry.d/PeriodicLeftFiveExclusion.json) retains an early pending description. The [later run](../reports/research/PeriodicLeftFiveExclusion/verification.json) records the completed checks.

## A witness in base 20

Follow the [short result](../results/nondecimal/neutral-cycles/base-20-neutral-certificate.md) to the [construction and recovery history](../reports/nondecimal/neutral-cycles/base-20-neutral-certificate.md).
Here [`cert20_ok` through `exists_lychrel20`](P196/Base20NeutralBandCertificate/Certificate.lean#L60-L77) supply an explicit accepted cycle and a witness.
The [registered statement](registry.d/Agent116Base20Certificate.json) uses base 20 throughout. The decimal questions remain open.

## Checking the evidence

An **endpoint** is a Lean declaration named by a registry entry. From the repository root in a checkout with the [catalog](../docs/catalog/endpoints.csv), try

```sh
python3 tools/research_catalog.py --query Fusion196.FortySix.passing_requires_46 --limit 1
```

Open the listed registry fragment and follow its `endpoint_modules` map when present, or start with its `roots`. The module `P196.FoldedDFAMonitor.FortySixStateLowerBound.All` maps to [this file](P196/FoldedDFAMonitor/FortySixStateLowerBound/All.lean). Search for the declaration and read every hypothesis. In the run report, match the module digest in `source_modules_sha256` and the full name in `endpoint_audits`.

The [catalog totals](../docs/catalog/summary.json) describe the files in this checkout. The [verification record](../docs/VERIFICATION.md#current-active-verification) describes a specific research snapshot and its original runs. Check later additions against their own receipts. Use the [formalization backlog](../docs/FORMALIZATION_BACKLOG.md) for paper claims, [computation index](../docs/COMPUTATION_INDEX.md) for experiments and [migration guide](../docs/history/README.md#find-a-renamed-source) for old paths. A [checkpoint](../research/checkpoints/) can contain both verified results and unsuccessful attempts.

## Verify a change

This project uses [Lean 4.19.0](lean-toolchain) without Mathlib. Shared modules live in [Foundations](P196/Foundations/). Keep existing imports stable. New groups use one named fragment in [registry.d](registry.d/) alongside the [legacy registry](registry.json).

Run from the repository root in a complete checkout. Replace `origin/main` with the comparison commit if needed.

```sh
python3 tools/verify.py --changed origin/main
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
```

A changed-only run scans all active source rules and selects affected modules and projects for building, kernel replay and endpoint axiom checks. A documentation change can select zero endpoints. [Maintenance instructions](../docs/MAINTENANCE.md) cover the remaining publication checks.

- `python3 tools/verify.py` runs the full active gate. Add `--report-json /tmp/p196-verification.json` to record each phase.
- `python3 tools/verify.py --rules-only` checks source policy without compiling. `python3 tools/check_lean_evidence.py` compares input identities to saved evidence without running Lean.
- Historical releases and tags have a [separate archive audit and build guide](../docs/audit/ARCHIVED_LEAN.md).
