# Forced F/G period-eight exterior and periodic-stock transfer

This family preserves eight original bodies from the frozen d044830bb7f2f13ccb4d6e7464d893defe43b9ec to c5618937904040b9c93fa60519789bd2e1f90ee3 interval. Its [original paper](reports/forced-eight-clock-exterior--b60baa84c1ae.md) studies an eventual strict F/G exterior and exact periodic-stock interface classes. The conditional paper argument and the original recorded computations do not supply an indefinitely alternating finite seed or an accepted all-time construction.

Original author/committer headers, exact path versions and source identities are in [PROVENANCE.json](../../../../docs/audit/subject-preservation/original-d044-c561/periodic-exteriors-and-inverse-renewal/PROVENANCE.json). [REFERENCES.json](../../../../docs/audit/subject-preservation/original-d044-c561/periodic-exteriors-and-inverse-renewal/REFERENCES.json) records the complete selected lexical references, generated filenames, dependency edges and command scopes. The [authoritative open-problems record](../../../../docs/OPEN_PROBLEMS.md) remains the maintained backlog.

## What the original evidence establishes and leaves open

The paper reports a finite three-pair overapproximation whose recurrent part is a directed four-cycle, corresponding to an eight-clock physical period. Its safety statement assumes eventual strict F/G behavior. A construction must still supply a real exterior, actual carries and a compatible physical center; the conditional safety argument does not supply those witnesses.

The original transfer search uses T = 4p and exact oriented cyclic stock returns. Its reported results are:

| Spatial period p | Clocks | Tile orbits | Traces | Targets | Head nodes | Edges | Original outcome |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 8 | 5 | 260 | 260 | 244769 | 263568 | EXHAUSTED |
| 3 | 12 | 77 | 4172 | 4304 | 577 | 576 | EXHAUSTED |
| 4 | 16 | 19 | 65554 | 65596 | 2000053 | 2000052 | CAP_UNRESOLVED |

The p=4 search stopped at its original cap after 1,461,112 processed nodes. Sixteen clocks remains unresolved. The p=2 and p=3 outcomes concern the stated exact class, with arbitrary stationary head width in that finite interface graph; they do not exclude moving heads, longer time multiples, other calendars or general Lychrel candidates. The [original execution report](verification-records/original-executed-report--e8db1382e2e0.log) also records 20,000 integer/carry/center checks and the Lean/Lake command-not-found results. These are historical statements, not fresh execution or kernel evidence.

## Preserve the original program dependency chain

| Preserved source | Original role and dependency |
| --- | --- |
| [periodic-stock-targets--0d2023b4a9e6.py](reproduction/periodic-stock-targets--0d2023b4a9e6.py) | Reads generated bulk2/3/4.json and writes target2/3/4.txt plus JSON companions. |
| [arbitrary-width-head-transfer--454e200c08c0.cpp](reproduction/arbitrary-width-head-transfer--454e200c08c0.cpp) | GNU C++17 interface traversal; reads target{p}.txt and receives p and cap. |
| [original-snapshot-reproduce--53b11c46c436.sh](reproduction/original-snapshot-reproduce--53b11c46c436.sh) | Original shell pipeline; keeps p=2,3,4 and the original 2,000,000 node cap. |
| [lifted-prefix-core--7e2630a6e956.py](reproduction/lifted-prefix-core--7e2630a6e956.py) | Provides step and core to verify.py; its separate lifted-prefix main is not invoked by importing it. |
| [physical-prefix-and-cycle-check--cf59f6f9d673.py](reproduction/physical-prefix-and-cycle-check--cf59f6f9d673.py) | Imports step and core from the original module name lift, then runs the recorded finite checks. |
| [cyclic-stock-returns--e6077a22936a.py](reproduction/cyclic-stock-returns--e6077a22936a.py) | Generates bulk1.json through bulk4.json from the literal cyclic-stock source. |

These preserved filenames are reading locations. Running the hashed shell file directly in this directory would not restore the original sibling names or the Python import. Use the existing [detached original-snapshot convention](../../../../docs/reproduction/ARCHIVED_RESEARCH.md) instead. The following command creates one isolated worktree at exact commit `cfcc9d6f5699d2f6048c38fc3b0b7a741d0345e4`, verifies all eight original file bytes, and invokes the unchanged original shell entry point there. It needs that commit already present in the clone; it does not fetch a moving branch or alter the current checkout.

```sh
(
  set -eu
  p196_renewal_repo="$(git rev-parse --show-toplevel)"
  p196_renewal_work="$(mktemp -d)"
  git -C "$p196_renewal_repo" cat-file -e "cfcc9d6f5699d2f6048c38fc3b0b7a741d0345e4^{commit}"
  git -C "$p196_renewal_repo" worktree add --detach "$p196_renewal_work/source" "cfcc9d6f5699d2f6048c38fc3b0b7a741d0345e4"
  test "$(git -C "$p196_renewal_work/source" rev-parse HEAD)" = "cfcc9d6f5699d2f6048c38fc3b0b7a741d0345e4"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/alltargets.py")" = "0d2023b4a9e606a269dcfb001e18cb12743002ab"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/search.cpp")" = "454e200c08c03d5fcb1a5ff20fa4b79509454932"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/reproduce.sh")" = "53b11c46c436d04a230e887095ca44cde725ffb7"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/lift.py")" = "7e2630a6e956fb629f85327d17c74e3495a6ce0c"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/README.md")" = "b60baa84c1ae878962a4679bb288808544c2a06f"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/verify.py")" = "cf59f6f9d67319f61846c0daafdf021ec7225d58"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/bulk.py")" = "e6077a22936a984a938ec1bf93226d0b91546c57"
  test "$(git -C "$p196_renewal_work/source" hash-object -- "research/checkpoints/fg-forced-period-eight-20270101/executed.log")" = "e8db1382e2e00674a6479b607d66771ae7b0158c"
  cd "$p196_renewal_work/source/research/checkpoints/fg-forced-period-eight-20270101"
  sh reproduce.sh
)
```

Generated bulk and target files and the C++ binary stay inside that scratch worktree. The literal shell orders verify, bulk generation, target generation, compilation and the three bounded searches. Python standard-library and GNU C++17 requirements are recorded; the current environment and outputs remain unverified. No command above has been run for this placement.

The paper first entered the original interval at edge 435, while these programs were deposited at edges 439 through 444 and the log at edge 445. The chosen complete snapshot is edge 445; no claim is made that every companion existed at the paper's first introduction.

## Related scopes and exact references

The [inverse-split and growth-alias guide](../../periodic-stock/free-calendar/inverse-split-renewal/README.md) concerns mixed temporal renewal and a different, heuristic search scope. Neither package closes the other's missing construction.

The moving-center-safety package is separately preserved in the original [frozen endpoint directory](https://github.com/taco-jpg/p196-algorithm/tree/c5618937904040b9c93fa60519789bd2e1f90ee3/research/checkpoints/moving-center-safety-20270101). Its three exact typed contents remain pending current subject placement; this guide does not invent a current filename. The terminal-scalar-front reference remains bound to its exact [original commit](https://github.com/taco-jpg/p196-algorithm/commit/2988f90fd609a1841e5451016ae96a8bb506e15d), with its native commit provider retained in the reference record.

The remaining construction obligation is an actual indefinitely alternating finite seed with consistent exterior and true-center closure, or another justified all-time mechanism. The original cap-limited case is not converted into an exclusion. All six program sources remain UNRUN here, and no active Lean or registry file is changed.
