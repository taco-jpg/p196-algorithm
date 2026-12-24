# Independent N228ClosingPair1816 hosted gate

Prepared only; no native Lean or checker process ran during preparation.
This gate is independent of the nine new forward modules. It does not claim
to decide P196 or validate the canonical whole repository.

The frozen scope contains ten inverse modules, 44 public theorem endpoints,
and 22 explicitly inventoried private theorem helpers. The source freezes are
the initial inverse manifest `7e8644e0…` and continuation manifest `f83bfac5…`.
Only their ten `.lean.txt` files are admitted. Later drafts, including TailCarry,
are excluded. Private declarations retain their original visibility and names.

Three missing old dependencies are reconstructed from byte-identical accepted
sources: `P196.N228ClosingPrefix.Core`, `P196.N228ClosingPair1814.Scalar`, and
`P196.N228ClosingPair1814.Core`. Their original strict compile/replay receipts
and source/object bindings are preserved in `provenance`. They receive zero new
theorem credit. Historical object equality is recorded; every actual produced
object must pass fresh official replay and imported public endpoint audit.

The original 74 accepted source/object pairs are reused from
`../hosted/accepted_dependencies.tar.gz`, Git blob
`d1a35d3dbfa8edf26865ee2a202110e5959f7546`. No additional copy or upload of that
10.7 MB archive is required. All accepted pairs are hardlinked into the same
real `lean/P196` root as the targets. The only other `LEAN_PATH` root is the
pinned official core library. No mathematical dependency in the 74-pair bundle
is rebuilt or replayed.

Each of the thirteen target modules is compiled strictly, replayed by the
official pinned checker using the actual same object, and imported into a
separate audit file that prints axioms for every public theorem. Official
full-module replay checks private proofs too; public endpoint axiom audits
include transitive dependencies through their private helpers. The source
policy rejects custom axioms, sorry/admit, native_decide, and the configured
environment/kernel bypass constructs. Public and private declarations are
separately inventoried, with no omitted declaration syntax accepted.

Each subprocess stage is serial, limited to one CPU, 8 GiB aggregate memory,
no swap, and 1,200 seconds. Actual command arrays, exit statuses, timestamps,
logs, object/source/tool hashes and cgroup counters are preserved. The first
failure stops the sequence, and the workflow always uploads available partial
evidence. The original official Lean 4.19.0 archive and official checker commit
are pinned exactly as in the reviewed forward controller.

The workflow file is installed as
`.github/workflows/serotine61-head1816-inverse.yml`. It uses the existing
temporary research branch, a different path filter, a different concurrency
group and different artifact paths. Publishing only this package and its
inverse inputs does not match the forward workflow's path filters.

The local input staging root is recorded in `source_intake_manifest.json`.
Its `inverse/**` files are published under
`research/checkpoints/serotine61-head1816-20261224/inverse`. The package belongs
under the sibling `hosted-inverse` directory. The manifest binds all source
bytes; the eventual execution receipt records the actual publishing commit.
Future retries must use actual passed stage/object receipts rather than
rebuilding any already accepted target. This initial independent gate has no
previous execution of its ten new inverse modules.
