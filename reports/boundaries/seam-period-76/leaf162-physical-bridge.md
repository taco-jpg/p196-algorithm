# N76: the physical Leaf162 obstruction

Label: LEAN-VERIFIED.

## Exact statement

Let `Q : Nat → List Nat` be the seam sequence in the existing
`N76AssemblyMod11.edge` construction. Assume `(Q t).length = 18` for
`t < 76`, and that each original `mwedgeOK 10 (edge Q t)` is accepted
for `t < 76`. The new necessary restriction is

```text
Q27[17] = 5  →  Q30[16] ≤ 8 ∨ Q30[17] ≤ 8.
```

Indices are zero-based. These are raw pair coefficients in 0..18 before
decimal normalization. The root heads, bands, displacement, trims and centre
fragments are exactly the existing `N76AssemblyMod11.Data` definitions.

The main endpoint is `N76PhysicalBridge.physical_suffix_restriction`.
The certificate interface, `physical_leaf162_seam_excluded`, states that
`Q27[17]=5` together with actual phase30 high carries1 at junction cuts19
and 20 implies `False`. A separately proved equivalence identifies these
two carry choices with `Q30[16]≥9 ∧ Q30[17]≥9`.

This is a local restriction on accepted members of one fixed construction.
The branch choices remain essential. Existence of an accepted N76 assembly,
exclusion of its other branches, a decimal Lychrel witness, and the behavior
of196 remain unresolved by this package.

## The correspondence gap closed

The existing public `N76Leaf162Checked` theorem assumes79 finite-domain
hypotheses,38 projected interval-row hypotheses and three branch values for
an arbitrary integer valuation. This package derives those domains and rows
from accepted edges using actual normalization carries. No independent
model-row or narrowed-domain hypothesis remains in the final endpoint.

The existing Leaf162 certificate is imported from
`P196.Boundaries.Seam76.Leaf162Checked.Split.Split162`. Its original module identity
`P196.N76Leaf162Checked.Split.Split162` was published at
`dbd43b96fafdd16937d973c3d5f2e7f496a43373`. Its proof bodies are reused.

## Proof components

1. Prefix and reversed-suffix normalization define the actual carries.
   Ordinary division with remainder proves their local recurrences and
   digit intervals.
2. The proof reads the raw list equality from `mwedgeOK_sound`.
   Both growth0 and growth1 are handled, with the actual reflected index.
3. Extending the source to `J ++ V` covers the boundary where the next
   junction enters the first inner block. Carry idempotence proves
   agreement with the original junction cuts.
4. The finite source cone derives109 original equations/interval rows,
   using transitions starting at phases 20 through 34. The 178-ID union
   maps every required historical variable to an actual coefficient or
   carry. A historical column label `c` means junction index `c−22`;
   it is not a fixed canonical decimal digit position of the full integer.
5. Original rows and broad bounds imply the16 saved narrowed domains,
   auxiliary domain575 and 26 fixed carries. The31 affine projected-row
   implications and seven direct interval rows supply the complete
   38-row interface. The final application supplies every domain and row.
6. Phase 30: junction length 21 and inward high inlet 1. Two consecutive
   carry recurrences give the coefficient-only suffix interpretation.

The proof uses raw list identities throughout. Solver verdicts and saved
propagation results are absent from its premises.

## Provenance and independent review

The original model SHA256 is
`ff1c08f1f6ee6d1d571bd7b21ff60ac7ecb58ef40d752768483ff07aa501b4b3`;
the names-map SHA256 is
`073c2dd74aa1ae20c05af471a34c2d3f24c83bbfa4c1a02f9963e06a3d692228`.
Independent comparison checked the 109 source-row statements coefficient
by coefficient against the original model. Separate reviews checked the
narrowed-domain implications, projected rows, fixed carries, complete ID
map, actual boundary normalization, final premise discharge and suffix
equivalence. The public Lean sources contain the data needed by the proof;
the private historical files serve as provenance evidence.

One preliminary source-row compilation failed while creating a thread.
Asynchronous elaboration was disabled for the subsequent successful
invocation under the same one-core,8GiB,1200-second limits. Failed
invocations remain recorded privately and are not counted as passes.

## Scope of the historical short cone

The recovered short-cone theorem consumes44 leaf restrictions plus19
binary pivot bounds and derives34 additional restrictions. The44 leaves
are premises in a proof dependency graph. They do not constitute an
exhaustive partition excluding every N76 valuation. The current result
connects the specified Leaf162 branch to actual accepted edges.

## Verification

The publication includes 21 Lean modules and 13 registered endpoints.
The unmodified official repository command

```sh
python3 tools/verify.py --changed 405c4e6d3eca580f235841d3b1e8235ac95c09c3
```

passed the repository rules check, compilation of the21 public modules,
independent official `lean4checker` replay of those21 modules, and the13
registered endpoint axiom audits. Their axiom dependencies are contained in
`{propext, Classical.choice, Quot.sound}`. The final gate took1291.738 seconds;
peak child RSS was5543132 KiB. Every process retained one CPU, an8 GiB
address-space cap, and a1200-second CPU limit; each checker invocation also
had a1200-second wall limit. The entire multi-module gate has no such
1200-second total wall limit.

An earlier gate invocation lost owner-session access during a tool
interruption before any verdict. Its incomplete log is preserved privately.
The successful attempt reused Lake's existing build cache and rechecked every
selected public module; it did not repeat a research query.

The reviewed public relocation changes import paths only. Mathematical
statements, proof bodies and namespaces match the privately compiled sources.
Frozen source hashes matched at the beginning and end of the successful gate.
Independent semantic review covered the full physical correspondence and
coefficient conclusion. The two intervening upstream packages,
`V3FiniteReturnBridge` and `V3JunctionTail`, add disjoint files and change no
source or import of this result.
