# Exact length-filter continuation from saved depth eight

Preparation status: SOURCE ONLY. No new layer has run. RegularLengthFilter is
a complete Lean draft pending the parent-owned gate. Numerical automata remain
computational evidence; generic semantic theorems do not certify their tables.

## Exact inputs

A:3388-state saved depth8 DFA. Original recovered artifact17759222579,
run51565186120, source36bcd884f72d41d8ed77c7cafd13412628ae5d50.
Original outer ZIP SHA256:
3715fdd71d430b8ffae812fe856f7c1e8b5fe47490574675203cb9333c5e09c8.
Canonical DFA SHA256:
35f5df67e95587648ab7d13d0a17b6d834b4ba841892a36f10f7ac8bf4a2b164.

B:3212-state saved depth8 quotient-recovery DFA in B_regular_preimages.zip,
Git blob684c9dd82f1cc5d6f0ec27b04fd85919ee87b039, SHA256:
a7cd856b7edcdf1734afd747ae34726b76ce068059db34d7c76e141b92b44380.
Selected gzip SHA256:
72f3672401800ab0b8496cfa2492a06e8318459a8985ddeb4b3d51ea7b2f31b9.
Exact status SHA256:
d8fd468e214389a83660484ca4ee6eb7926c8f045f64f5d8774c0787af8d2727.

Unchanged transformer SHA256:
6a20229dbedc7f8d6977ada66a712dc1cea9fa68356e0e3445a4cb28df3f2986.
Exact NFA quotient helper SHA256:
4b046f678ea6f8ae334c6762db763a9233ca87232e1138ee56a3aa2ee3cd4e12.
No seed constructor, recovery script or inverse layer through depth8 runs.

## Filter identity

Let Pre(L)={s | exists p in L, SevenColumn.LongCompatible p s}.
Existing LongCompatible.length_eq states source.length=target.length, giving

    Pre({p in L | n <= p.length}) =
    {s in Pre(L) | n <= s.length}.

RegularLengthFilter.iterated_preimage_iff proves this after any natural number
of prefix inverses. Thus filtering the saved depth8 language is exact.

The A target length is m+5; B has length m+4. Parent-owned actual-source
coverage supplies m>=4 for the remaining cases, giving minimum lengths9/8.
The generic filter theorem does not prove that coverage or short-crossing
hypothesis.

The product state is (target_state,remaining), initially(initial,n). Each
letter follows the old DFA and replaces remaining by max(remaining-1,0).
Final means remaining=0 and the target is final. accepts_iff proves this
language; preAccept_iff joins the existing exact inverse contract.

## Bounds and recovery

Each family independently retains20000 NFA states,200000 labelled NFA edges,
4096 deterministic states,30 seconds per filter/layer and120 seconds total
computation including filtering. Hard limits are one CPU,4GiB address space
and120 CPU seconds. Families run sequentially. Artifact download/packaging
perform no inverse computation. The filter product also obeys4096 states.

Only new layers9..14 are eligible. On a subset-cap failure, one exact strong
bisimulation quotient of the same complete saved NFA may be used. Original
partial subsets are retained; the repair uses the same clocks/caps and never
recomputes an inverse product. A nonreducing quotient stops as UNKNOWN.

All products, trims, subsets, minimizations, quotient checks, canonical DFAs
and partial cursors receive gzip/SHA256 receipts. STATUS writes are atomic.
The final archive includes original A bytes, selected inputs, all outputs
and exact executed sources. The full B archive remains pinned in the repository.

## Scope

Generic Lean: RegularInverse, RegularQuotient, RegularLengthFilter.
Numerical tables are not Lean-certified. Finite checks cover archived input
hashes, every counter-product transition and quotient final/transition
identity. Relations have no transitions for labels outside0..18.

Possible outcomes are computed emptiness, exact computed canonical-language
repetition, bounded nonempty layers, or UNKNOWN with a preserved resource
cursor. None establishes ordinary ancestry, resolves short crossings, or
proves/disproves P196.

## Portable commands

    python prepare_length_filtered.py --out length_filtered_run/inputs
    python continue_length_filtered.py --family A --inputs length_filtered_run/inputs --out length_filtered_run/A
    python continue_length_filtered.py --family B --inputs length_filtered_run/inputs --out length_filtered_run/B
    python seal_length_filtered.py --directory length_filtered_run --out length_filtered_results.zip

Preparation accepts --a-artifact for already downloaded original bytes.
Otherwise actions:read retrieves the fixed artifact and validates its digest.
Root owns publication and dispatch; source preparation performs neither.
