# Saved-walk FwdW3 membership diagnostic

Status: fixed computational readback; accompanying Lean lookup checks pending
the parent-owned gate. No closure or filtered inverse search was regenerated.

All759 supplied row occurrences, comprising272 distinct three-column prefixes,
have successful lookups in the existing4194-key Agent124.FwdW3.fset. There is
no missing row or first failing edge in any width4 entry/cycle or width5
entry/cycle. The9 walk row counts are64,64,34,14,122,122,145,145,49.

Lean: lean/P196/Direct196Overflow/SavedWalkForwardFilter.lean,
blob895135f638a1b383b62fd34880661ce3b4ac517f. Namespace:
Direct196Overflow.SavedWalkForwardFilter. Four endpoints:
four_entries_allowed, four_cycle_allowed, five_entries_allowed,
five_cycle_allowed. They evaluate the canonical lookupC on wordCode(w.take3)
using the exact SharedFourCycle and SharedFiveCycle words.

Script check_saved_walk_fwdw3.py:
6dc42d89da8e9f3a4632347eb434903918028d0e.
Full diagnostic saved_walk_fwdw3_membership.json.gz:
bc91bbc551ab0eaf535a146387c913d46996022a.
Gzip SHA256:
fe641c02777a125242655eeb5a9cf395fd3d607777ee705f2c7da2c275914b2a.
Uncompressed SHA256:
037bad2c57aa8998e2cb94e4e737971ebcb6314d944cceb1a0cfd9501375aafd.

Exact reused source blobs under lean/P196/Agent124ForwardInvariant:

- A124W3Data000.lean e67df34f67fd8800f7549e0733b242be34324fb2
- A124W3Data001.lean e8fc3151f65252daa0b29411f66444c55aeef128
- A124W3Tree.lean 46db660016cf59b08212b170d08a1fcf6f1dd273
- A124W3Final.lean 1a0a060799de7456027e361da08047cc64fc0e4a
- Agent124Forward.lean 81b4aa1677282a13aea40acec8a3209b0664ba31

The source files were independently matched to the accepted direct-gate
inventory. The script parses the exact CodeTree, includes all15 internal keys,
validates4194 unique ordered keys, and reproduces lookupC's comparisons.
Rank0 is a successful lookup. wordCode folds from1 by19*code+digit;
it is distinct from the little-endian packed-walk encoding.
The Lean checks do not trust the parser or saved lookup results.

The established FwdW3.closed/init and Forward.invariant constrain the actual196
projection from time100. For entry rowj from an actual target at timeT, this
guard applies only when T-j>=100. For a cycle row, also subtract the entry
length and preceding cycle traversals. The diagnostic records every index,
full word, three-prefix, code, and lookup rank; there is no earlier-time claim.

This exact ancestor-by-ancestor guard removes none of these supplied
method-obstruction witnesses. It does not make the witnesses actual orbits
or say anything about all possible filtered inverse components.
Existing width3 forward_optimal/no_rank_on_fset and Sprint.Agent02.rank_long
remain reused prior art; no generic rank theorem is re-proved here.

Reproduce from a canonical checkout:

```sh
python research/checkpoints/direct196-overflow-e764/check_saved_walk_fwdw3.py --four-witness research/checkpoints/direct196-overflow-e764/shared_four_cycle_witness.json --five-witness research/checkpoints/direct196-overflow-e764/shared_five_cycle_witness.json
```

The canonical source directory defaults to lean/P196/Agent124ForwardInvariant.
An archived exact directory may be passed with --fset-source-dir; witness inputs
may be plain JSON or gzip. No filtered re-search was launched.
