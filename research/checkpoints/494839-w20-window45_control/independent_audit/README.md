# Independent frozen-prefix impact audit

Status: PASS, computational application audit only. No Lean compilation or
kernel replay was run here. Canonical mathematical verification remains with
the parent-owned gate for `caps_phase45_triples`.

The audit parsed the exact21 tuples from the pinned `triples45` Lean source,
checked the serialized relation, then independently performed tuple filtering
on the same saved root/cursor inputs. It reused the unchanged original
physical propagator, as required. Every recorded round, removed value, final
domain mask, total count, 和 compact final-array hash matched.

Both frozen snapshots lose45 values across12 variables:36 coefficient values
和9 low-digit values. The first table pass removes15 values; the physical
closure removes30. The second table pass makes no change, 和 a final physical
closure check also makes no change. No empty domain, new singleton, or
elimination of either head branch occurs.

For each independent phase t in45,125,205, the exact repeated delta is:

| Variable | Before mask | After mask | Removed values |
|---|---:|---:|---|
| X[t][2] |131071|95965|1,5,8,11,15|
| X[t+1][2] |524287|324595|2,3,10,11,16,17|
| X[t+2][2] |24278|24262|4|
| U[t][2] |1023|733|1,5,8|

The frozen root value count is195666→195621. The frozen cursor value count
is185822→185777. The complete saved/restored cursor serialization remains
unchanged, including nodes103, failures71, frames19, next5. The cursor is
the original saved frame before its next alternative; no new decision was
made. The unrelated retired width11 checkpoint was not used as the cursor.

Original indices are preserved: X[t][j]=23*t+j. The applied necessary
theorem requires width at least4; the fixed producer input has width23.
The three phases are independent. No phase80 equality, column reversal,
row rotation, joint44 restriction, DFS, or broader search was introduced.

The original csp.js, row-support.js, 和 joined-frontier.json Git blob IDs
were checked directly against GitHub at frozen commit
`35434c6bac9717442ae5c30a4f0a1375dd28b376`. They match the local immutable
input copies. All32 tracked original files retain their exact byte hashes.
All writes made by this audit are confined to this audit directory.

Artifacts:

* `audit.cjs`: independent application audit source.
* `audit-receipt.json`: exact source pins, tuple table, per-snapshot results,
  source/input preservation checks, cursor status, 和 scope limitations.
* `remote-source-pins.json`: directly retrieved frozen GitHub source bindings.
* `root-recomputed-differences.json`: exact recomputed root deltas.
* `cursor-recomputed-differences.json`: exact recomputed cursor deltas.

This audit supplies no cap witness, no impossibility result, 和 no claim that
these restrictions have been installed in the current live producer.
