# Frozen354 application of the complete prefix profile

Status: completed computational fixed-input control. The mathematical
profile endpoint is `W20ScalarT240.PrefixWindow45.caps_offset_profile`;
its parent-owned canonical gate remains authoritative. This control does
not formally verify the JavaScript serializer or physical propagator.

## Fixed scope

The source tables are parsed directly from unchanged PrefixWindow45.lean,
SHA256 `5684a5c76d087e05b0360558995ef7513fd30d336543d925d82843249084ab9c`.
No finite census is repeated or extended.

| Domain | Arity | Literal tuples |
|---|---:|---:|
|45|4|106|
|46|4|66|
|47|4|51|
|48|4|77|
|49|3|33|
|50|3|58|
|51|3|20|
|52|3|38|
|53|2|19|

Each table is independently instantiated at offsets0,80,160, giving27
constraints on the original first coefficients of rows45..53,125..133,
205..213. Original indexing X[t][j]=23*t+j is checked. No row equality,
phase80 trajectory assumption, reversal, or rotation is introduced.

The width23, period240 producer inputs are pinned to frozen commit
`35434c6bac9717442ae5c30a4f0a1375dd28b376`. Both runs begin with the original
saved root or deepest restored cursor baseline, before any earlier mod11,
joint44, or prefix-control cuts. The original16800 physical constraints
和 whole-strip propagator remain unchanged. Only cloned domain arrays are
filtered. No DFS or new branch decision is called.

## Measured result

Both snapshots reach a consistent fixed point with153 value removals across
48 variables:96 X values,33 U values,24 V values. Their complete changed-mask
lists are identical. No domain becomes empty, no new singleton appears,
和 neither exceptional head branch is eliminated.

Compared with the earlier21-triple fixed points, the complete profile adds
108 removals across42 variables:60 X values,24 U values,24 V values. This
is a comparison of entire domain arrays; the triple outputs are only read
after the new control has reached its own fixed point.

| Snapshot | Original values | Triple-only values | Full-profile values |
|---|---:|---:|---:|
|Frozen root|195666|195621|195513|
|Frozen cursor|185822|185777|185669|

The first profile pass removes93 X values. Original physical propagation
removes60 further values. The next profile pass removes zero values, so
the combined process is at a fixed point.

For each offset b in0,80,160, the exact coefficient changes relative to
the original baseline are:

| Variable | Before mask | After mask | Removed values |
|---|---:|---:|---|
|X[b+45][2]|131071|95965|1,5,8,11,15|
|X[b+46][2]|524287|58225|1,2,3,7,10,11,12,16,17,18|
|X[b+46][3]|524287|458623|7,16|
|X[b+47][2]|24278|23750|4,9|
|X[b+47][3]|524287|384887|3,7,13,17|
|X[b+48][3]|524287|278047|5,6,7,8,14,15,16,17|
|X[b+49][2]|65535|63487|11|

All U/V differences are retained in the exact delta files. Every final
snapshot still has240 scalar-tail units,120 odd pre-tail units, 和120
clock-one last-high-digit units.

## Preservation 和 artifacts

The saved cursor remains nodes103, failures71, frames19, next5. Its complete
saved/restored serialization is unchanged. Original input bytes, baseline
bytes, profile-source pins, 和 previous triple-control files are checked
unchanged after both runs. The unrelated retired width11 checkpoint is
not used as the cursor.

`control.js` is the executed source. `results/relations.json` preserves all
nine literal tables plus all27 actual row/variable bindings.
`results/receipt.json` records every source/input pin, runtime, statistics,
iteration summary, cursor-preservation check, 和 whole-array comparison.

For each root/cursor case, results preserve complete input/final domain
arrays, complete arrays after every table pass 和 physical closure, active
tuple supports, direct/induced deltas, total deltas, 和 additional deltas
relative to the earlier triple-only output. `MANIFEST.json` pins every
artifact except itself.

The measured removals are conditional on these exact frozen inputs. They
are not asserted as newly formalized universal per-variable exclusions.
No cap witness, impossibility verdict, current producer cut, or live cursor
advance is claimed.
