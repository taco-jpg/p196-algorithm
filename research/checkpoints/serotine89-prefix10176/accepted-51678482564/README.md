# Accepted fourth-column correlations and first ancestor cases

Original decimal196 remains UNRESOLVED. These are necessary correlations on the same physical history; they do not establish that the original196 orbit reaches or avoids a complete finite case.

Producing source: `6c8806568da1a5ccd47e4f3f9e254bdfab9dbc73`.
Actual run: `51678482564`; job: `159747842035`; artifact: `17805512113`.

## Accepted endpoints

`P196.Prefix10176.FourthChain7114.physical_fourth_chain_correlations` and `canonical_orbit_fourth_chain_correlations` preserve C→D→E→F→Q, widths W,W,W,W+1,W+1, W≥4, clock0010 and prefixes31016,7114,1439,5813,10176. Q's fourth coefficient belonging to {8,9,17,18} remains an explicit premise, supplied separately by the forward-product lane. The canonical endpoint preserves five consecutive rows of the original specified orbit.

The actual inward carry `carry C (W-4)` is1. The possible correlated fourth coefficients are:

| C3 | D3 | E3 | F3 | Q3 | D inward carry | E inward carry | F inward carry |
|---:|---:|---:|---:|---:|---:|---:|---:|
|16|14|9|9|9|0|1|0|
|17|16|13|3|8|0|binary|1|
|17|16|14|4|9|1|binary|0|
|18|18|18|8|17|1|binary|0|
|18|18|18|8|18|1|binary|1|

The last two rows form one disjunct in the theorem. D/E inward cuts are W-4; F's cut is W-3 because its width grew. The complete conclusion also retains the original low carries and higher reflected cuts. No cut is an independent freely selected bit.

`P196.Prefix10176.GrowingPredecessorFourth.physical_growth_fourth_cases` binds an actual growing B1279→C31016 edge, width L→L+1, L≥4, C3≥16. It proves C3=B3+9, B3∈{7,8,9}, the required high cuts, and the B3=9 inward-cut constraint. `physical_nongrowth_growth_fourth_cases` adds the same actual nongrowing A639→B edge and proves four (A3,B3,C3,Ainlet) tuples: (13,7,16,1),(14,8,17,0),(9,9,18,1),(14,9,18,1). The other earlier head branches are not silently excluded; their source-only RemainingPredecessorFourth continuation is saved separately.

## Actual validation

Both modules passed strict Lean4.19.0 compilation, official lean4checker replay of the same object, and imported audits spelling out all four complete theorem types. The original four accepted project imports and all48 selected receipt members were consumed without any old proof compile or replay.

| Module | Compile seconds | Replay seconds | Audit seconds | Object bytes | Object SHA256 |
|---|---:|---:|---:|---:|---|
|FourthChain7114|21.913583|7.832284|0.664023|1921912|22cf7a24187100786e5b7341170f34df24c01e087f8c462c81db055760b70b9e|
|GrowingPredecessorFourth|3.272251|2.117325|0.464482|820824|d87c3d1732ac68060dc0a7a61506a965da4d7429575f4fbcde04a8644840bc9d|

Every stage exited0. All endpoints use only standard Lean axioms: propext/Quot.sound, with Classical.choice additionally present in the two-ancestor Growing endpoint. No sorryAx or custom axiom occurs. Objects are TARGET_ONLY accepted; no Lake key or trace was invented.

All35 new original artifact members are retained byte-for-byte in proof-evidence.zip (958891B, SHA2564f2f33377d7db1d0be1f1352b7dd097a40edb877200ba990841cc229d1d9f2c9). The complete original99-member ZIP is12034358B, SHA256e818fb7ecb37d747194dee14a19e950e24b9fb445982d47ba8d8c5eda52aed1e. Its full inventory records the64 omitted unchanged packet/dependency copies, already preserved by the producing candidate and original immutable dependency archives. Raw six-stage streams/receipts, complete source/audits, original runtime/preflight/collection, and the original job log are included.

The earlier d711 run51677562790 remains a failed strict compilation, preserved under fourth-chain-attempt01. Its two unused private binder names were repaired in one line; no public theorem, audit, linter setting, resource limit, or controller requirement changed. The completed workflow is removed after this acceptance. The next finite gate may reuse the accepted Growing object, never rerun it.
