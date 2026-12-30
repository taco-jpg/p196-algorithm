# General terminal-third exclusions for supplied actual196 rows

## Statement

`actual196_terminal100_nine_third_exclusions` has twelve explicit inputs: T,W,Z,g,d; T >= 3; canonical supplied G at time T-3 and D at time T; growth from G; the exact universal canonical nongrowth clause strictly after T-3 through T; G's second paired coefficient equal to 9; and D's third paired coefficient at most 9.

The theorem derives W >= 3, Z=W+1, the complete active-column map from the third actual iterate of G to supplied D, and the four exclusions G2 not equal to 3,8,12,17. There is no source-outer or terminal-outer hypothesis, no assumed width lower bound, and no supplied map premise.

## Same-row transport

The accepted literal196 width theorem supplies a canonical row at T-3 with lower bound (T-3)+11 <= 4*A. Canonical uniqueness identifies its width A with supplied W, giving W >= 3.

The accepted universal later-nongrowth transport supplies the zero carries of the actual first and second successors of the same G. Together with G's growth carry, these fix all three successor widths to W+1.

The accepted Foundation representation theorem gives a canonical representation of the third column iterate. The time identity (T-3)+3=T uses the explicit T >= 3 premise. Canonical uniqueness with supplied D gives Z=W+1 and the complete active map. Because W >= 3, index2 lies in that active range, so supplied D2<=9 transfers to the physical third successor.

The proof then applies the unchanged nine-input physical theorem `physical_terminal100_nine_third_exclusions`. The wrapper never invokes the older terminal head supplier and does not infer the required map from an outer-head premise.

## Verification and limits

Compilation, official replay of the exact resulting object, and a separate imported audit of the entire twelve-input contract all passed. The transitive axioms are only propext, Classical.choice, and Quot.sound. All six accepted provider source/object pairs were reused unchanged, with no provider compile or replay.

The first attempt omitted the namespace qualifier for `canonical_admissible`. Its failed source and actual log remain under attempts and logs. The fix qualified the accepted `NormalizationBridge.canonical_admissible`; the complete public contract stayed byte-identical.

The conclusion is a necessary restriction on the specified actual history. It does not prove that such a history occurs, exclude an entire original frontier, or resolve P196.
