# Complete physical prefix profile from the existing proof

Status: SOURCE-COMPLETE DRAFT; canonical compilation, kernel replay, 和 axiom audit pending. Parent owns the gate 和 publication. No local build, search, graph census, pruning, or finite-checker re-evaluation was performed.

## Exposed profile

Namespace: W20ScalarT240.PrefixWindow45.

OffsetProfile rows b is a Prop structure with nine membership fields:

| Fields | Original rows | Retained coefficients | Existing domains |
|---|---|---|---|
| phase45 through phase48 | b+45 through b+48 | 4 | domain45 through domain48 |
| phase49 through phase52 | b+49 through b+52 | 3 | domain49 through domain52 |
| phase53 | b+53 | 2 | domain53 |

caps_offset_profile requires the original accepted capsB, width>=4, 和 b=0 or80 or160. Every field comes from the same original proof's actual row prefixes 和 actual omitted-suffix carry. The full chain from the local Q definition through d45 is byte-identical to the previous caps_offset_domain proof. Only its result packaging changes.

The old private caps_offset_domain is now the phase45 projection. Existing public caps_phase45_prefix 和 caps_phase45_triples keep their original statements 和 bodies.

## Actual-time consumer

profileWidth 和 profileDomain are lookups for the existing retained lengths 和 existing tables. OffsetProfile.at_phase projects the corresponding field for45<=s<=53.

caps_phase_window states, for actual t<240 和45<=t%80<=53:

    (rows.getD t []).take (profileWidth (t%80)) ∈ profileDomain (t%80)

The proof chooses the actual lap offset b=80*(t/80), proves b∈{0,80,160}, 和 uses b+t%80=t. This selects a known domain without identifying unknown rows across laps.

PrefixWindowProfileNoWidth.lean adds caps_offset_profile_of_caps 和 caps_phase_window_of_caps by supplying the existing caps_width_four result. No other assumptions or conclusions change.

## Preservation 和 scope

Original physical application SHA256:b008d0d5f024f960c08df3a1bc912d70976dc9801423dd98929c3e125585f1af.
Reused physical proof-chain SHA256:8879f8b60f053a58ca5ceb63c43aa5a1df172210c16dde6739df0852da24668a.

The original physical application file is untouched. PrefixWindow45.lean, its finite tables, 和 its finite checker proofs are untouched. This directory contains a replacement application module 和 a separate consumer; it does not contain a rewritten classifier.

These are necessary memberships for27 distinct original row positions. They are not cap witnesses, complete cap classifications, or exclusions of the entire head9 branch.

Coordination:https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8026093721

