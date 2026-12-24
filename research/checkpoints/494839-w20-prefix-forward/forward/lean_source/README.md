# Actual-cap proof for the saved forward prefix domains

Status: complete source draft; compilation and official replay pending.
The smaller domains are preexisting computational data. This package does not
claim their counts as a new discovery and does not rerun their census.

## Sources

P196/W20ScalarT240/PrefixWindowForward.lean
SHA256 7cc1176d0fabc81bfc671b90a2ac09800d837ae1b5faa8c94f809a397417a777.

P196/W20ScalarT240/PrefixWindowCaps.lean
SHA256 e62378862d01e2cebc26ce0e2755ceb46a14cd5fe92c9046d5432ea64c72ed7f.

Original fetched profile: c5be56f3,
research/checkpoints/494839-w20-prefix-profile/profile/P196/W20ScalarT240/PrefixWindowCaps.lean.txt,
Git blob bf20f7d760f20c5418aa5a15b9a352151640413a,
SHA256 d055479d3a44008877633eaa4540280c914f1be7e8519f13feaac24e05e740a7.

The original is preserved byte-for-byte under original/. caps_alias.patch is
the complete difference: one public caps_window_partial_edge wrapper around
the existing private actual_prefix, plus its axiom-print command. Every old
definition, proof, table and public statement is unchanged. The active old
PrefixWindow45 source was not edited.

## Exact proof obligation

For an original capsB width rows=true with4<=width, and each independent offset
b in{0,80,160}, prove simultaneously that the actual prefixes at b+45..b+53
belong to the saved smaller forward domains. Source prefix lengths remain
4 at45..48,3 at49..52,2 at53.

The old physical profile supplies every backward-domain membership. The new
proof starts with the old phase45 set, then applies the original partialEdgeB
to each actual source prefix using its own actual omitted-suffix normalization
carry and scalarCarry(b+s). Only the known exterior checker ports are shifted.
Neither actual rows nor scalar carries are identified across laps.

The Boolean forwardStepCheck(s) examines only Q in the saved forwardDomain(s)
and c in{0,1}. It computes Z with the old observedNext and verifies:
partialEdgeB(s,Q,Z,c)=true and Z in old profileDomain(s+1) imply
Z in forwardDomain(s+1).

There are636 source/carry combinations across the eight checks. No19^k source
enumeration, solver, DFS or new graph is introduced. A small Boolean extraction
of the old partial checker exposes c<=1 and observedNext=actual target; no
normalization theorem is reproved.

## Public endpoints

- caps_window_partial_edge: public alias of the existing actual-prefix theorem.
- forward_step_checked: the eight small computed successor implications.
- forward_next: applies a checked implication to one accepted partial edge.
- caps_offset_forward_profile: simultaneous actual memberships in one window.
- caps_phase_forward_window: actual-time lookup at all three independent windows.
- forward_domain_counts: exact lengths of the already saved lists.

The new actual-cap endpoints retain the explicit4<=width premise. They do not
add a dependency on the still separate WidthFour/profile-no-width source.

## Preserved domain sizes

phase | backward | forward
45 |106|106
46 |66|66
47 |51|26
48 |77|39
49 |33|13
50 |58|20
51 |20|17
52 |38|31
53 |19|12

Forward45 and46 use aliases to the old lists, whose equality to the supplied
saved arrays was checked by direct data comparison. Forward47..53 are copied
literally from the saved forward_domains.json.

## Frozen input hashes

{
  "forward_domains.json": "7817ac179df3914a81873914fa7b0bf79902e613df549861ea6dba2761708bf3",
  "inputs/backward_four.json": "9b1bcc4f4bdb38fff82f9c7e1b2106688be88d8c250a81a808910b5e5bb8cdbf",
  "inputs/minimal_prefix_results.json": "4dc596053140a1db5cdf4cceb474231ed2d5a56caaa810986d083b7b80783cb0"
}

The old minimal_prefix_results.json already records the later forward sizes.
The parent owns independent filtered-edge replay and current-input measurement.
This lane only authored the proof source and direct literal-data export.

Reservation: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8027126917

No source-state census, cap witness, new solver query, cap nonexistence result,
or P196 verdict is claimed.
