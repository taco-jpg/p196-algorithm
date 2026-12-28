# Actual [10,13,12,18]: fifth at most17, width8 excluded

Status: source only, uncompiled. Three public endpoints have complete raw types229/242/227B and8/9/9 callers. The physical incoming statement assumes L>=5; both actual statements assume W>=5. No entire-row obstruction or global P196 result is claimed.

The existing growing-head calculation rules out growth from output prefix[10,13]. On the same nongrowing incoming word, the first four local cells give low/high carry pairs (0,0),(0,0),(0,1),(1,0) and leave low4=0, high4=1. The third input column is16 and fourth8. The general NgCell(x,0,1,y,a,b) inequality then gives y<=17 at index4. This lemma body is reused literally from upper867.

For an actual row, take the exact canonical predecessor with the original strict clock. Its first two output columns force zero final carry; its retained nextWidth equality therefore proves L=W before index4 is used. Apply the physical bound and the same actual adjacency equality at index4. At W=8, canonical reflection identifies columns3 and4, so column3=18 contradicts the same-row fifth bound17.

The twelve shared helper bodies are copied literally with exact donor offsets/hashes. New work comprises two tiny fixed-cell lemmas and the three public compositions. Neither old proof suites nor the eight saved local incoming diagnostics were rerun. The broader sibling frontier remains unproved. R134 separately owns [10,13,3,18] and its proposed fifth17/18 selection.
