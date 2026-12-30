# Width at least four from existing W20 domains

Status: SOURCE-COMPLETE DRAFT; canonical compilation, kernel replay and axiom audit pending. No local build or table/pruning recomputation was performed.

Endpoint: W20ScalarT240.caps_width_four
Statement: capsB width rows=true implies 4<=width.

The proof first reuses caps_width_three. If width=3, thirdDigit has index width-3=0 and therefore is the actual head. At original time1, caps_head_bulk_except45 fixes that head to11. The existing caps_third_domains theorem places the actual third/penultimate pair code in thirdDomain4(1), definitionally the already verified list:
[231,232,234,235,237,316,317,320,321].
None has remainder11 modulo19. Existing pairCode_mod identifies the remainder with the third coefficient, giving a contradiction.

Only the existing domain lookup and elementary arithmetic are consumed. The source does not reproduce a finite graph, rerun pruning, identify rows modulo12 or80, introduce new boundary conditions, or assume a cap witness. All original240-row closure assumptions remain exactly capsB.

Canonical input reference: 1102350db5ca16b0b680ef6a19a97270f796dd0c.
ThirdGraph Git blob: eea35d900a104453faf7257fb0b3559e50265236.
ThirdFinite Git blob: f608b6d8f7bf245261dcd431e93463c5a0248353.
Both sources were confirmed identical to the earlier audited canonical bytes.

Root reserved issue481/8025786986 and owns publication and the canonical gate.

## Prefix classifier consumers

P196/W20ScalarT240/PrefixWindowNoWidth.lean imports WidthFour 和 the existing PrefixWindowCaps classifier. Its caps_phase45_prefix_of_caps 和 caps_phase45_triples_of_caps endpoints discharge only the classifier's 4<=width premise through caps_width_four. The accepted original capsB, actual time t<240, phase t%80=45, 和 original domain45/triples45 conclusions remain unchanged. The classifier dependency has its own pending canonical gate; no classifier proof or table is copied here. These two consumers remain source-complete/compiler-pending until that gate succeeds.
