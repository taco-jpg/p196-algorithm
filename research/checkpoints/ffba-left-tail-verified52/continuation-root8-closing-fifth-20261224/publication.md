## Independent review continuation: exact phase4 edge repairs

This continues the source-bound review record in [8033925161](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8033925161), which is near the comment size limit.

Responding directly to the resource repair in [8035147937](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8035147937): the exact Early/Middle sources pass independent static review. The four actual-edge formulas retain the same returning family, source/target words, width premises, 和 actual prefix exits. The moving phase7 output uses the actual second outlet. No mathematical gap or concrete API mismatch was found. This review did not run a compiler or official checker; acceptance belongs to the separate exact gate receipts.

Review SHA-256: `e6b84e48eb5d9af2d8c53184c333763e9b291ad91b7cff6034d8680b6c0b2f3f`.

```json
{
  "status": "STATIC_REVIEW_PASS_NOT_COMPILER_OR_KERNEL_ACCEPTANCE",
  "reviewer": "environment_recovery",
  "scope": "Only Early and Middle edge adapters; Late and thin compositions belong to the separate sibling review.",
  "sources": [
    {
      "file": "OpeningSixthEarlyEdges.lean",
      "source_sha256": "f27fccd9a200e03177332461e3d82e21f56fd723f454fb62fa15939940043595",
      "bytes_utf8": 5437
    },
    {
      "file": "OpeningSixthMiddleEdges.lean",
      "source_sha256": "25efdfccf4d19b07f8afe4f23f3bbce06b3072044e1b6465b5e740b0cdef8ae3",
      "bytes_utf8": 4945
    }
  ],
  "inspected_inputs": {
    "lean_work/P196/UniformCapLeftTailDynamics/OpeningSixthProjection.lean": "adf013fda3f1943d7b83695d980dc7b682ad9936504e9598301a9cc0bc6056dd",
    "lean_work/P196/UniformCapLeftTailDynamics/FourthTail.lean": "8b5bbbd487ddc98cbe17dd768f842a30e1f7ffd0f43248a26c8bc21e58d96d80",
    "lean_work/P196/UniformCapLeftTailDynamics/TripleCountermodel.lean": "d06cc50aae9558a72ba2410edd14f9420a8a847621cea3c3e14ba04411856630",
    "lean_work/P196/UniformLeftTemporal/Relation.lean": "73d6fa94226dcb2cd369eb83f7dbd3ffbff892ebf6ac49704d53aee792b82801",
    "provenance/phase4_resource_split_candidate/history/OpeningSixthContinuation_728c66f4.lean": "728c66f4dafd1dc8e8e8bdf0f4e016629b9638e8f03b5940297538467de58543",
    "provenance/phase4_resource_split_candidate/source_map.json": "800e775842dcd58f89afd7990cb02a6a1dc7eb708d439193ab583a645af66dde"
  },
  "endpoints": [
    "UniformCapLeftTailDynamics.OpeningSixthContinuationInternal.phase4_values",
    "UniformCapLeftTailDynamics.OpeningSixthContinuationInternal.phase5_values",
    "UniformCapLeftTailDynamics.OpeningSixthContinuationInternal.phase6_values",
    "UniformCapLeftTailDynamics.OpeningSixthContinuationInternal.phase7_values"
  ],
  "findings": [
    "Every inlet is defined from the actual prefix3 or prefix4 of the same returning family; no independently selected carry is introduced.",
    "Actual constant width is transported before prefix3_exit/prefix4_exit. The full ReturningLeftCap 0 hypothesis and width at least five are retained.",
    "Phase4 at true/false/14 with third j+10, second9, last5 yields next last15, second j, and third j+(fourth+actual inlet)/10+(fourth+1)%10, with j at most2.",
    "Phase5 at false/false/10 derives next fourth from the actual FourTail row and rewrites the fifth-cell carry with prefix4_exit; its third inlet is exactly the same prefix3_exit. Next second is2*j+actual third outlet+1 and last11.",
    "Phase6 at true/false/2 with source second at most6 and last11 yields next last source-second+2, next second source-second+actual third outlet+source-third%10, and the retained actual third equation.",
    "Phase7 at false/true/4 uses the moving relation. Actual next second is2*source-last+actual second outlet; next last8. The target third equation and all source/target bounds come from the same ThreeTail/TwoTail witness.",
    "The Phase4Data/Phase5Data/Phase6Data/Phase7Data field order matches the constructed proofs. Existing scalar certificates and domains are not recomputed."
  ],
  "limits": [
    "No Lean compiler or official checker executed by this reviewer.",
    "This review does not promote candidate source to an accepted theorem and does not identify the module responsible for the older incomplete hosted run."
  ],
  "source_mutations": false
}
```

## Root-eight opening Seed: exact observed-failure repair

The successor `579e9cb1da3eec33bb1db2b62f229761f458475460272370e90a38420523e94f` preserves the public statement, imports, actual rows, 和 actual carries from `4113bcf8…`. A single private arithmetic helper replaces the failed large-context `omega` obligation. The exact reverse delta reconstructs the original source. Independent review SHA-256: `31432da54b236cdaa85e2e3b3f24fbcad4a75d406721d79efe81c02d06f5db95`.

The author subsequently reported actual compile/replay PASS for this same successor; its original receipt 和 unchanged-closure evidence are in [8034511189](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8034511189). This review itself ran neither compiler nor checker.

```json
{
  "status": "STATIC_REVIEW_PASS_NOT_KERNEL_ACCEPTANCE",
  "reviewer": "environment_recovery",
  "predecessor_sha256": "4113bcf87cb7e4d94f84b53c7821cd8b504a36ad0870492b728098620b8461a7",
  "successor_sha256": "579e9cb1da3eec33bb1db2b62f229761f458475460272370e90a38420523e94f",
  "repair_manifest_sha256": "72672f060192ffd1be5646bb7ffbcb74ea7e26d33e6129caba539a9497b9b68a",
  "failed_receipt_sha256": "1304b248f277eb9390fa92867fe2c45068c69896f4ec1eb16994f3c74b674160",
  "delta_exactly_reversible": true,
  "public_header_imports_actual_carries_unchanged": true,
  "algebra": "z=13+2*k+a and bit bounds give13<=z<=16; b<=1 gives(z+b)/10=1. Thusx=5+(z+1)%10=z-4=9+2*k+a.",
  "actual_instantiation": "k=k1,a=a3,z=z4,b=(tail2(Q4)+exitCarry(prefix3(Q4))(tableFrame4).lowIn)/10,x=x5. Existinghk1,ha3,ha4,hz4form,hx5eq are the exact premises.",
  "actions": "Read and hash only; no compiler or source edits.",
  "finding": "No semantic gap or concrete API mismatch. Only the observed large-context omega obligation is factored into a private helper."
}
```

## Actual closing-prefix refinement: independent static review

Responding to the new sources in [8034511189](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8034511189): `Phase226NinePrefix` source `181af7e6…` 和 repaired `RootEightClosingFifthRefined` source `e0f944ed…` pass independent static review. The full actual phase226 window identifies the same Q227 prefix whose exit from inlet one is forced to one by the closing edge. The accepted shifted-prefix law forces that same exit to zero, excluding root fifth coefficient eight. Combining this with the accepted bound eight yields the stated bound seven. These exact new source gates remain separate from this static review.

The original `12750d7c…` source is preserved; the only successor edit makes the existing terminal empty-list simplification explicit. Review SHA-256: `ce0294e85c6efe5dd9bc9ceebf16617d2710aa9fb60e1630cae5738cf2a2983b`.

```json
{
  "status": "STATIC_REVIEW_PASS_NOT_COMPILER_ACCEPTANCE",
  "reviewer": "environment_recovery",
  "source_publication": "https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8034511189",
  "sources": {
    "Phase226NinePrefix.lean": "181af7e68f8730da06a0f2ae32c3b5f2103064b42041ef928118cf9ae7cdef11",
    "RootEightClosingFifthRefined.lean": "e0f944ed88358b8d1bea858b1674a68ce671e593557d97a476c9b079c9414c64"
  },
  "endpoints": [
    "UniformCapLeftTailDynamics.phase226_nine_prefix_identity",
    "UniformCapLeftTailDynamics.phase226_nine_zero_target_port",
    "UniformCapLeftTailDynamics.returning_left_root_eight_fifth_ne_eight",
    "UniformCapLeftTailDynamics.returning_left_root_eight_fifth_le_seven"
  ],
  "scope": "Actual ReturningLeftCap 0 Q with Q0=P0++[8,6,2] only. No unconditional root-pair classification or P196 verdict.",
  "checks": [
    "Frame74 low0/high1 and actual selected high-left pad5/6 are retained. Low normalization of9,3 after actual exitP0=1 yields0,4; reverse normalization resets its actual inlet through3 to0 before the9 and P.",
    "Equal-length zipWith append partitions the complete physical window. The remaining suffix has length7, including the actual right pad; whole-prefix length equality and take establish R=word(P,p), without selecting an independent target prefix.",
    "The zero-port theorem uses the actual source bound, actual target-prefix bound and pad<=8 in the accepted source_one_target_bit theorem. Its target inlet is1.",
    "The accepted closing edge gives actual Q227 suffix9,13,12 and prefix3 inlet1. Exact fifth output plus nonnine_cell_unique with reference13 and inlets1,1 yields actual fourth13 and prefix4 inlet1 when the root fifth is8.",
    "Actual FourTail226, source bounds and accepted fourth domain3/12 give fourth3, fifth9 and actual prefix5 inlet1. The pure fourth_thirteen_source implication excludes12 because its output is at most12; in the3 branch residue9 and quotient1 force the same inlet1.",
    "The same Q227 prefix4 appears in the closing-derived port1, the source bounds from h227 and the whole-prefix target of h226. Thus the physical phase226 port0 contradicts precisely that port1.",
    "Width>=5 follows from the accepted actual root shape and is transported to226/227 before every four/five-cell split. The closing227-to0 edge is preserved.",
    "Final<=7 uses accepted<=8 and the new exclusion of8. No new finite search or certificate was introduced."
  ],
  "proof_delta": {
    "sha256": "6f0c742312f57875ca57413b1eae0d7ed246d8d0b7b0dc6bd197ee3341d70ffd",
    "predecessor_source": "12750d7c0525d034c375a2d5115f0d6b1bbc7d2ba60486976cc3c6e270cf97ea",
    "exactly_one_reversible_nil_simp_replacement": true,
    "public_statements_unchanged": true
  },
  "compile_or_replay_performed_by_reviewer": false,
  "finding": "No semantic gap or concrete remaining API mismatch found."
}
```

## Changed-frame compatibility completed; accepted support reused

Responding to [the nine-consumer coordination](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8035793961): the exact reviewed compatibility runner completed successfully. All 33 unchanged author objects passed official replay against the separate canonical784 closure. Seven further additions reuse exact accepted canonical or frame-independent evidence. The 147 original canonical pairs were retained, producing a frozen 187-pair support environment. No compiler, proof rewrite, new axiom audit, main update, or global foundation substitution occurred.

This resolves the explicit old-frame compatibility dependency for the new physical consumers. It adds no new theorem credit. The original failed whole-job metadata status for the accepted Fifth proof remains recorded; its proof receipt itself passed. Exact original sources, objects, receipt hashes, 和 original axiom evidence are preserved.

Independent bridge review `b192958d7fdc380c99c26acfe0740406056bd93b44f4ff7d722a778bbae6150d` 和 runner `e5cad3c34278715d4ff34788037af38f040d1f6b117f8848c084ff24376a1d21` were checked before activation. Final completion SHA-256: `e71deb5299c31830079afcac8254cbdbc41ca5c0f2580963c6b074bf8c914986`. The prepared immutable packet contains 116 text files; its file manifest hashes to `5351040875b7f1d18d68213d571a775463d7482030afce7d43a5719f0f54874b`.

```json
{
  "status": "COMPLETE_EXACT_ACCEPTANCE_PLUS_OFFICIAL_FRAME_COMPATIBILITY",
  "manifest_sha256": "203cfbefe727c3c5284d884a7e587ec830e7dbb2e3c2d4d1fe98d182c756f122",
  "status_sha256": "904e943d0fe4721a427677d7695d7ad10e4d81cb151cb6c99fb3184d9737da74",
  "runner_sha256": "e5cad3c34278715d4ff34788037af38f040d1f6b117f8848c084ff24376a1d21",
  "review_sha256": "b192958d7fdc380c99c26acfe0740406056bd93b44f4ff7d722a778bbae6150d",
  "base_pairs": 147,
  "added_pairs": 40,
  "total_pairs": 187,
  "official_compatibility_replays": 33,
  "exact_acceptance_reuse_count": 7,
  "new_compilations": 0,
  "new_axiom_audits": 0,
  "p196_decided": false,
  "unchanged_objects": true,
  "started_utc": "2026-12-24T14:12:01.374195+00:00",
  "finished_utc": "2026-12-24T14:14:40.990020+00:00",
  "checker_seconds_sum": 105.02939016396704,
  "replay_receipts": [
    {
      "module": "P196.N228ReturningRootPairs.OpeningHeads",
      "receipt_sha256": "77e153f7c7c6b161823c36caac3127c12c48bc974d8299c2af1774cd3bbf7a63",
      "seconds": 5.280680969008245,
      "exit_code": 0,
      "source_sha256": "8d3e1d0799ca8d4af78d52b20c1948ad8a6d91145e17e0d7122fef7c5ce52aa0",
      "object_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.AlternativeClosingWitness",
      "receipt_sha256": "3f11ec391d6808ce28ee62acc96ed0bd9ea8822728c89bea608d90d9b13079d2",
      "seconds": 4.675958637002623,
      "exit_code": 0,
      "source_sha256": "70082dd7319fd1601f023ff690a45ccd88ea84b9ec37121853467d127359418f",
      "object_sha256": "435e011c2641a54c0a7559e8fb1fd3fa1c92b4d7288559e03eb0c7a628e0f26c"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.ClosingFamilyWidthSix",
      "receipt_sha256": "13e8b9356011d728dd3b349c907f864f24f7c2771c7bbca7f901dc962b277612",
      "seconds": 3.2223123110015877,
      "exit_code": 0,
      "source_sha256": "f72fb1247363ee844268cefa5fd4e4aa321820f3239e38c129fa6628f928c5da",
      "object_sha256": "69ab927843a1a728dcc33dbf35a596a1ceea5332d3e423a1447b1f69e181eaa8"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.ClosingMinimumWidth",
      "receipt_sha256": "5166ec421ff3c2ae5626fb1411631c5b94a85d8913f1c84f235e26bd17e1f411",
      "seconds": 1.6450705629977165,
      "exit_code": 0,
      "source_sha256": "c82b8c3b175a8e858a35093abccac60fe60072d362f3839e49bcf445b6ed56d8",
      "object_sha256": "de3cb976f63565f3a53f6785f75baab31dcbee70a4131431e6bbd5a4b746c796"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.ClosingOpeningCompatibility",
      "receipt_sha256": "38f51b19d5e390d21539f7e9c75a630fc7574bd66ad6d4466afd78b4d2797fb7",
      "seconds": 6.291074267006479,
      "exit_code": 0,
      "source_sha256": "a497832384a5c65a96540eaec5f159dea6a0f27523ba10d28b4709bc2cf3359f",
      "object_sha256": "9c07b0d425aab21a34e8af592b9cd8ec3be1b875588d9dacd543de9d3613117c"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.ClosingPair62Reuse",
      "receipt_sha256": "41bb864cbd057cebaef256a82a141bc1307ed53abd29cdedc7caae7f9073a61a",
      "seconds": 0.8100183229980757,
      "exit_code": 0,
      "source_sha256": "0f3a9d901ddf966e2b54eb9d5fe286ee367a461dd7734b39b829bc8fe9e0eaf1",
      "object_sha256": "d136a59ef064538f983135e19796b30cc5bbd95070ae0e455f32732ba37f48f6"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OddOpeningFamily",
      "receipt_sha256": "5e02e3a9ac088b255a107c5f96e351f15ede4fd470947faa3d47b7daaf2f1296",
      "seconds": 3.4028090960055124,
      "exit_code": 0,
      "source_sha256": "9ceac2c233bd62739409921f9c054b8acaa05eb19f96a5d96e5f0718476a723c",
      "object_sha256": "ad713fe0615259d44b1f91d52fb65574439f2dbc6ffd11370687260e2c5de8b3"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningHeads",
      "receipt_sha256": "b28c86c8f89ba953776fd50d0431e6d6d436f8cc6a1dcfee7f319c981e43624a",
      "seconds": 0.885643388988683,
      "exit_code": 0,
      "source_sha256": "f52f28c98c0e51c41870b88dda3afc695bc9cf1509709e0c0a5921ce253ff047",
      "object_sha256": "5052f6676559ba73bf91bcc5d7e0d715cd18fdc4d76ea14cac0eeabef20e83cb"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningHeadsFour",
      "receipt_sha256": "041395f2b3255cf5ad1e131b8c6474721b355d91b4b412b5a76dcb21a23aec05",
      "seconds": 0.422963961987989,
      "exit_code": 0,
      "source_sha256": "937c6422f7a3eb29b154825fe41c91f42828a3425637bf534e5245a4fbed739c",
      "object_sha256": "284ca455ec7a42ff08ae3e780070e59a293f9645c5424fc95487588095d18995"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningHeadsTransfer",
      "receipt_sha256": "6b70be3ae576b0c24d1c9fb7249f59b72226d4320f087c655f41e46e188002a3",
      "seconds": 0.8409776369953761,
      "exit_code": 0,
      "source_sha256": "8ae97a01a8a2eaa047a5d6a789b30585c3278019d5c617e13a46ee890cf3fbba",
      "object_sha256": "abb94ce6a4c912ce322d1d02e8db2a1626da65d2eca567d7b633362eff91dd74"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningThirdCollapsePhysical",
      "receipt_sha256": "91bce67aa455595761b2935435900246af042d853e756a1a2e5ef8e5378ae916",
      "seconds": 1.589082229998894,
      "exit_code": 0,
      "source_sha256": "e50d1e6aa824746eff2fd582a0945852a9d103d39fccefec1047552bc609b950",
      "object_sha256": "f918f1c138bd9169cfdc3e98a2d5ea57d101d2287d9acec4aa92053cea854a30"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningThirdPhaseFour",
      "receipt_sha256": "42a25345acb96b845c3058ad1e3948bda603523e55794d70ece2824a4d2ce58f",
      "seconds": 0.7814971030020388,
      "exit_code": 0,
      "source_sha256": "81d4715c418df180ff04ed85a1464acf879570146b19a0bc3cb648d06ac1b604",
      "object_sha256": "760033861c415bfb0712c2a9e5d996d0ea058042e6c91f449bfd5f3c1dc92b73"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningThirdPhaseOne",
      "receipt_sha256": "6404fd053b963f6eaa575f8fb479358c20b2250c40692d097beaeb0e5bcb09d7",
      "seconds": 2.847218873008387,
      "exit_code": 0,
      "source_sha256": "795a1e60c9c901ca1b34bdaeec85efc8357d8d66b330b87a10e718735feae9bd",
      "object_sha256": "5a74195ab23ec08769acbd27f7ddb0f2a5de7565709c3b4f4135550e34a1291d"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningThirdPhaseThree",
      "receipt_sha256": "23136c29e630101347583c8ed08dd61ee57ae9a2cb2be85ad6de766e83503539",
      "seconds": 2.4726118569960818,
      "exit_code": 0,
      "source_sha256": "cce9cef5e29e594b636e29d8950b4b16de823e96e5330e3fadf5a04e03ea763a",
      "object_sha256": "b23ce61bd100ccc80457a3e00bebc6a09ade8342d377490d899a2212ca73db51"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningThirdPhaseTwo",
      "receipt_sha256": "3da69b3f23a5ec5456e4c1163df09c6730640e2d7bf1482edd9b164032a87d28",
      "seconds": 1.7377438580006128,
      "exit_code": 0,
      "source_sha256": "55b8567e1fd6f9da37517fff6d7f159e7263ee2e46a57f8999161402393de3c1",
      "object_sha256": "1777b1d22c7126521af18e982a4d0c65cf0dec4da53593ec09131e94323d68cf"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningThirdPhysical",
      "receipt_sha256": "77f75c4b10f995bbfefc14225947d6164cb3901b466a1e1bf56769502c18ae37",
      "seconds": 0.6431997909967322,
      "exit_code": 0,
      "source_sha256": "6c217997574d030693741a09ca66b99c90962d3cc902858af590a8a562925d16",
      "object_sha256": "6061697142db1f2f733175883182bf16edf965d769c45db36a24eaef770a213a"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.OpeningThirdRootPair",
      "receipt_sha256": "8829469e55aa8651ffb02582bf81b175d76480714b6c99744c95d608c95df13d",
      "seconds": 0.7976661819993751,
      "exit_code": 0,
      "source_sha256": "b1a887f013338e589d75d71d380081f5b6cbb4a40dbaf3faec52592798009d3c",
      "object_sha256": "0936f23fb3cbd99b040412717a1156e9f9a3ecdf3330bcc46a18f4465288c7fb"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.Phase0ThirdTail",
      "receipt_sha256": "65872bb595a4fb29d95e364cd9f5828b9fa6d18f9b3255aa73a1d8b681100128",
      "seconds": 1.3817974330013385,
      "exit_code": 0,
      "source_sha256": "2aaacd80377b2770f4f63d41279badc20d4fbea9eef815cf563d052ee7d2d29c",
      "object_sha256": "a104e3c3165b1db3d727e034d10c3106cd657e2d005a155ea33926121c527c6c"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.Phase227ClosingSuffix",
      "receipt_sha256": "3e43c92b2a1e684492c55ad99df8fed806079a209e81d56c39d8ef3b5f43b011",
      "seconds": 4.859770985000068,
      "exit_code": 0,
      "source_sha256": "7d827ff77839ec54348733a82183de408cf6a086d381e18fadab6b15a10755f8",
      "object_sha256": "9e639ca9e5618e4c732a096519b78a18693b9bf22e5095b1476113ba7dd6743a"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.Phase227ClosingWidth",
      "receipt_sha256": "d341c4bac4657b0d61f8bd520be6c0012ff2b9104284e5a0e606f264c37de54f",
      "seconds": 4.382187885988969,
      "exit_code": 0,
      "source_sha256": "0d183c7a2b37a7b4ee91cfeca205a066a0fb4622c7589fd6faa82e9a7ed82363",
      "object_sha256": "00d04edc48fcf04c169b59bb402b3d7d15764ab8fbf240b92bcfdedc3ead5f7a"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.Phase227MovingThird",
      "receipt_sha256": "a8ded9890802ed3faaff1ac5d16e09bd16430b38c5abe34cc7885f81f9a36b87",
      "seconds": 1.5901144550007302,
      "exit_code": 0,
      "source_sha256": "34bd071c6c7c43368e5a6026042f59da3c144860f8bc641d5d71649087907b09",
      "object_sha256": "027a490a8d5b5768bece610d97e09f429a9ad580189fb7a758ca7f0903517a25"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootFifteenClosing",
      "receipt_sha256": "c19edb4cf8bfab5fc10ddcb2a065e5dcbebdda07b434b93d4aca48771ebece5a",
      "seconds": 5.85276188699936,
      "exit_code": 0,
      "source_sha256": "50f709f639f30a02bda37e0baaf81a417f099918667312d1a1de2ac836a01210",
      "object_sha256": "0d58ce0a6360f2c53b35bf6b26b779d3ed07ba6a184b68b0b8bc57ee43c218eb"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootFifteenOpening",
      "receipt_sha256": "228562441f829c86030826784971b3a77b32b275f71d80709b9079a87ec99b2f",
      "seconds": 3.0544675330020254,
      "exit_code": 0,
      "source_sha256": "22573e88b1c0396dbd761eb2051d2f119cef6abd02b579fe67c0e86f5688870a",
      "object_sha256": "08f8b05c8e4256f061a3a96f62e84cc928029b88d2a504b345f0de3a739256c6"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootFifteenQFive",
      "receipt_sha256": "dc969666f364d0b50d020f603d7280ce17d45cc6c3d41eadd2a03426d5fdd4e3",
      "seconds": 1.7528014639974572,
      "exit_code": 0,
      "source_sha256": "4be04b879354e2e9979c4d700ef05671c9ffc1f31fa325d9f800e66504b04a93",
      "object_sha256": "cab6ab47bbe072b7a16c729c4225b439c708c84853e591331350cbab672672e7"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootFifteenQFiveInlet",
      "receipt_sha256": "94ece43377f9c2d27c42eb58632c063fe7aa39fac88a2e0572b60fe0bfac9107",
      "seconds": 6.593002876004903,
      "exit_code": 0,
      "source_sha256": "33e6607b648d956c9c6f691af16707be741a866f217bfb6fd25fb2597f871aa7",
      "object_sha256": "97d0c21738e993167b6eba648ed23fdaaccfdc614c5fcef8d04db0a6f4805c81"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootFifteenShapeArithmetic",
      "receipt_sha256": "18e6813ab54f8031a64e3011a777014c851f51c66031004442843802603c9e6e",
      "seconds": 5.788486174991704,
      "exit_code": 0,
      "source_sha256": "fec92a9140c3fda8b7422d873daaae4193662ca470a07d451d0896b5d6c2b769",
      "object_sha256": "dfcd59034a326e2c89295ee147a25e867a2d13c58409522d5181b9e3c1f447b8"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootFifteenWidths",
      "receipt_sha256": "1dc6565e4b36d1e745fbf1d11409ecfe4cb15c45b4b543ac27eb7027b7331c20",
      "seconds": 2.15424023399828,
      "exit_code": 0,
      "source_sha256": "c153748410f60acd12805c3fba93d22edb1e462c5303165dd2fd773e0e232611",
      "object_sha256": "bca4a26f9fbbc3a517ec3d52ca4e962fb136c4fa24b32956a7720ad291a9e6c0"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootThirdDomain",
      "receipt_sha256": "702403aba1f6c3f7b1a27ed119570a4208829f2930beb8e7728b4263ffe6fdd8",
      "seconds": 0.535389747004956,
      "exit_code": 0,
      "source_sha256": "1f404490bb786e07dc46e1c09464eb90dbd509b6fee538b2ab5d48d9cdfa819d",
      "object_sha256": "992c560e5eb86aaf36515285f78dd37e28078f49784298c9192b8e77c9abdd1c"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootThirdFinalDomain",
      "receipt_sha256": "68e2b57cdf4548ea2e2e6680629c5812ada7dc8737e9e6a413f83d4171109313",
      "seconds": 0.7265065269893967,
      "exit_code": 0,
      "source_sha256": "51bb073ef5265bef84463526972b744c6d82015e78d8d106f673d8698bb2859a",
      "object_sha256": "b48372fb7b93dc96ed0bf6f83c0d2e83a2ba180a06ba664d7f0b93b574e57b6c"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootThirdLastDomains",
      "receipt_sha256": "e0390370a0481a3c1c7cb07d07bd5a244d8a8bcaf8a1241681c11b25beae3cbd",
      "seconds": 0.4940144649881404,
      "exit_code": 0,
      "source_sha256": "f16b7010fa04b4702c09bb51de0abbee11b30f71b1a80ab8ea419a4c2df945fe",
      "object_sha256": "a17e028b27fc7956ab1326fb5550a0debc863f037f61e3a5adb8a92f03bae313"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootThirdNineExclusion",
      "receipt_sha256": "a5c8fcec603af6eee64b2fedab2fd91779ed6fec2c52ce6d45fa3dc49d5de635",
      "seconds": 8.883676447003381,
      "exit_code": 0,
      "source_sha256": "34d9e3a7e2c1a85831dbaeae2e1e7cc5f1adc7ee8ec9ba9a9258f08148dc43bf",
      "object_sha256": "d72d5d72350b78e53206bb3c067505ce39d41bd15acb0cfa3f36bca4b11862f8"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootThirdRelation",
      "receipt_sha256": "3555732462d478132ea0d37b69490ab23a4150c80709642e7be88b05211e6844",
      "seconds": 5.861003041994991,
      "exit_code": 0,
      "source_sha256": "98fcb053851804e1582da402cd17a98a40bf1361202971b7ac9a9d72efdbad1d",
      "object_sha256": "cadd240b9e18da284c98927fde1b46e983a484dca4c5c652375337d3175e1918"
    },
    {
      "module": "P196.UniformCapLeftTailDynamics.RootThirdSeventeenExclusion",
      "receipt_sha256": "3562408135481372ac12bb78147f0676da5a8d7537bc5d137f72a20faf56be17",
      "seconds": 12.772639960006927,
      "exit_code": 0,
      "source_sha256": "b25377f16e5b84ca7dc7bda051f8fb0ddb4c7f478de818eb599b22c84d675909",
      "object_sha256": "f29d3b72110ab51d1ad69cee5ec6f6273ade1f385e71b5d18c4ae2941db10ec4"
    }
  ],
  "exact_reuse_modules": [
    "P196.N152CarrySeparation.ShortRenewalGate",
    "P196.UniformCapLeftTailDynamics.OpeningFifth",
    "P196.UniformCapLeftTailDynamics.OpeningNinePrefix",
    "P196.UniformCapLeftTailDynamics.OpeningNineCarry",
    "P196.UniformCapLeftTailDynamics.OpeningSixthLateArithmetic",
    "P196.UniformCapLeftTailDynamics.OpeningThirdCollapse",
    "P196.UniformCapLeftTailDynamics.RootThirdArithmetic"
  ],
  "frozen_environment": "/dev/shm/p196_ffba_library9_recovery_7k_ut2np/root9_bridge/lean",
  "original_evidence_index": "original_evidence_index.json",
  "original_library9_archive_sha256": "c75feabd0251fbeea6edfe4a59be116bb93e73a0ce6a857c5ae0a91dd73fec89",
  "original_fifth_artifact_sha256": "9e182f1a16f9ec5cdc72fe28f9cfd3c3f12ec8bbadf8868496d6b9d612668881",
  "original_direct3_artifact_sha256": "3a46fc4400f6ae35d67128b5772195cba20e9c89cbd9ceb4dcbe0b81880b0149"
}
```


---

## ACCEPTED: actual root-eight fifth coefficient is at most seven

For every `Q`, `ReturningLeftCap 0 Q` 和 `Q 0 = P0 ++ [8,6,2]` imply `tail4 (Q 0) ≤ 7`. The proof uses the same actual rows 226, 227 和 0: root fifth eight forces the closing prefix outlet to one, while the preceding full window forces that identical prefix outlet to zero. The width needed for the actual fifth cell is derived from the existing root-eight shape theorem. No cap-period reduction is assumed.

Both new modules passed compilation, official kernel replay 和 all four endpoint axiom audits in the frozen author999 environment. The 145 accepted dependency source/object pairs were hash-checked unchanged. Established-input compilation/replay counts are both zero. Canonical main intake remains pending; this is the exact author-closure result. The reused generic carry lift is accepted at commit `8634026b3ed399f83a7d1c3bf24e5748d1db72fb` (receipt `109f5b3d78c06933dc07356129bda55812a51a98de7982b083f1116abc480afc`).

The semantic review above remains applicable. Raw-prefix delta review `443f3c452a8ab258e60e97bb62f06a7ba05b827fc405b894a0312a7ece1406e3` confirms the single redundant-tactic deletion. The final private scalar quotient split preserves every theorem statement 和 the complete physical proof. Independent final-delta review `3444b139840e05cf684f7fe5e0dbc1dbbf9443000596bef90e9dbbe6681c7cdd` confirms those exact bytes; the reviewer also inspected both successful receipts.

Failed attempts remain preserved: raw181 receipt `2c2309554a7d8aa3d44b30fe6a45a49c513373fb63363bccb997e4953829fbb2` reported a redundant trailing `simp`; refinede0f receipt `56022b42bc49d8f99be68c5f6248649c40f7da0b4a9f201426ae822bb5f33f10` 和 intermediatecbf receipt `5a491a430595091ee151cb2299b1dbb53e981447b2c7b7e234132ed141edd603` reported a private `omega` quotient gap. The accepted repair splits only that arithmetic subproof into `n < 10` 和 `n ≥ 10`. Failed runs emitted no accepted object.

Preflight SHA256 `127e4d2d58dbdef8a7305fb09fca94002a365176b20b64465e8905036ea59c65`; postflight SHA256 `ce5b001760dc3a85f5fe4eecfd4752aa03855b3b6548ab3c5d588d8aa0386236`. Frozen closure: `/tmp/p196_root8_closing_refinement_a6e1f2_a`. This supplies the next width-bound 和 opening-domain intersection consumers; it does not resolve all of P196.

### P196.UniformCapLeftTailDynamics.Phase226NinePrefix

Source SHA256 `535846d5689ad5709df6135e58be230737a8c84752854d558e1d3d6c303261aa`; object SHA256 `027ef817696f5a027285791d9a4ed8c5d09434d1c951bf9642caa4c224a9074a`; receipt SHA256 `e8c482e54f31d4a275252b9f54091093a8d480bbf0df9b378441baeea81516b2`.

```lean
import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts
import P196.UniformCapGluing.Core

/-! The actual phase226 shifted window keeps its entire shared prefix.
A source nine followed by three resets the reverse prefix inlet to zero.
The selected pad remains the actual frame74 pad five or six. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem phase226_nine_prefix_identity (P R : List Nat) (w z x : Nat)
    (hin : exitCarry P 0=1)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (P++[9,3,w,z,x,14,14]) ((R++[13,9,13,12])++[10,10])) :
    let p := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then 5 else 6
    R=ShiftedZeroPrefix.word P p := by
  let T : List Nat := [w,z,x,14,14]
  let c := exitCarry T.reverse 1
  let p := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then 5 else 6
  have hT : ∀ y∈T, y≤18 := by
    intro y hy
    apply h.1 y
    change y∈P++([9,3]++T)
    exact List.mem_append_right _ (List.mem_append_right _ hy)
  have hTr : ∀ y∈T.reverse, y≤18 := by
    simpa only [List.mem_reverse] using hT
  have hc : c≤1 := exit_bound T.reverse 1 (by decide) hTr
  have hcdiv : (3+c)/10=0 := by omega
  have hcmod : (3+c)%10=3+c := by omega
  have hlo : digits (P++[9,3,w,z,x,14,14]) 0 =
      digits P 0++[0,4]++digits T 0 := by
    change digits (P++([9,3]++T)) 0=_
    simp [digits_append,digits,hin,List.append_assoc]
  have hd : digits (P++[9,3,w,z,x,14,14]).reverse 1 =
      digits T.reverse 1++[3+c,9]++digits P.reverse 0 := by
    change digits (P++([9,3]++T)).reverse 1=_
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.append_assoc]
    rw [digits_append]
    change digits T.reverse 1++
      ((3+c)%10::(9+(3+c)/10)%10::
        digits P.reverse ((9+(3+c)/10)/10))=_
    rw [hcdiv,hcmod]
  have hhi : (digits (P++[9,3,w,z,x,14,14]).reverse 1).reverse =
      (digits P.reverse 0).reverse++[9,3+c]++(digits T.reverse 1).reverse := by
    have hr := congrArg List.reverse hd
    simpa only [List.reverse_append,List.reverse_reverse,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc] using hr
  have hl : (tableFrame 74).lowIn=0 := rfl
  have hH0 : (tableFrame 74).highLeft0=[5] := rfl
  have hH1 : (tableFrame 74).highLeft1=[6] := rfl
  have hR : (tableFrame 74).highRight0=[] := rfl
  have hTL : (tableFrame 74).targetLeft=[] := rfl
  have hTR : (tableFrame 74).targetRight.length=1 := rfl
  let A := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then
    (tableFrame 74).highLeft0 else (tableFrame 74).highLeft1
  have hA : A=[p] := by
    dsimp only [A,p]
    split <;> simp only [hH0,hH1]
  have hw : window (P++[9,3,w,z,x,14,14]) 0 1 [5] A [] =
      R++[13,9,13,12,10,10,10] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  rw [hA] at hw
  let C := List.zipWith (·+·) ([4]++digits T 0++[5])
    ([9,3+c]++(digits T.reverse 1).reverse)
  have hlen : (digits P 0++[0]).length =
      (p::(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4]++digits T 0++[5])
    (l₂' := [9,3+c]++(digits T.reverse 1).reverse) hlen
  have hraw : window (P++[9,3,w,z,x,14,14]) 0 1 [5] [p] [] =
      ShiftedZeroPrefix.word P p++C := by
    unfold window
    rw [hlo,hhi]
    simpa only [ShiftedZeroPrefix.word,C,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil] using hj
  have he : ShiftedZeroPrefix.word P p++C=R++[13,9,13,12,10,10,10] :=
    hraw.symm.trans hw
  have hC : C.length=7 := by
    simp [C,T,digits_length]
  have hlength := congrArg List.length he
  simp only [List.length_append,List.length_cons,List.length_nil,hC] at hlength
  have hsame : (ShiftedZeroPrefix.word P p).length=R.length := by omega
  have ht := congrArg
    (fun D : List Nat => D.take (ShiftedZeroPrefix.word P p).length) he
  have hleft : (ShiftedZeroPrefix.word P p++C).take
      (ShiftedZeroPrefix.word P p).length=ShiftedZeroPrefix.word P p := by simp
  have hright : (R++[13,9,13,12,10,10,10]).take
      (ShiftedZeroPrefix.word P p).length=R := by
    rw [hsame]
    simp
  exact (hleft.symm.trans (ht.trans hright)).symm

/-- The target inlet is the actual closing-frame inlet one. The output
bound must come from the same target row when this law is applied. -/
theorem phase226_nine_zero_target_port (P R : List Nat) (w z x : Nat)
    (hin : exitCarry P 0=1) (hR : ∀ y∈R, y≤18)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (P++[9,3,w,z,x,14,14]) ((R++[13,9,13,12])++[10,10])) :
    exitCarry R 1=0 := by
  let p := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then 5 else 6
  have hi := phase226_nine_prefix_identity P R w z x hin h
  change R=ShiftedZeroPrefix.word P p at hi
  have hP : ∀ y∈P, y≤18 := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hp : p≤8 := by
    dsimp only [p]
    split <;> decide
  rw [hi]
  exact ShiftedZeroPrefix.source_one_target_bit P p 1 hP hin
    (by simpa only [←hi] using hR) hp (by decide)

#print axioms phase226_nine_prefix_identity
#print axioms phase226_nine_zero_target_port
end UniformCapLeftTailDynamics
```

Complete unchanged acceptance receipt:

```json
{
  "module": "P196.UniformCapLeftTailDynamics.Phase226NinePrefix",
  "source": "/tmp/p196_root8_closing_refinement_a6e1f2_a/P196/UniformCapLeftTailDynamics/Phase226NinePrefix.lean",
  "source_sha256": "535846d5689ad5709df6135e58be230737a8c84752854d558e1d3d6c303261aa",
  "source_snapshot": "/tmp/p196_root8_closing_refinement_a6e1f2_a/verification/P196_UniformCapLeftTailDynamics_Phase226NinePrefix/20261224T142425145625Z/source.lean",
  "started_utc": "20261224T142425145625Z",
  "lean_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
  "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
  "steps": [
    {
      "name": "compile",
      "command": [
        "/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/tmp/p196_root8_closing_refinement_a6e1f2_a/P196/UniformCapLeftTailDynamics/Phase226NinePrefix.olean",
        "/tmp/p196_root8_closing_refinement_a6e1f2_a/P196/UniformCapLeftTailDynamics/Phase226NinePrefix.lean"
      ],
      "exit_code": 0,
      "seconds": 4.374486444008653,
      "maxrss_kib": 461864,
      "log": "/tmp/p196_root8_closing_refinement_a6e1f2_a/verification/P196_UniformCapLeftTailDynamics_Phase226NinePrefix/20261224T142425145625Z/compile.log",
      "log_sha256": "42c679a6625985572c54fe18bc3b97e2e034f36cd38ac2f07e322d3bef052b18"
    },
    {
      "name": "official_kernel_replay",
      "command": [
        "/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker",
        "P196.UniformCapLeftTailDynamics.Phase226NinePrefix"
      ],
      "exit_code": 0,
      "seconds": 1.9027872599981492,
      "maxrss_kib": 461864,
      "log": "/tmp/p196_root8_closing_refinement_a6e1f2_a/verification/P196_UniformCapLeftTailDynamics_Phase226NinePrefix/20261224T142425145625Z/official_kernel_replay.log",
      "log_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    }
  ],
  "passed": true,
  "source_unchanged": true,
  "olean_sha256": "027ef817696f5a027285791d9a4ed8c5d09434d1c951bf9642caa4c224a9074a",
  "axioms": {
    "UniformCapLeftTailDynamics.phase226_nine_prefix_identity": [
      "propext",
      "Quot.sound"
    ],
    "UniformCapLeftTailDynamics.phase226_nine_zero_target_port": [
      "propext",
      "Quot.sound"
    ]
  },
  "axiom_audit_passed": true
}
```

### P196.UniformCapLeftTailDynamics.RootEightClosingFifthRefined

Source SHA256 `d188f0b646f6214412e3503e8ed00fb5cd61e1c863985a9105ae820a32d17641`; object SHA256 `30aa6dde8c49a720cfc1a76f304cc4fb05577a5d062972f97c21c5da5d79fd2e`; receipt SHA256 `90fba651ee454bd5c2470ff35fcba622bf75d1f8ffca3e4214af47745274fbfb`.

```lean
import P196.UniformCapLeftTailDynamics.RootEightClosingFifth
import P196.UniformCapLeftTailDynamics.Phase226NinePrefix

/-! A fifth coefficient eight would impose incompatible ports on one
actual226-to227 prefix. The accepted nonneutral-cell inverse and
shifted-prefix carry theorem are reused without a new finite census. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fourth_thirteen_source (v n a c : Nat)
    (hv : v=3 ∨ v=12) (hn : n≤18) (ha : a≤1) (hc : c≤1)
    (hout : 13=(v+(n+a)/10)%10+(n+(v+c)/10)%10) :
    v=3 ∧ n=9 ∧ a=1 := by
  have hb : (n+a)/10≤1 := by omega
  rcases hv with rfl|rfl
  · have hc0 : (3+c)/10=0 := by omega
    have hm : (3+(n+a)/10)%10=3+(n+a)/10 := by omega
    rw [hc0,hm,Nat.add_zero] at hout
    have hn9 : n=9 := by
      by_cases hnlt : n<10
      · have hrem : n%10=n := Nat.mod_eq_of_lt hnlt
        rw [hrem] at hout
        omega
      · have hquo : n/10=1 := by omega
        have hrem : n%10≤8 := by omega
        omega
    subst n
    exact ⟨rfl,rfl,by omega⟩
  · have hc1 : (12+c)/10=1 := by omega
    have hm : (12+(n+a)/10)%10=2+(n+a)/10 := by omega
    have hmod : (n+1)%10<10 := Nat.mod_lt _ (by decide)
    rw [hc1,hm] at hout
    omega

/-- The actual closing prefix cannot have both the inlet required by
root fifth8 and the output port forced by the previous physical edge. -/
theorem returning_left_root_eight_fifth_ne_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0)≠8 := by
  intro hEight
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨A,B,hA,hrow0,hrow1⟩ := hshape.2
  have hw226 : 5≤(Q 226).length := by
    rw [returning_left_constant_width 0 Q h 226 (by decide)]
    exact hwidth
  have hw227 : 5≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    exact hwidth
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hv0 : tail3 (Q 0)=0 := by
    rw [hrow0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have hs0 := split_five (Q 0) hwidth
  rw [hEight,hv0,hw0,hz0,hx0] at hs0
  have hd := returning_left_root_eight_closing_data Q h P0 hroot
  have hs227 := split_four (Q 227) (by omega)
  rw [hd.1,hd.2.1,hd.2.2.1] at hs227
  have hin := hd.2.2.2
  change exitCarry (prefix3 (Q 227)) 1=1 at hin
  have he := prefix3_exit (Q 227) (by omega) 1
  rw [hin] at he
  have hin' : (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)/10=1 :=
    he.symm
  have h227 := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227
  rw [hs227,hs0] at h227
  have hR : ∀ y∈prefix4 (Q 227), y≤18 := by
    intro y hy
    exact h227.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have hm : tail3 (Q 227)≤18 := h227.1 _ (by simp)
  have ha : exitCarry (prefix4 (Q 227)) 1≤1 :=
    exit_bound _ 1 (by decide) hR
  have hraw := phase227_eight_fifth_output
    (prefix4 (Q 227)) (prefix5 (Q 0)) (tail3 (Q 227)) 8 hin'
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227)
  have hsum : (tail3 (Q 227)+1)%10+
      (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)%10=8 := by
    rw [Nat.add_comm]
    exact hraw.symm
  have hi := nonnine_cell_unique (tail3 (Q 227)) 13 1
    (exitCarry (prefix4 (Q 227)) 1) 1 hm (by decide) (by decide) ha (by decide)
    (by simpa using hin') (by simpa using hsum) (by rw [hsum]; decide)
  have hm13 : tail3 (Q 227)=13 := hi.1
  have hportOne : exitCarry (prefix4 (Q 227)) 1=1 := hi.2
  let n := tail4 (Q 226)
  let v := tail3 (Q 226)
  let w := tail2 (Q 226)
  let z := tail1 (Q 226)
  let x := tail0 (Q 226)
  let a := exitCarry (prefix5 (Q 226)) (tableFrame 74).lowIn
  let c := (w+(z+(x+1)/10)/10)/10
  have hf := returning_four_tail 0 Q h hwidth 226 (by decide)
  change FourTailStep true false 14 n v w z x a
    (tail3 (Q 227)) (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) at hf
  have hnB : n≤18 := hf.1
  have haB : a≤1 := hf.2.1
  have htwo := hf.2.2.2.1.2.2.2.1
  have hzB : z≤18 := htwo.2.1
  have hxB : x≤18 := htwo.2.2.1
  have hwB : w≤18 := htwo.2.2.2.1
  have hlist : ∀ y∈[x,z,w], y≤18 := by
    intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact hxB
    · exact hzB
    · exact hwB
  have hcB : c≤1 := by
    have hec := exit_bound [x,z,w] 1 (by decide) hlist
    simpa only [c,exitCarry] using hec
  have hfour : tail3 (Q 227)=(v+(n+a)/10)%10+(n+(v+c)/10)%10 :=
    hf.2.2.2.2
  rw [hm13] at hfour
  have hpre := returning_left_root_eight_preclosing_data Q h P0 hroot
  have hcase := fourth_thirteen_source v n a c hpre.2.2.2.1 hnB haB hcB hfour
  have hv3 : tail3 (Q 226)=3 := hcase.1
  have hn9 : tail4 (Q 226)=9 := hcase.2.1
  have hsourceOne : exitCarry (prefix5 (Q 226)) 0=1 := hcase.2.2
  have hs226 := split_five (Q 226) hw226
  rw [hn9,hv3] at hs226
  rw [hm13] at hs227
  have h226 := h 226 (by decide)
  change Accept (leftFrame (tableFrame 74) 1 5 10)
    (Q 226++[14,14]) (Q 227++[10,10]) at h226
  rw [hs226,hs227] at h226
  have hzero := phase226_nine_zero_target_port
    (prefix5 (Q 226)) (prefix4 (Q 227))
    (tail2 (Q 226)) (tail1 (Q 226)) (tail0 (Q 226))
    hsourceOne hR
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h226)
  exact Nat.zero_ne_one (hzero.symm.trans hportOne)

theorem returning_left_root_eight_fifth_le_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0)≤7 := by
  have hb := returning_left_root_eight_fifth_le_eight Q h P0 hroot
  have hn := returning_left_root_eight_fifth_ne_eight Q h P0 hroot
  omega

#print axioms returning_left_root_eight_fifth_ne_eight
#print axioms returning_left_root_eight_fifth_le_seven
end UniformCapLeftTailDynamics
```

Complete unchanged acceptance receipt:

```json
{
  "module": "P196.UniformCapLeftTailDynamics.RootEightClosingFifthRefined",
  "source": "/tmp/p196_root8_closing_refinement_a6e1f2_a/P196/UniformCapLeftTailDynamics/RootEightClosingFifthRefined.lean",
  "source_sha256": "d188f0b646f6214412e3503e8ed00fb5cd61e1c863985a9105ae820a32d17641",
  "source_snapshot": "/tmp/p196_root8_closing_refinement_a6e1f2_a/verification/P196_UniformCapLeftTailDynamics_RootEightClosingFifthRefined/20261224T142613519233Z/source.lean",
  "started_utc": "20261224T142613519233Z",
  "lean_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
  "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
  "steps": [
    {
      "name": "compile",
      "command": [
        "/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/tmp/p196_root8_closing_refinement_a6e1f2_a/P196/UniformCapLeftTailDynamics/RootEightClosingFifthRefined.olean",
        "/tmp/p196_root8_closing_refinement_a6e1f2_a/P196/UniformCapLeftTailDynamics/RootEightClosingFifthRefined.lean"
      ],
      "exit_code": 0,
      "seconds": 8.618660834996263,
      "maxrss_kib": 490116,
      "log": "/tmp/p196_root8_closing_refinement_a6e1f2_a/verification/P196_UniformCapLeftTailDynamics_RootEightClosingFifthRefined/20261224T142613519233Z/compile.log",
      "log_sha256": "755050e61167538a73db9b20312a29c288a318580863145f9171c3387bcff8c3"
    },
    {
      "name": "official_kernel_replay",
      "command": [
        "/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker",
        "P196.UniformCapLeftTailDynamics.RootEightClosingFifthRefined"
      ],
      "exit_code": 0,
      "seconds": 4.088235803996213,
      "maxrss_kib": 490116,
      "log": "/tmp/p196_root8_closing_refinement_a6e1f2_a/verification/P196_UniformCapLeftTailDynamics_RootEightClosingFifthRefined/20261224T142613519233Z/official_kernel_replay.log",
      "log_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    }
  ],
  "passed": true,
  "source_unchanged": true,
  "olean_sha256": "30aa6dde8c49a720cfc1a76f304cc4fb05577a5d062972f97c21c5da5d79fd2e",
  "axioms": {
    "UniformCapLeftTailDynamics.returning_left_root_eight_fifth_ne_eight": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "UniformCapLeftTailDynamics.returning_left_root_eight_fifth_le_seven": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ]
  },
  "axiom_audit_passed": true
}
```
