{
  "schema": "p196.older-ef-fifth-bound.author-record.v1",
  "status": "SOURCE_ONLY_UNCOMPILED",
  "modules": [
    {
      "module": "P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth",
      "source": {
        "bytes": 3015,
        "computed_git_blob": "fde5620d4503924855fb94ebdc0234cbaae345f6",
        "sha256": "d897e73422fa328b7074ffabcd03e16f363c636324d104998a9a7dfdcc04ee55",
        "git_blob": "fde5620d4503924855fb94ebdc0234cbaae345f6",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 637,
        "computed_git_blob": "dfd2c7488272993ee62f31ad350208ceba917249",
        "sha256": "3bd2cb4066355e2d3829fdedcecc3fd20ad093cebb7d45cd05e7e9b22abcd335",
        "git_blob": "dfd2c7488272993ee62f31ad350208ceba917249",
        "readback": "EXACT"
      },
      "endpoint": "growing_six_nine_seven_fourth_le_fourteen",
      "inputs": 8
    },
    {
      "module": "P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth",
      "source": {
        "bytes": 3433,
        "computed_git_blob": "c283f9c8c82cfcc066deeaf915b20910e77509fd",
        "sha256": "e733b70b3c5df2539e7480d183d13b69f1bf1e632be86d320185f3ec4af98721",
        "git_blob": "c283f9c8c82cfcc066deeaf915b20910e77509fd",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 703,
        "computed_git_blob": "304a984da736827823a80bb9be21358a7c5ba10a",
        "sha256": "fd079792b6d8c958507b843f3e76f0093bfd0db41eefa7d97606851d7488aaf6",
        "git_blob": "304a984da736827823a80bb9be21358a7c5ba10a",
        "readback": "EXACT"
      },
      "endpoint": "growing_six_nine_three_six_fifth_ge_five",
      "inputs": 9
    },
    {
      "module": "P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenFifthBound",
      "source": {
        "bytes": 6245,
        "computed_git_blob": "4137187050ed9d290603deb813ea7ab06d1e5ffd",
        "sha256": "6ab52947f5db596e96229dadfe61b8e823fa75f1b3a380dea0b031606cfef97e",
        "git_blob": "4137187050ed9d290603deb813ea7ab06d1e5ffd",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 2108,
        "computed_git_blob": "2c73606f71d0eab4ffa288f3a581e3c7c095a9f3",
        "sha256": "37f29e1265a027736fdff09691905bb6ead56d3a9abba4ca24de2e83f1d44c4c",
        "git_blob": "2c73606f71d0eab4ffa288f3a581e3c7c095a9f3",
        "readback": "EXACT"
      },
      "endpoint": "actual196_twelve_eighteen_fourth_carry_bound",
      "inputs": 13
    }
  ],
  "mathematical_statements": [
    "An admissible growing source of width>=4 with output first three coefficients[6,9,7] has output coefficient3<=14.",
    "An admissible growing source of width>=5 with output first four coefficients[6,9,3,6] has output coefficient4>=5.",
    "Under the complete unchanged13 inputs of actual196_twelve_eighteen_six_two_predecessors, retain its entire result and append epsilon+theta<=1 and(theta=1 -> epsilon=0 and10<=columnSum d L4). The canonical actual row has prefix[12,18,6+9epsilon,3+9theta]; no extra clock, width, fifth coefficient or incoming-history premise is introduced."
  ],
  "derivation": [
    "For growing[6,9,7], the existing strict interior balance at i1 supplies G1=3+9*backG1 and lowG2=backG1. At i2 the same API supplies G2=4+9*backG2. The delayed summand into output3 is(4+9*backG2+backG3)%10<=5; the ordinary digit is<=9.",
    "For growing[6,9,3,6], reuse the accepted Slice05 growing_actual_equal_balance at i2 to obtain G2=9*backG2 and lowG3=backG2. The accepted strict balance at i3 with A=0,B=6 then yields G3=6+9*backG3. Its delayed summand into output4 is(6+9*backG3+backG4)%10>=5. The other digit is nonnegative.",
    "The unchanged actual parent supplies SAME F and G canonical predecessors, widths F=L>=7 and G>=6, complete maps, F0=6,F1=9,F2=3+4epsilon,F3=1+5theta+10epsilon, lowF4=epsilon and backF4=1-theta. It is copied before destructuring and returned literally.",
    "If epsilon=theta=1, the first growing bound gives SAME F3<=14, while the retained inverse gives F3=16. The binary input bounds therefore imply epsilon+theta<=1.",
    "If theta=1, epsilon=0 and SAME F prefix becomes[6,9,3,6]. The second growing bound gives F4>=5. The retained lowF4 and backF4 are both zero; the reflected quotient equation gives(F4+backF5)/10=0. The flat emission into the original E4 therefore has valueF4%10+(F4+backF5)%10>=10. The original full F->E map transports this to columnSum d L4."
  ],
  "dependency_reuse": {
    "strict_source": "bf6ea72174ebcf444e78c7c3650fa047d792c54d",
    "equal_source": "8d8d557958d24134f4f81794039e78aa48672d59",
    "equal_module": "P196.Actual196FourteenSourceNineReturnSlice05",
    "equal_object": "280ee4e2a122eb9519a57305259d97b12520b6d4",
    "equal_admission": "Exact accepted source/object already authenticated in the legacy153 provider closure; no rebuild or proof replay performed.",
    "parent_source": "46b000650770f73baa5ebc586811d84d3540c10d",
    "parent_audit": "1c2fca02c03b9bac3d0a9945a586a3723fa6bf5a",
    "parent_packet": "fd991fac2ab14d0dc424229e31120616a24de3de",
    "parent_peer": "d2c584f55f301d3cbe2b3369a60904fd7b9dae5b",
    "parent_status": "Source-reviewed, native pending; accepted M203 reuse remains inherited, not reconstructed."
  },
  "prior_art": "Exact public growing_actual_equal_balance was found in accepted Slice05 and used directly. The unrelated historical e3f74fb0 source has failed-strict receipt91ef085d and is not imported. Searches and exact evidence are frozen in the inputs. No accepted generic inverse or balance theorem was reproved.",
  "first": {
    "bytes": 1971,
    "computed_git_blob": "63f1383fdc525ed2c16c1a4242019f9dc1bede92",
    "sha256": "a9b783108d0802e0481138fdd214b6fb1764a538b5a119beb421a18f02b0faee",
    "git_blob": "63f1383fdc525ed2c16c1a4242019f9dc1bede92",
    "readback": "EXACT"
  },
  "inputs": {
    "bytes": 390223,
    "computed_git_blob": "eb23ae2e8a3c6e4df1a6ad37df9dd4e9cb491396",
    "sha256": "3f6ad2b8ed590b4f19fe38115527b1b66e5120faea78fa371de1087ffb2af24a",
    "git_blob": "eb23ae2e8a3c6e4df1a6ad37df9dd4e9cb491396",
    "readback": "EXACT"
  },
  "intent": {
    "bytes": 802,
    "computed_git_blob": "bae4128365470d3594550cc3b66d0399646452be",
    "sha256": "202b1c8a9fecfff10fd90c706d3f341bc821382d526cb2fb7e415b4aa1a4b19f",
    "git_blob": "bae4128365470d3594550cc3b66d0399646452be",
    "readback": "EXACT"
  },
  "observer": {
    "bytes": 4685,
    "computed_git_blob": "9c8183bff04f7dfcff155dbda6b457f4f402121b",
    "sha256": "6977ccf1b6d530aa5454a09f0136e871a990dd67b1e1d3a8f9556ba1e4ac2003",
    "git_blob": "9c8183bff04f7dfcff155dbda6b457f4f402121b",
    "readback": "EXACT"
  },
  "history": "First14/14, no candidate edits or observer repairs. The previously frozen upper-bound sourcefde5620d/auditdfd2c748 remain unchanged.",
  "significance": "This supplies the stronger actual prefix obstruction needed to compare against the separate S12 bound E4 in{0,9}. That later SAME-witness composition is not asserted by this packet. Neither P196 closure nor full000 elimination is claimed.",
  "verification": {
    "native": 0,
    "parser": 0,
    "enumeration": 0,
    "accepted_provider_rebuilds": 0,
    "accepted_provider_replays": 0,
    "branch_ref_mutations": 0
  }
}
