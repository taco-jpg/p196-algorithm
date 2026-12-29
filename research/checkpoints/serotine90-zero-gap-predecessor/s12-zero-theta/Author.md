{
  "schema": "p196.s12-zero-theta.author-record.v1",
  "status": "SOURCE_ONLY_UNCOMPILED",
  "module": "P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta",
  "endpoint": "actual196_s12_fifth_zero_theta",
  "full_inputs": 12,
  "source": {
    "bytes": 26777,
    "computed_git_blob": "9315b822c3ec53af179a5742d78fd61ae0287787",
    "sha256": "74699ebb5c5c33982222370ed3fcf26bcaf8ca15d12d185398c62f4b6868586d",
    "git_blob": "9315b822c3ec53af179a5742d78fd61ae0287787",
    "readback": "EXACT"
  },
  "audit": {
    "bytes": 28725,
    "computed_git_blob": "1674822e3406e94c1d47ae82defd3a88117fe503",
    "sha256": "a923a532552c47b6342d605cb7fbc931d1863ddfb9602fa6b2502b9f13fb2205",
    "git_blob": "1674822e3406e94c1d47ae82defd3a88117fe503",
    "readback": "EXACT"
  },
  "first": {
    "bytes": 2524,
    "computed_git_blob": "61f69af2235d8a0ecdb4fc8bc2ad554fe37cec06",
    "sha256": "0539fa3baf3d50a04f188041b068b32b6900a8ce7e6d534be8ab7dfe4397c676",
    "git_blob": "61f69af2235d8a0ecdb4fc8bc2ad554fe37cec06",
    "readback": "EXACT"
  },
  "statement": "Retain the entire actual196_s12_fifth_remaining_ports result literally, append columnSum d H4!=14, and retain the SAME r,R,c,C,e,K witness with its complete prior history/RemainingS12FifthPorts before adding ZeroThetaS12FifthPorts.",
  "conditional_result": {
    "premise": "B4=14 or B4=15 or B4=16",
    "conclusions": [
      "B4=15 or B4=16",
      "9<=K",
      "R4=7,C4=3,E3=3,E4=0",
      "backE3=backE4=lowE4=lowE5=0",
      "lowR5=lowC5=backC5=0",
      "(B4=15 and backR5=0) or(B4=16 and backR5=1)"
    ],
    "index_convention": "E uses widthK. R/C ports use the common retained widthR; the original witness retains R=H,C=H. Existing complete maps and all separate width equalities are preserved."
  },
  "proof": [
    "The unchanged full12 actual parent supplies the same six witnesses and full prior maps. Its canonical E at time t-3 has K>=5. The retained forced-three-older predicate supplies E1=18,E2=6+9*carryE(K-2),E3=3+9*carryE(K-3),lowE4=carryE(K-3); the whole older-port record supplies E0=12.",
    "Admissibility of that exact canonical E gives both carry bits<=1. The new full13 E/F theorem is applied at time t-3 to those same coefficients, without adding an age premise or changing E.",
    "Under the existing B4 in{14,15,16} condition, RemainingS12FifthPorts gives E4 in{0,9}. If theta=carryE(K-3)=1, the E/F theorem gives E4>=10 on that same E, a contradiction. The bit bound therefore gives theta=0.",
    "The existing SmallGrowingFifthPorts disjunction then selects its zero branch: C4=3,E4=0,backE4=0 and the fifth quotient zero. Together with retained E3=3+9theta,lowE4=theta and lowE5=(E4+theta)/10, this yields the stated E zero ports.",
    "The existing MatchedFlatFifthPorts with C4=3 removes its B12/B14 rows and leaves exactly matched B15/B16,R4=7,backC5=0 and backR5=0/1. This is branch selection from a retained theorem, not a new enumeration or inverse reconstruction.",
    "Assuming B4=14 satisfies the existing conditional range and therefore contradicts the derived B15/B16 alternatives. Thus B4!=14 is unconditional under the unchanged full12 actual header.",
    "The entire old source and expanded audit parent remain first conjuncts. The exact old final witness clause is retained before the new conditional predicate. No original result, map, carry, canonical age or width is removed."
  ],
  "dependencies": {
    "remaining_actual": {
      "git_blob": "770c616ee67a2f824c078e8ac6bb41ac444faea1",
      "bytes": 20726,
      "sha256": "d93cc26e4b19468e94c7cd5dc1878da141ac26ecec0b54195060542a3ed724eb"
    },
    "remaining_audit": {
      "git_blob": "3d53bfb58b70ec72567850eaa772e50475f49828",
      "bytes": 23429,
      "sha256": "eed554c0e10d6ae535287bb535bf3c5b5bb0aa022332b66f6a4b3f7a30d684c0"
    },
    "remaining_peer": "e3c738dd5993370983472e8c0769fa947e3cfe9e",
    "remaining_packet": "0fe636256421454c9266da43cece018e87f80099",
    "EF_actual": {
      "bytes": 6245,
      "computed_git_blob": "4137187050ed9d290603deb813ea7ab06d1e5ffd",
      "sha256": "6ab52947f5db596e96229dadfe61b8e823fa75f1b3a380dea0b031606cfef97e",
      "git_blob": "4137187050ed9d290603deb813ea7ab06d1e5ffd",
      "readback": "EXACT"
    },
    "EF_audit": {
      "bytes": 2108,
      "computed_git_blob": "2c73606f71d0eab4ffa288f3a581e3c7c095a9f3",
      "sha256": "37f29e1265a027736fdff09691905bb6ead56d3a9abba4ca24de2e83f1d44c4c",
      "git_blob": "2c73606f71d0eab4ffa288f3a581e3c7c095a9f3",
      "readback": "EXACT"
    },
    "EF_packet": "0e9ff1bcbdc23748f911fe00737f030ae1f338bd",
    "EF_peer": "4a36586ae92845a8c6d2f24d329378d356e9e199",
    "EF_peer_index": "29dc872da44880b54e950b71f5714e9f36032473",
    "selected_scalar": {
      "git_blob": "bcb1f845059ce5c03e6a85d4bcf58ed4c2681cba",
      "bytes": 5581,
      "sha256": "241ed0e5d24d4b720450be19aacc4d5e7bd95ad00db67e99f698084924abcd2b"
    },
    "forced": {
      "git_blob": "f574e602f2f430742a693afe09e63e32680a3ccb",
      "bytes": 21316,
      "sha256": "f003761f87e72f6148da9639acda7686bd355d0c72f4cc5f5e34951f65060e9e"
    }
  },
  "history": {
    "original_first": {
      "bytes": 1966,
      "computed_git_blob": "7f6634c762d42bea7cc06fe85261d669cad948fc",
      "sha256": "e1a1d1f7936fb8ea7c0e57eb7e41f5e614d0488aa304996b6071108a0607eb9c",
      "git_blob": "7f6634c762d42bea7cc06fe85261d669cad948fc",
      "readback": "EXACT"
    },
    "original_result": "14/16. Only two whole-parent comparisons failed because the observer retained the new enclosing parenthesis and compared it with an unwrapped expected result.",
    "observer_repair": {
      "bytes": 1231,
      "computed_git_blob": "29f8b884bcd8a8b28d1d2a19c82a386b40b2436c",
      "sha256": "43c1d715922b83cc518df6157c6bc9238f1e4343efb1e75b8cdff5043de061fd",
      "git_blob": "29f8b884bcd8a8b28d1d2a19c82a386b40b2436c",
      "readback": "EXACT"
    },
    "selected_result": "16/16 after removing only whole-expression grouping in those two comparisons. Source/audit bytes unchanged.",
    "source_changed": false,
    "audit_changed": false
  },
  "inputs": {
    "bytes": 153217,
    "computed_git_blob": "bff355b9fbb666cfafdbaaa18863997a0b4ddd44",
    "sha256": "31d98db9f9a4d2ad3c7bad5d23816af1efa9d6bd7405fb6b773bdec564cd92e6",
    "git_blob": "bff355b9fbb666cfafdbaaa18863997a0b4ddd44",
    "readback": "EXACT"
  },
  "intent": {
    "bytes": 780,
    "computed_git_blob": "199b9c800b032337705785331aeb50b8a49b4a63",
    "sha256": "15b0ae4ea0716916ac2645d4c3ad6761de2bc5fe17242b711a710659f15cc25e",
    "git_blob": "199b9c800b032337705785331aeb50b8a49b4a63",
    "readback": "EXACT"
  },
  "original_observer": {
    "bytes": 4605,
    "computed_git_blob": "97acfa36e16c35e516e55dbeb6e71a3295404934",
    "sha256": "4f4fec011432df3c62eacc5863ea73e2731e7f73dd1e121b8c0070140896f2a0",
    "git_blob": "97acfa36e16c35e516e55dbeb6e71a3295404934",
    "readback": "EXACT"
  },
  "selected_observer": {
    "bytes": 4625,
    "computed_git_blob": "3445b915c49210ee386e1fbddd37edd819894c52",
    "sha256": "efc7175e1541db68864439be17164e0fd8c80ecbc61da22ecac8e5f0ccc3e97d",
    "git_blob": "3445b915c49210ee386e1fbddd37edd819894c52",
    "readback": "EXACT"
  },
  "scope": "This new source removes B14 from the existing S12 actual ancestry and determines the remaining E zero ports. Epsilon=carryE(K-2) remains binary and is not claimed zero. Root owns the later global full22 Three-to-Two composition; incoming_review owns the distinct flat F fifth inverse. No P196 closure or whole000 elimination is claimed.",
  "verification": {
    "native": 0,
    "python_parser": 0,
    "lean_parser": 0,
    "enumeration": 0,
    "provider_reproof": 0,
    "public_omega_calls": 0,
    "branch_ref_mutations": 0
  }
}
