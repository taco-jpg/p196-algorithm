{
  "schema": "p196.orbit.c2-eighth-original-exclusion.current-reproduction.v1",
  "status": "PASS",
  "execution_count": 1,
  "input_count": 7,
  "whole_output_count": 3,
  "helper": {
    "blob": "ff2bc8aad015379640c4ef1e50c984ee044fc8ef",
    "sha256": "a320273e41cfe0c6c1e43b7d436cb317ea6c9d462e55b165cfc944ec3922e791",
    "bytes": 43339
  },
  "inputs": {
    "scalar": {
      "blob": "76bd2b7e6ed1a18e1f2669c3461f645af398418f",
      "sha256": "c60559a0fe0c1ef6160ee4d3bf37ea3460eb8af5d060f1c22a5c45fab135b888",
      "bytes": 3789
    },
    "actual": {
      "blob": "824dbc7f90975760b1c62a956a522a271a78713e",
      "sha256": "55b9551703e1808318ebcb476b076647644919780f82f87a35bc5699dae1a6b2",
      "bytes": 21985
    },
    "original": {
      "blob": "5ce72a61cb337f1f6efce94dd21622921908b6df",
      "sha256": "25530a9220ea71829096d025870a6fec74818ca70412fb242b899c870f2eda89",
      "bytes": 17724
    },
    "parent_contract": {
      "blob": "c7575941e79ee84f8093e8672d9da50414ba8a44",
      "sha256": "759f77aa022a2ac5c7267d626f55eea386d34f9222b48e31f5b7d0fa1a1835a8",
      "bytes": 969939
    },
    "ancestor_contract": {
      "blob": "81ab58b13059692e89e309f432ba3da7e57951d2",
      "sha256": "d97705813f91662377a6afd924bb591f322f430c6b2ca8e2204bf7cd18702e76",
      "bytes": 1456465
    },
    "wordscalar_repair": {
      "blob": "7c4a0bce9d0bfcc085656a0f597186d3b2a8c8b1",
      "sha256": "560dabd714dd320542e7e32b71b6ef83585b41742da1c710f330a239091b6fa6",
      "bytes": 105803
    },
    "preparation_delta": {
      "blob": "3995e1a32bb8bf331832964946df415b7963fe61",
      "sha256": "6677dfb85d174ea27cd089902d81253cbc64e754b7bff56f02ad0f63675ae678",
      "bytes": 45804
    }
  },
  "outputs": [
    {
      "role": "contract",
      "exact_complete_output": true,
      "pin": {
        "blob": "9365aaec584c0b6f8ad2007e31d70686708beff1",
        "sha256": "c344ecb3944f69dee7fe9baa7a97f1fef5fdce2586489d8bbe42d17bf42100af",
        "bytes": 1079954
      }
    },
    {
      "role": "targets",
      "exact_complete_output": true,
      "pin": {
        "blob": "f7cbc5656930e5122b1b7a3bba64691e6df95dd2",
        "sha256": "959574055487e91e1e3c9a96f087f012a00e4ec15e3e5a2cc1958dc5fd62cfe8",
        "bytes": 26805
      }
    },
    {
      "role": "report",
      "exact_complete_output": true,
      "pin": {
        "blob": "6c5cfda74b85818d777cb26643fd2558b087cebd",
        "sha256": "dc5146451bcefb504667a25c6b9590c7f2768ef475addeaff7eb2198e5b4af01",
        "bytes": 79452
      }
    }
  ],
  "current_static_checks": 255,
  "old_author_or_peer_reproduction": 0,
  "operations": {
    "native": 0,
    "codec": 0,
    "inverse": 0
  },
  "scope_correction": {
    "old": "The new scalar consumes all seven upstream eighth emissions and their original bounded following reflected carries, with the existing seventh following-port disjunction.",
    "current": "The new scalar consumes all six upstream eighth emissions across seven SAME rows and their original bounded following reflected carries, with the existing seventh following-port disjunction.",
    "source_and255_checks_unchanged": true,
    "prior_unpublished_output_pins": {
      "contract": {
        "blob": "ef2e32254731f4675dea030d210956cdea6aa927",
        "sha256": "310cc13e8baa0eb5909809653b1eccf8153d791dcdc7bdeb68e26cc17caac154",
        "bytes": 1079933
      },
      "targets": {
        "blob": "d9169be53d26dbcd18e9d9df06c606c0c086a704",
        "sha256": "6f215afbdf15f080b53a2141d0d6da8162c3b788a2fc326f3b5ddbbcf51d1e09",
        "bytes": 26805
      },
      "report": {
        "blob": "bd8f3a136f8f04a730dc0a517517955a5baf3882",
        "sha256": "4234b89c5b5f890a28462383a564a9f471c6a83b369e8d73715833cee70d8775",
        "bytes": 79431
      }
    }
  }
}
