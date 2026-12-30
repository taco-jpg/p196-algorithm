{
  "schema": "p196.orbit.c2-zero-one.current-author-reproduction.v1",
  "status": "PASS",
  "entrypoint": "helper.functions.reproduce(raw,helper)",
  "helper": {
    "blob": "bc7181cc886792004fc0cc363cbe278925a03334",
    "sha256": "9508db64740bd72029ebbda659ec4da8448cd2da74e35ea65d30b187c8484be2",
    "bytes": 45487
  },
  "complete_input_count": 8,
  "complete_output_count": 3,
  "checks": 365,
  "complete_whole_output_comparisons": [
    {
      "role": "contract",
      "expected": {
        "blob": "81ab58b13059692e89e309f432ba3da7e57951d2",
        "sha256": "d97705813f91662377a6afd924bb591f322f430c6b2ca8e2204bf7cd18702e76",
        "bytes": 1456465
      },
      "observed": {
        "blob": "81ab58b13059692e89e309f432ba3da7e57951d2",
        "sha256": "d97705813f91662377a6afd924bb591f322f430c6b2ca8e2204bf7cd18702e76",
        "bytes": 1456465
      },
      "exact_whole_output_equal": true
    },
    {
      "role": "targets",
      "expected": {
        "blob": "50dd66281f2ac7cba0c733330bcbf73406345815",
        "sha256": "eafe4ddfa49ae1691abbccfa0123ff0a4ed2e231392f935aa12ce1633c9961d5",
        "bytes": 19805
      },
      "observed": {
        "blob": "50dd66281f2ac7cba0c733330bcbf73406345815",
        "sha256": "eafe4ddfa49ae1691abbccfa0123ff0a4ed2e231392f935aa12ce1633c9961d5",
        "bytes": 19805
      },
      "exact_whole_output_equal": true
    },
    {
      "role": "report",
      "expected": {
        "blob": "92531de0ee855ff71454bddf2bb88c1556e9cfef",
        "sha256": "d4f4f517d7aa62a202510ff4dc77803aaec72c3f1d230230e586156f9c7d6076",
        "bytes": 121724
      },
      "observed": {
        "blob": "92531de0ee855ff71454bddf2bb88c1556e9cfef",
        "sha256": "d4f4f517d7aa62a202510ff4dc77803aaec72c3f1d230230e586156f9c7d6076",
        "bytes": 121724
      },
      "exact_whole_output_equal": true
    }
  ],
  "metadata_reproduction_invocations": 1,
  "old_author_reproductions": 0,
  "old_peer_reproductions": 0,
  "native_invocations": 0,
  "compiler_invocations": 0,
  "kernel_invocations": 0,
  "codec_operations": 0,
  "inverse_enumerations": 0,
  "qualification": "Complete current metadata only; no mathematical execution or independent native acceptance."
}
