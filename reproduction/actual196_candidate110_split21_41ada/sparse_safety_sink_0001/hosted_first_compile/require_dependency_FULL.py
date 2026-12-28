#!/usr/bin/env python3
"""Frozen dependency admission gate for the exact accepted current import context."""
import hashlib, json, pathlib, re
GATE_SHA = "6ecb909a682b906a275b2f435c3cc7e2d23e886f608893b3f4943ae58dca72c8"
SOURCE_BINDING_SHA = "01280fc77bbfb11e5f8d37f82dbbe0f5c50858023535aff0e0ea5ef664332b66"
SOURCE_API_SHA = "4c7cda04f913b85a388c6d959b174e6fbd3fc0d037de7938c04b3bf5fa0b40c6"
PEER_SOURCE_API_SHA = "56ac33a2da45d1f94f2634b996dd9be2fc7504fbd9d81ed49d132e7efb04bc5b"
EXPECTED_SPARSE_FIELDS = json.loads("{\"target_module\":\"P196.FoldedDFAMonitor.SparseCertificate0001\",\"target_source_bytes\":10805,\"target_source_sha256\":\"46e9d91b76947aa525186b46c7fed6618c02c915a2e4736334359723fbeeae89\",\"target_source_git_blob\":\"76b48a6d5646bb4e40a0cdb7f73f6cbc05e0f848\",\"target_object_bytes\":350888,\"target_object_sha256\":\"4e3eda1fbcaf2faa08533dd58b57a7c1e49ffdd3ad15500c704654d218088f23\",\"target_object_git_blob\":\"dff9293ec74db700fd490eebcae1e278b283b811\",\"accepted_imports\":22,\"target_closure_modules\":23,\"pending_full_dependency_modules\":[],\"context_pairs\":{\"P196.Foundations.LychrelDigitSums\":{\"source\":\"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57\",\"object\":\"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4\"},\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\":{\"source\":\"2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014\",\"object\":\"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878\"},\"P196.Agent107FoldedTransducer.Agent107TransducerPath\":{\"source\":\"9ac8ba4160445966507951b6f3d2d5b5c4bae6af12d4c87d2f6ecb8ac170614b\",\"object\":\"677d5bafd442a9d3bcec311ab38a0bd2431a7e16c6f5054b9377ef28b233560d\"},\"P196.Agent107FoldedTransducer.Agent107TransducerInput\":{\"source\":\"2f0b66f70930d2a8550bded0ff38ae0749d03e40d9a296d9ab2cc6d3a581d687\",\"object\":\"a58b2b08e7ba48f2c1a5440ec24a32060e177e64ffb94b0eb1fde539166d798b\"},\"P196.Agent107FoldedTransducer.Agent107TransducerOutput\":{\"source\":\"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26\",\"object\":\"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b\"},\"P196.Agent107FoldedTransducer.Agent107TransducerNumeric\":{\"source\":\"d5879b22288182fe96885e6bce5e8fde5f6c7a117d289beb1d94a859cfe48329\",\"object\":\"d4d99a1ff8324bfb93fd0ca5e4c74445292292039258f9e80ee5ec00dd0c2d59\"},\"P196.Agent107FoldedTransducer.Agent107TransducerTablesData\":{\"source\":\"5b8809a97a6257d4eb692b40dd49927afb7483c1f7fcd87a3fbb2dffe3762b35\",\"object\":\"1b75111632baaf905d54461ee4eae86c5a74b07abc4dfdbf373452a258ddd6c8\"},\"P196.Agent107FoldedTransducer.Agent107TransducerTablesChecks\":{\"source\":\"d613cffdb5a49607bbd14eca7ab234b689c788d34cb63f2b2f935d9d140d75b8\",\"object\":\"c8d5f160cf60546253739a018157b388179f24cc3116a2d238b13a9290afdced\"},\"P196.Agent107FoldedTransducer.Agent107TransducerTables\":{\"source\":\"75af0da972bc18cf5ae594472dc65fc9a06ff688086cfd23ea06c4af2eb82eee\",\"object\":\"8df22238e5482a52b008e62ea0aab102a8ac52feae345175138762e847daa140\"},\"P196.Agent107FoldedTransducer.Agent107TransducerReachable\":{\"source\":\"93471efae1052ca36a411cd269952aa0258182905be45894c404902b99d1851e\",\"object\":\"267c518c9c751671e5b20f58cdc9d3de2f7186274418b9663e4c6b1a30903437\"},\"P196.Agent107FoldedTransducer.Agent107TransducerGraph\":{\"source\":\"4cfd2a3a493a315292f58d7fce29e0d5441aa0079da01e3a4344e4c940bf4d27\",\"object\":\"8c05ce379ff083297e36e724a73c7ae9b9c8c9612462668fd6e204d98ac417a2\"},\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA\":{\"source\":\"ac7c5cc82fdbcafb2229ca7408b187da16cb261debe3ef1c2d22ccd4e4c3c202\",\"object\":\"ef160c59ab7ffd4ec27b5e78186189d5fef9cf4c411116d084bd78cdc316d3c9\"},\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFAAlphabet\":{\"source\":\"40abf338c6899a15215a82cf096ff67b7ee7c3c0473b35cc9c0dd540283d5d76\",\"object\":\"170bf9c0fdead31e4d72c17eb622e4eca7b5c4bb87acc25402ee6b772ab250ca\"},\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFAChecker\":{\"source\":\"10eb71f5daf9a382a4121096a40cec1d081f72af55a0c645f54c3214037ba329\",\"object\":\"37bb37df3a6f2743289c10245175018fac94f23d1ca7b4d33b2bdd24f2cfa9cd\"},\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFABoolean\":{\"source\":\"1158f425dca2930bd707369927fb677c65ccd5f7324a87184d49f98359d249d2\",\"object\":\"eee8909648885a2d8056f9675794ee553282496b69d4e128b84a6f3bba55269a\"},\"P196.Drafts.Misc.Agent104DFABadMonitor\":{\"source\":\"42b866ddf29607b9c40211ba9e1fce038423c362ff8e3ca9f8f30d2541137825\",\"object\":\"3645e318c5ad4d8ce9861aea882ec30bff82ac527ac5fdaec300c80ea09a378d\"},\"P196.FoldedDFAMonitor.Correspondence\":{\"source\":\"9394f22fd36775ecf10e2797a2454433187b3e1a0a4fb16a50cb357feccdbb3a\",\"object\":\"6cd9dbf975a7d0699ff358ef2df46a033dcdb913b4f932b697eac2e38fb002a8\"},\"P196.FoldedDFAMonitor.SafetyRows\":{\"source\":\"54cc6e5997e78842a6ec745000e390792dccd3650b9b3cfc0667b1523441906f\",\"object\":\"b48b80e6e1863197025525ad076d2fa41eeb101107c9dc678fee5a0e349ec128\"},\"P196.Drafts.Agent107DfaHornClosure.Agent107DFAHorn\":{\"source\":\"3fe22c47c9cb25573c479615bf7c79b034b5a4cbe0c49be218788f3b3ccac61a\",\"object\":\"f0b7ac514e0adc6a9329637745f1261b7cd3bb3fcdb8be3ef95a3814ebcdef9a\"},\"P196.Drafts.Agent107DfaHornClosure.Agent107DFAArithmetic\":{\"source\":\"2f73fe6bca08ea9bbdc7bf2e9d470dc91a86c8ae2a127f5ce2146fe2eb6f7799\",\"object\":\"4c5f22ba475b75feb832a2d2534b0666bbca0701a7b37911ee5a5c8329811763\"},\"P196.FoldedDFAMonitor.NativeEncodingCompleteness.BooleanAssignment\":{\"source\":\"9cb0166e368d8c06f780da53a99fbd1d03bfaa3bf5fa567928cceebbd7d9b27d\",\"object\":\"85b035bc75e8ad5300ea15ba021214566941eb198568349dfb28a0ecfede9b02\"},\"P196.FoldedDFAMonitor.Actual196Certificate\":{\"source\":\"f0c93ce68b677345495c2f287c9c6a7a17734b665d1e88314362377d58b0b645\",\"object\":\"564450498fb872a4a1e35c2b619905d73d4931448b4c54c27b34c9da370c576e\"},\"P196.FoldedDFAMonitor.SparseCertificate0001\":{\"source\":\"46e9d91b76947aa525186b46c7fed6618c02c915a2e4736334359723fbeeae89\",\"object\":\"4e3eda1fbcaf2faa08533dd58b57a7c1e49ffdd3ad15500c704654d218088f23\"}},\"current_actual196_context_FULL_commit\":\"250eb3b824ac8e8577a0c15b59d1af0d701f8845\",\"current_actual196_context_FULL_sha256\":\"8ef045bc6ab9d9c94c03d5fe7685786c3a5a012e7328d0d9df1497ece7d0f1d2\",\"compiler_returncode\":0,\"same_object_kernel_returncode\":0,\"fresh_axiom_audit_returncode\":0,\"ordered_endpoints\":[\"Agent104.DFASafety.SparseCertificate0001.sparse_horn_to_checkHorn\",\"Agent104.DFASafety.SparseCertificate0001.sparse_safety_to_checkSafetyRows\",\"Agent104.DFASafety.SparseCertificate0001.boolean_encoding_eq_alphabetDFA\",\"Agent104.DFASafety.SparseCertificate0001.sparse_certificate_to_boolean\",\"Agent104.DFASafety.SparseCertificate0001.sparse_certificate196_sound\"],\"old_import_source_compilations\":0,\"old_import_kernel_replays\":0,\"Root_FULL_accepted\":true,\"FULL_accepted\":true}")
EXPECTED_MODULE = "P196.FoldedDFAMonitor.SparseSafetySink0001"
EXPECTED_SOURCE = {"bytes":5187,"sha256":"3f690ae7880498047db060fa5165db6e6f89099ffce032043593f46a184e6025","git_blob":"5a28c86a67eb309bfe7a9c2eb135ca9df81ed964"}
EXPECTED_TARGET = {"module":"P196.FoldedDFAMonitor.Actual196Certificate","source":{"bytes":4890,"sha256":"f0c93ce68b677345495c2f287c9c6a7a17734b665d1e88314362377d58b0b645","git_blob":"ed7e4479a2eafb4cdf0f26d5e25bcbc935eb4af7"},"object":{"bytes":150552,"sha256":"564450498fb872a4a1e35c2b619905d73d4931448b4c54c27b34c9da370c576e","git_blob":"fcc7a9cb692657a261b13cb82f6f4ed30bce8b36"},"trace":{"bytes":1305,"sha256":"8d48e721c26888216bba06371dcd625eb3c5737f3fa66f40e960568510203161","git_blob":"7702adbe8688373d836484a2f099caddbfd51e9c"},"historical_target_key":"7b16903a823e0ffd58046190c46fe8642f920ef59fccc59334fc74b678adf450"}
EXPECTED_CONTEXT = [{"module":"P196.Foundations.LychrelDigitSums","source":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"object":{"bytes":13922984,"sha256":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerDefs","source":{"bytes":3209,"sha256":"2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014","git_blob":"7742b0b922e0e2de96fa9fba46253f11d211bac2"},"object":{"bytes":360240,"sha256":"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerPath","source":{"bytes":7538,"sha256":"9ac8ba4160445966507951b6f3d2d5b5c4bae6af12d4c87d2f6ecb8ac170614b","git_blob":"c7405852744dc641967344df5da46c808046bad2"},"object":{"bytes":505216,"sha256":"677d5bafd442a9d3bcec311ab38a0bd2431a7e16c6f5054b9377ef28b233560d"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerInput","source":{"bytes":6323,"sha256":"2f0b66f70930d2a8550bded0ff38ae0749d03e40d9a296d9ab2cc6d3a581d687","git_blob":"3d8a1f4a7d7b6c28a82c800b622e1dfec2bbced2"},"object":{"bytes":415656,"sha256":"a58b2b08e7ba48f2c1a5440ec24a32060e177e64ffb94b0eb1fde539166d798b"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerOutput","source":{"bytes":7671,"sha256":"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26","git_blob":"377db9fe9000bb12d373e543c10f0dbcbd52c2d7"},"object":{"bytes":749376,"sha256":"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerNumeric","source":{"bytes":3749,"sha256":"d5879b22288182fe96885e6bce5e8fde5f6c7a117d289beb1d94a859cfe48329","git_blob":"1d600f1c8a98df3133ba3043c742893eb12fffbc"},"object":{"bytes":93608,"sha256":"d4d99a1ff8324bfb93fd0ca5e4c74445292292039258f9e80ee5ec00dd0c2d59"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerTablesData","source":{"bytes":47385,"sha256":"5b8809a97a6257d4eb692b40dd49927afb7483c1f7fcd87a3fbb2dffe3762b35","git_blob":"a6a89976186fb34f7082d3cf6e5549f718216f6e"},"object":{"bytes":2103728,"sha256":"1b75111632baaf905d54461ee4eae86c5a74b07abc4dfdbf373452a258ddd6c8"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerTablesChecks","source":{"bytes":50002,"sha256":"d613cffdb5a49607bbd14eca7ab234b689c788d34cb63f2b2f935d9d140d75b8","git_blob":"f47861afdeb799f37ce11157d702b2640a9b2f52"},"object":{"bytes":540544,"sha256":"c8d5f160cf60546253739a018157b388179f24cc3116a2d238b13a9290afdced"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerTables","source":{"bytes":30132,"sha256":"75af0da972bc18cf5ae594472dc65fc9a06ff688086cfd23ea06c4af2eb82eee","git_blob":"1a3a7a8af29d4741470267f033d16af397d99d0d"},"object":{"bytes":4188240,"sha256":"8df22238e5482a52b008e62ea0aab102a8ac52feae345175138762e847daa140"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerReachable","source":{"bytes":8988,"sha256":"93471efae1052ca36a411cd269952aa0258182905be45894c404902b99d1851e","git_blob":"f0c6668333add46e607114624ee1453bb525e343"},"object":{"bytes":264288,"sha256":"267c518c9c751671e5b20f58cdc9d3de2f7186274418b9663e4c6b1a30903437"}},{"module":"P196.Agent107FoldedTransducer.Agent107TransducerGraph","source":{"bytes":9546,"sha256":"4cfd2a3a493a315292f58d7fce29e0d5441aa0079da01e3a4344e4c940bf4d27","git_blob":"dde71444fa7f541154deead4c8e3f6d2db904a24"},"object":{"bytes":305728,"sha256":"8c05ce379ff083297e36e724a73c7ae9b9c8c9612462668fd6e204d98ac417a2"}},{"module":"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA","source":{"bytes":2727,"sha256":"ac7c5cc82fdbcafb2229ca7408b187da16cb261debe3ef1c2d22ccd4e4c3c202","git_blob":"a5c788f968bbc0d3b77ac908a7276a69bf0a0727"},"object":{"bytes":107208,"sha256":"ef160c59ab7ffd4ec27b5e78186189d5fef9cf4c411116d084bd78cdc316d3c9"}},{"module":"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFAAlphabet","source":{"bytes":3592,"sha256":"40abf338c6899a15215a82cf096ff67b7ee7c3c0473b35cc9c0dd540283d5d76","git_blob":"f387b6de7c96e1e063246bf405faac7829018c2b"},"object":{"bytes":273296,"sha256":"170bf9c0fdead31e4d72c17eb622e4eca7b5c4bb87acc25402ee6b772ab250ca"}},{"module":"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFAChecker","source":{"bytes":4020,"sha256":"10eb71f5daf9a382a4121096a40cec1d081f72af55a0c645f54c3214037ba329","git_blob":"442536b309d0672ac2e5e0ba5aa52417ce0c7e01"},"object":{"bytes":178976,"sha256":"37bb37df3a6f2743289c10245175018fac94f23d1ca7b4d33b2bdd24f2cfa9cd"}},{"module":"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFABoolean","source":{"bytes":5497,"sha256":"1158f425dca2930bd707369927fb677c65ccd5f7324a87184d49f98359d249d2","git_blob":"20a7f938ca963764329075e48b6bf861a4539eda"},"object":{"bytes":164504,"sha256":"eee8909648885a2d8056f9675794ee553282496b69d4e128b84a6f3bba55269a"}},{"module":"P196.Drafts.Misc.Agent104DFABadMonitor","source":{"bytes":7564,"sha256":"42b866ddf29607b9c40211ba9e1fce038423c362ff8e3ca9f8f30d2541137825","git_blob":"6db3cfa61f342b5f31863f1f968ac10511f77e0e"},"object":{"bytes":266304,"sha256":"3645e318c5ad4d8ce9861aea882ec30bff82ac527ac5fdaec300c80ea09a378d"}},{"module":"P196.FoldedDFAMonitor.Correspondence","source":{"bytes":8857,"sha256":"9394f22fd36775ecf10e2797a2454433187b3e1a0a4fb16a50cb357feccdbb3a","git_blob":"e3f3f400b18aba415a39aa0ce33404750d29a0f1"},"object":{"bytes":525960,"sha256":"6cd9dbf975a7d0699ff358ef2df46a033dcdb913b4f932b697eac2e38fb002a8"}},{"module":"P196.FoldedDFAMonitor.SafetyRows","source":{"bytes":4507,"sha256":"54cc6e5997e78842a6ec745000e390792dccd3650b9b3cfc0667b1523441906f","git_blob":"f7c9dd3f7e7f3dd8298a6b67ac8c363a63d78d2d"},"object":{"bytes":251768,"sha256":"b48b80e6e1863197025525ad076d2fa41eeb101107c9dc678fee5a0e349ec128"}},{"module":"P196.Drafts.Agent107DfaHornClosure.Agent107DFAHorn","source":{"bytes":2337,"sha256":"3fe22c47c9cb25573c479615bf7c79b034b5a4cbe0c49be218788f3b3ccac61a","git_blob":"505fe406521281e4c2a4a173798e6143d05763f1"},"object":{"bytes":92632,"sha256":"f0b7ac514e0adc6a9329637745f1261b7cd3bb3fcdb8be3ef95a3814ebcdef9a"}},{"module":"P196.Drafts.Agent107DfaHornClosure.Agent107DFAArithmetic","source":{"bytes":1953,"sha256":"2f73fe6bca08ea9bbdc7bf2e9d470dc91a86c8ae2a127f5ce2146fe2eb6f7799","git_blob":"03e676ddcd283b7eff7faced193e09de8801cd0a"},"object":{"bytes":42216,"sha256":"4c5f22ba475b75feb832a2d2534b0666bbca0701a7b37911ee5a5c8329811763"}},{"module":"P196.FoldedDFAMonitor.NativeEncodingCompleteness.BooleanAssignment","source":{"bytes":4363,"sha256":"9cb0166e368d8c06f780da53a99fbd1d03bfaa3bf5fa567928cceebbd7d9b27d","git_blob":"a30dc9e1fb58f9a92b7213fb7b0a8aeea59d24ad"},"object":{"bytes":177256,"sha256":"85b035bc75e8ad5300ea15ba021214566941eb198568349dfb28a0ecfede9b02"}}]
EXPECTED_ENDPOINTS = ["Agent104.DFASafety.checkActual196Seed_iff","Agent104.DFASafety.checkActual196Seed_eq_slot10","Agent104.DFASafety.decimal196_of_boolean_certificate","Agent104.DFASafety.checkBooleanCertificate196_sound"]

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest()}

def read_exact(path, sha):
    need(path.is_file() and not path.is_symlink(), "Exact regular authority file")
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == sha, "Exact frozen authority digest")
    return json.loads(raw)

def pointer(value, selector):
    need(type(selector) is str and selector.startswith("/"), "Explicit JSON pointer")
    for part in selector[1:].split("/"):
        part = part.replace("~1", "/").replace("~0", "~")
        if type(value) is list:
            need(part.isdecimal(), "Canonical list selector")
            value = value[int(part)]
        else:
            need(type(value) is dict and part in value, "Existing authority selector")
            value = value[part]
    return value

def same_typed(actual, expected):
    return type(actual) is type(expected) and actual == expected

def verify(package, stage):
    package = pathlib.Path(package).resolve()
    need(stage in {"before_restoration", "before_source_installation", "before_compile",
                   "before_kernel", "before_axiom_audit", "after_stages"},
         "Declared admission-gate call site")
    gate = read_exact(package / "dependency_gate.json", GATE_SHA)
    need(gate["schema"] == "p196.sparse_safety_sink0001.first_compile.current_context_gate.v1",
         "Frozen gate schema")
    # The exact current gate binds a genuine Root FULL receipt and an empty pending list.
    # Independent operations acceptance and a separate Root reservation remain mandatory.
    need(gate["pending_full_dependency_modules"] == [] and gate["execution_ready"] is True and
         gate["status"] == "BOUND_GENUINE_ACTUAL196_CONTEXT_AND_SPARSE_FULL",
         "BLOCKED: genuine Actual196 current-context FULL and a new reviewed freeze are required")
    need(gate["required_module"] == EXPECTED_MODULE and gate["required_source"] == EXPECTED_SOURCE and
         gate["required_target"] == EXPECTED_TARGET and gate["accepted21_context"] == EXPECTED_CONTEXT and
         gate["required_import_count"] == 23 and gate["required_closure_count"] == 24,
         "Exact target, accepted21 context, and Sparse source")
    binding = gate["current_context_FULL"]
    need(type(binding) is dict and all(binding.get(k) is not None for k in
         ("commit", "tree", "path", "bytes", "git_blob", "sha256", "schema", "status",
          "required_field_bindings")), "Concrete canonical FULL locator and typed selectors")
    need(re.fullmatch("[0-9a-f]{40}", binding["commit"]) is not None and
         re.fullmatch("[0-9a-f]{40}", binding["tree"]) is not None,
         "Actual immutable acceptance publication")
    full_path = package / "reference/current_actual196_context_FULL.json"
    need(identity(full_path) == {k: binding[k] for k in ("bytes", "sha256", "git_blob")},
         "Whole canonical FULL receipt")
    full = json.loads(full_path.read_bytes())
    need(full.get("schema") == binding["schema"] and full.get("status") == binding["status"],
         "Exact genuine FULL schema/status")
    required = {
      "target_module": EXPECTED_TARGET["module"],
      "target_source_sha256": EXPECTED_TARGET["source"]["sha256"],
      "target_object_sha256": EXPECTED_TARGET["object"]["sha256"],
      "target_object_bytes": EXPECTED_TARGET["object"]["bytes"],
      "target_trace_sha256": EXPECTED_TARGET["trace"]["sha256"],
      "context_pairs": EXPECTED_CONTEXT,
      "kernel_returncode": 0,
      "fresh_axiom_audit_returncode": 0,
      "fresh_ordered_endpoints": EXPECTED_ENDPOINTS,
      "old_source_compilations": 0,
      "FULL_accepted": True
    }
    selectors = binding["required_field_bindings"]
    need(type(selectors) is dict and set(selectors) == set(required),
         "Every current-context semantic binding has one exact selector")
    for name, expected in required.items():
        need(same_typed(pointer(full, selectors[name]), expected),
             "Canonical FULL typed field: " + name)
    sparse_binding = gate["current_sparse_FULL"]
    need(type(sparse_binding) is dict and sparse_binding["commit"] == "f1a9a548cb3319e5c6a071ca57fd774472dbd3d4" and
         sparse_binding["sha256"] == "0d6b978d65a4b3e2413d5b895da9b15e54b6ee5e88b5bb2dbb8b177553363d91" and
         sparse_binding["schema"] == "p196.root.sparse_certificate0001.FULL_adoption.v1" and
         sparse_binding["status"] == "FULL_SPARSE_CERTIFICATE0001_COMPILE_SAME_OBJECT_KERNEL_AND_FIVE_AXIOMS_ACCEPTED",
         "Exact accepted Sparse FULL authority")
    sparse_path = package / "reference/accepted_sparse_FULL.json"
    need(identity(sparse_path) == {k: sparse_binding[k] for k in ("bytes", "sha256", "git_blob")},
         "Whole accepted Sparse FULL receipt")
    sparse_full = json.loads(sparse_path.read_bytes())
    need(sparse_full["schema"] == sparse_binding["schema"] and sparse_full["status"] == sparse_binding["status"],
         "Genuine Sparse FULL schema/status")
    need(gate["required_sparse_fields"] == EXPECTED_SPARSE_FIELDS and
         set(sparse_binding["required_field_bindings"]) == set(EXPECTED_SPARSE_FIELDS),
         "Complete exact Sparse dependency selectors")
    for name, expected in EXPECTED_SPARSE_FIELDS.items():
        need(same_typed(pointer(sparse_full, sparse_binding["required_field_bindings"][name]), expected),
             "Accepted Sparse FULL typed field: " + name)
    source_binding = read_exact(package / "source_API_binding.json", SOURCE_BINDING_SHA)
    source_api = read_exact(package / "reference/Root_source_API_review.json", SOURCE_API_SHA)
    for name, expected in source_binding["required_fields"].items():
        need(name in source_api and same_typed(source_api[name], expected),
             "Accepted unchanged Sparse source/API field: " + name)
    peer_api = read_exact(package / "reference/independent_source_API_review.json", PEER_SOURCE_API_SHA)
    for name, expected in source_binding["required_independent_fields"].items():
        need(name in peer_api and same_typed(peer_api[name], expected),
             "Independent current Sink source/API field: " + name)
    return {"status": "EXACT_GENUINE_CONTEXT_FULL_AND_SPARSE_SOURCE_BOUND",
            "stage": stage, "module": EXPECTED_MODULE,
            "context_FULL_commit": binding["commit"],
            "context_FULL_sha256": binding["sha256"],
            "sparse_FULL_commit": sparse_binding["commit"],
            "sparse_FULL_sha256": sparse_binding["sha256"],
            "source_sha256": EXPECTED_SOURCE["sha256"], "subject_calls": 0}
