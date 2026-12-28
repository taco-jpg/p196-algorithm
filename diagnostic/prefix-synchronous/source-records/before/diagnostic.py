#!/usr/bin/env python3
"""One fixed seventeen-target diagnostic command; zero full-gate or replay credit."""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import tempfile
import sys
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    value = importlib.util.module_from_spec(spec)
    sys.modules[name] = value
    spec.loader.exec_module(value)
    return value

C = module("cache_reader")
L = module("cache_census")
R = module("run_phase")
POLICY_IMPORT_DEPENDENCY = module("compiler_policy_transition")
P = module("prepare_runtime")
FIXED = json.loads(r'''{"actor_id":"128518157","argv":["lake","build","+P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks","+P196.Prefixes.Decimal196.ThirtyThreePrefixes.Columns6.Rank.Branch","+P196.Prefixes.Decimal196.Prefix620.FiniteListCertificate.Rows.Branch","+P196.Prefixes.Decimal196.Prefix620.Walk.ShortClosure","+P196.Prefixes.Decimal196.Prefix620.Rank.Branch","+P196.Prefixes.Decimal196.Prefixes9149And6676.WidthEightCertificate.Branch","+P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Proof.Branch","+P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Rows.Rows016","+P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Rows.Rows007","+P196.Prefixes.Decimal196.FourDigitRefinements.Columns5.Rank.Branch","+P196.Obstructions.PrefixMethods.WidthSevenCycle.PrefixesK7","+P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part04","+P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part03","+P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part02","+P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part01","+P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part00","+P196.Periodic.PeriodFour.GraphModels.OuterCatalog"],"assembly_fence":21,"build_mode":"FRESH_EMPTY_PROJECT_OUTPUT_NO_CACHE","candidate_commit":"e841d1e277503176fb0769f224fad95287cc3947","candidate_tree":"a66043bf0fa3dff71bbcfa18238d2033e459dbbe","compiler_policy":{"checker_argv_prefix":[],"competing_thread_options":"rejected-before-native","compiler_argv_prefix":["-j1"],"policy_id":"lean419-compiler-explicit-j1-v1","runtime_preparer_sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","schema_version":1,"wrapper_template_sha256":"318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"},"current_source_selection":{"bytes":11090,"sha256":"43c0506bebd32bfcf8842f85aab586b8c76f63f3ec87462d26f2f826c1e1d58c","git_blob":"32381830783c451e903b508ac55735624ff7d640"},"custody_branch":"maintenance/full521610-repaired17-diagnostic-data301-f21-f23-r1","diagnostic_qualification":"Exactly one Lake invocation with seventeen fixed explicit targets and their required local dependency closure inside the unchanged 1230-second phase. Lake's inherited dependency scheduling is not a one-child cap. Failure or timeout may leave targets unattempted; no per-module result, all-target completion, final FULL, axiom audit or replay credit is inferred from a partial stream or output census. Seven exact current proof-source identities differ from retained failed_full_sha256 values; ten remain byte-identical. The exact physical candidate now has separate independent preservation review and Root physical-only adoption. New diagnostic SOURCE/INPUT/authority, actual tests and execution remain pending; physical adoption grants no native or replay credit.","expected_parent":"097bb0e423f5953695a12f04690f7c3502c62a00","fresh_build_policy":{"build_directory":"build","external_packages":0,"fallback":false,"forbidden_metadata":["kernel-replay-ok.json","p196-runtime-binding.json","p196-final-source-cache.json"],"full_runtime_or_replay_credit":false,"initial_directories":[".","build"],"initial_files":0,"max_directories":65536,"max_file_bytes":2147483648,"max_files":65536,"max_path_bytes":4096,"max_total_bytes":68719476736,"old_project_artifacts_allowed":false,"output_root":"lean/.lake","project_compiled_suffixes":[".olean",".ilean"],"restore":false,"save":false},"full_native_acceptance":false,"git_source_read":{"cause_of_predecessor_failure":"OBSERVED_R2_STATUS_RC128_THREADED_LSTAT_ERROR; UNDERLYING_OS_CAUSE_UNDETERMINED","combined_complete_stream_bytes":262144,"kill_wait_seconds":5,"packed_limit_bytes":67108864,"packed_window_bytes":16777216,"per_command_seconds":30,"phase_stream_prefix":"P196_DIAGNOSTIC_GIT_V1 ","preload_index":false},"historical_complete_sources":{"bytes":847193,"git_blob":"b82e96ac81674aea79581b298b031e244aeca97e","sha256":"6cfc88e6849eae45a804e7b2c8efee3a69f77c0d5c8e7ceb20f5aee47f651ba7"},"historical_selected_subjects":{"bytes":7231,"git_blob":"b2ce11a2cd88706a5c70061fd512d2ef89101991","sha256":"b543d6008cf44d460dcdcb175e1b481a0d4feabd4ecc3f58208bbb471c9ba5ba"},"inherited_replay_credit":0,"lean_commit":"6caaee842e9495688c1567e78c0e68dbb96942aa","max_attempt":1,"max_project_commands":1,"native_lean":{"bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"},"no_cache_save":true,"no_clean":true,"no_force_rebuild":true,"official_replays":0,"phase":"diagnostic-repaired-seven-of-seventeen","phase_runner":{"bytes":15646,"git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4","sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429"},"phase_timeout_seconds":1230,"pinned_diagnostic_analysis":{"bytes":50071,"git_blob":"00bc47ab0f5b3418cc1b3b6d7f12d0c52caa3259","sha256":"78df8d5c77c2eb99f68d9e1afe84df6a90925a44570d73025526acdd8702b95f"},"preparer":{"bytes":22094,"git_blob":"2e73a5e2d6cdee3783c27d627eae41cb9ade67d7","sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087"},"previous_seventeen_failure":{"DATA_commit":"d4f7b6b1aa4192b2aca40c9f1410a2ea211928c2","DATA_tree":"efc309ae782107e8f62749ddfe0c584adadb78bf","attempt":1,"compiler_stream":{"bytes":56031,"git_blob":"fd6fd79eb06e0a846403a6d2a09f54896a19fd88","sha256":"5d50fb95be38215618bfe351d306501bf5f791dd4593882be948d1ba58da6fb1"},"controller":"097bb0e423f5953695a12f04690f7c3502c62a00","independent_DATA_review":{"bytes":10931,"git_blob":"2386c4a1109062d986f2a9d16a44206701c60765","sha256":"48e19383a51dc54718a640d0d89763fb7f54e05154649811e9a4d5a64bda36cd"},"original_budget":"LOG1/ZIP0 CLOSED","phase":{"bytes":3061,"git_blob":"4227dc344e03c38e2f363f1bd6265d0d79682ea5","sha256":"7540fa096078c9bd8de7352cead58df0b8c93500297fdce43d0fded6dbfa6120"},"run_id":52249619891,"source_packet":{"bytes":2660942,"git_blob":"5fa1b5be00f4a4250dcc9c5e092abb15d2123cbf","sha256":"30a08ab24b3e0584c51182972f3f09bb5ba6b21a91f0a2f7ea781e778a034233"}},"project_configuration":{"lean/lake-manifest.json":{"bytes":110,"git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e","sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331"},"lean/lakefile.toml":{"bytes":105,"git_blob":"c042d94099d3a864983ba27e588b25363f244414","sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647"},"lean/lean-toolchain":{"bytes":25,"git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74","sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea"}},"ref":"refs/heads/maintenance/subject-migration-final-b1e-j1-f16-20261226-r1","repository":"taco-jpg/p196-algorithm","retained_compiler_native":{"bytes":8880,"mode":"0o755","path":"/home/runner/work/_temp/p196-final-elan/toolchains/leanprover--lean4---v4.19.0/bin/lean.p196-native-v419","sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"},"retained_compiler_wrapper":{"bytes":2066,"mode":"0o755","path":"/home/runner/work/_temp/p196-final-elan/toolchains/leanprover--lean4---v4.19.0/bin/lean","sha256":"433d77a406ac94efe0b0f69709ab4cdc9b0f3878783947abc45b80cd3b8643c2"},"root_agent":301,"runtime_scope":"Byte-exact prepare_runtime.py supplies only compiler_policy() and install_lean_wrapper(). Full prepare(), full-attempt policy preflight, checker setup, bind_replay_cache() and official replay are not invoked. Installed Lean and wrapper identities must be checked before the sole project command.","schema":"p196.full521610.repaired17-diagnostic.target.v1","scope":"EXACT_17_TARGETS_SEVEN_REPAIRS_FRESH_BUILD_DIAGNOSTIC_COMPILE_ONLY","target_count":17,"target_source_bytes":11486230,"target_source_max_bytes":6773869,"targets":[{"failed_full_sha256":"4e2a5f6f8bb239f2fd7de2e02c86397bf8010a6a00d0a2234cc90b43f31bb088","identity":{"bytes":1415330,"git_blob":"47e39a5db88f82bfc6c12608f42b6d38be65a646","sha256":"00f95a3dd4eeeb2764398e6a28c40c5e4db7c549dd8060205d01698f2843d166"},"mode":"100644","module":"P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks","path":"lean/P196/Automata/FoldedTransducer/ExactGraph/TransducerTablesChecks.lean","repaired_after_observed_oom":true},{"failed_full_sha256":"ecc9abab2aa524c8ca96201df1ef0594ab51f2823c5d33dfcb97bf1ebb84590c","identity":{"bytes":1314662,"git_blob":"5cf40b1a3d1088ceab994a9f124c5767e79a27b3","sha256":"7e37fb230e7105167c22c2fbe666443926b68d3d4a7a62f844b7a14c6cd83afe"},"mode":"100644","module":"P196.Prefixes.Decimal196.ThirtyThreePrefixes.Columns6.Rank.Branch","path":"lean/P196/Prefixes/Decimal196/ThirtyThreePrefixes/Columns6/Rank/Branch.lean","repaired_after_observed_oom":true},{"failed_full_sha256":"6149c2039b81b25ced785c809ff7be41a296f2802e2294971d1fe82bf5f7d421","identity":{"bytes":327841,"git_blob":"f7156bbad4e12ea485e8f665f6e0fa70ce5990f1","sha256":"287c5eecc6601030dbb3d2d22dada6e6fd14621af9417b98f58eecaf29aa3e33"},"mode":"100644","module":"P196.Prefixes.Decimal196.Prefix620.FiniteListCertificate.Rows.Branch","path":"lean/P196/Prefixes/Decimal196/Prefix620/FiniteListCertificate/Rows/Branch.lean","repaired_after_observed_oom":true},{"failed_full_sha256":"fc958e67bf49c505599b8694c1b75f248df1935e30009f3027699542ec55a300","identity":{"bytes":403232,"git_blob":"0edbe7486dbcd95233741bd5335070b6565c94cc","sha256":"31750958ce4223f33ae885be20837ea1d8ba86584be17c5dbae2b8c64092f1f6"},"mode":"100644","module":"P196.Prefixes.Decimal196.Prefix620.Walk.ShortClosure","path":"lean/P196/Prefixes/Decimal196/Prefix620/Walk/ShortClosure.lean","repaired_after_observed_oom":true},{"failed_full_sha256":"53ea6f7cbf48bc68967252420efeb23cbe7ce45d7e3895d82df358d9f1aaf2c0","identity":{"bytes":327577,"git_blob":"795d48bd24e54480ce090a0565e1c6dd51db1752","sha256":"e711f664b2c78a705ae354a412699a056e7a5b013c19898dfdfe6b76fc71b4a2"},"mode":"100644","module":"P196.Prefixes.Decimal196.Prefix620.Rank.Branch","path":"lean/P196/Prefixes/Decimal196/Prefix620/Rank/Branch.lean","repaired_after_observed_oom":true},{"failed_full_sha256":"abb30506a95c494ef6c3fec2747786061b87960869e34605c9b16610c652a539","identity":{"bytes":318905,"git_blob":"e1178610f61a987947a191e007cdca402169bc34","sha256":"32a35bed6acd6fd7d6703a7b3ce7b6c6aa9b7e6c76fb2b5d7dfcf174ca80164b"},"mode":"100644","module":"P196.Prefixes.Decimal196.Prefixes9149And6676.WidthEightCertificate.Branch","path":"lean/P196/Prefixes/Decimal196/Prefixes9149And6676/WidthEightCertificate/Branch.lean","repaired_after_observed_oom":true},{"failed_full_sha256":"a94b01e05d013633e83d3d2dfae5f104428fe9e2fe61d2c80aa865d9c43fcc3c","identity":{"bytes":166163,"git_blob":"4e5643eebd43e5d3708d5860af7fefb5b1e2af7d","sha256":"a94b01e05d013633e83d3d2dfae5f104428fe9e2fe61d2c80aa865d9c43fcc3c"},"mode":"100644","module":"P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Proof.Branch","path":"lean/P196/Prefixes/Decimal196/FourDigitRankCertificates/Width6/Proof/Branch.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"ceb50c09c11da4bce0a275c3ddebfa07beabf1f85f26930f82035f195380e4fb","identity":{"bytes":7702,"git_blob":"fda8f2b2304a2ed7166b7efec6aeb5b7abdb304e","sha256":"ceb50c09c11da4bce0a275c3ddebfa07beabf1f85f26930f82035f195380e4fb"},"mode":"100644","module":"P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Rows.Rows016","path":"lean/P196/Prefixes/Decimal196/FourDigitRankCertificates/Width6/Rows/Rows016.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"f52f94bce7296fd0878be5ea90b281f3d94b76ae4911c7a02c8e61532d7d16a3","identity":{"bytes":6773869,"git_blob":"7ecf84d66fe2938bfb618bc680e3b6f0f5fddaac","sha256":"c850c0f5e3ea65a9c637d0494b37fdc2c5d9a611ca8d18a650f7e08b4a4b0acd"},"mode":"100644","module":"P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Rows.Rows007","path":"lean/P196/Prefixes/Decimal196/FourDigitRankCertificates/Width6/Rows/Rows007.lean","repaired_after_observed_oom":true},{"failed_full_sha256":"d8e54e990e5b2c753a2f27347d7e41e2345ec1ca94a2866d4b6ac740f0820d4d","identity":{"bytes":20662,"git_blob":"a4a41b423c7ddfb6906fe89ea7f9e7abbaafbcfc","sha256":"d8e54e990e5b2c753a2f27347d7e41e2345ec1ca94a2866d4b6ac740f0820d4d"},"mode":"100644","module":"P196.Prefixes.Decimal196.FourDigitRefinements.Columns5.Rank.Branch","path":"lean/P196/Prefixes/Decimal196/FourDigitRefinements/Columns5/Rank/Branch.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"215aa03e41441d5b0494053c462301627760d44b0698b05e518f00f7d5c24569","identity":{"bytes":57132,"git_blob":"6dd410834ad3abeb87af6c0fc7cf5eba7f17aa81","sha256":"215aa03e41441d5b0494053c462301627760d44b0698b05e518f00f7d5c24569"},"mode":"100644","module":"P196.Obstructions.PrefixMethods.WidthSevenCycle.PrefixesK7","path":"lean/P196/Obstructions/PrefixMethods/WidthSevenCycle/PrefixesK7.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"91f170b0b036ca3a66fd81a5b9915f2542f9dc89d2cf1d86ec181e2545588397","identity":{"bytes":43147,"git_blob":"72f46b06d88a77c360705d255d7528b0b7facdf6","sha256":"91f170b0b036ca3a66fd81a5b9915f2542f9dc89d2cf1d86ec181e2545588397"},"mode":"100644","module":"P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part04","path":"lean/P196/Obstructions/PrefixMethods/DelayBounds/AttainingWitnesses/Part04.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"38049548eb6df3000f82fb3977e5be224a0d9d4bce820de7fb3ed502e4edfabf","identity":{"bytes":43596,"git_blob":"cb39500518df4a5259684ac88fe1721af7327088","sha256":"38049548eb6df3000f82fb3977e5be224a0d9d4bce820de7fb3ed502e4edfabf"},"mode":"100644","module":"P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part03","path":"lean/P196/Obstructions/PrefixMethods/DelayBounds/AttainingWitnesses/Part03.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"d31a767ee59a196b8ce6986fa132511f114da0470073274a14960045ccff6716","identity":{"bytes":43853,"git_blob":"618c81de30bd14a04f9b57e275566e7a1718e35f","sha256":"d31a767ee59a196b8ce6986fa132511f114da0470073274a14960045ccff6716"},"mode":"100644","module":"P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part02","path":"lean/P196/Obstructions/PrefixMethods/DelayBounds/AttainingWitnesses/Part02.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"877f7072315c68a4c28d68c81e1cdc14d5af03a547497056d440ed6420798238","identity":{"bytes":44436,"git_blob":"9f50d9a8b96ea6584afd4c41348e10d3dbc672c0","sha256":"877f7072315c68a4c28d68c81e1cdc14d5af03a547497056d440ed6420798238"},"mode":"100644","module":"P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part01","path":"lean/P196/Obstructions/PrefixMethods/DelayBounds/AttainingWitnesses/Part01.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"7a1d0e704143497ed6c5e73d483055659446e8c10be23c991a220cd79c619c90","identity":{"bytes":46247,"git_blob":"76bae4c92b59af63d17fc51262400101420aa85d","sha256":"7a1d0e704143497ed6c5e73d483055659446e8c10be23c991a220cd79c619c90"},"mode":"100644","module":"P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part00","path":"lean/P196/Obstructions/PrefixMethods/DelayBounds/AttainingWitnesses/Part00.lean","repaired_after_observed_oom":false},{"failed_full_sha256":"becba53c109f3c9d1cd1387e1099accf5ff672a0698cc8415e970cc1e07a6d10","identity":{"bytes":131876,"git_blob":"2316b70d7db8e16799017b6687a996bafe2eea95","sha256":"becba53c109f3c9d1cd1387e1099accf5ff672a0698cc8415e970cc1e07a6d10"},"mode":"100644","module":"P196.Periodic.PeriodFour.GraphModels.OuterCatalog","path":"lean/P196/Periodic/PeriodFour/GraphModels/OuterCatalog.lean","repaired_after_observed_oom":false}],"toolchain":"leanprover/lean4:v4.19.0","transport_fence":23}''')
TARGET_PIN = {"bytes":18214,"sha256":"e60956a761ec0b4eb0ebd12173adaa8eccd2308cd69d1dfcab64db159ca80333","git_blob":"0712959163d052bdbbd77e6500cc706cf789aca0"}

SCHEMA = "p196.full521610.repaired17-diagnostic"
CONTROL_NAME = ".full521610-repaired17-diagnostic"
OUTPUT_NAME = "p196-full521610-repaired17-diagnostic"
SMALL_LIMIT = 262144
SELECTED_SOURCE_LIMIT = 6773869
SELECTED_SOURCE_BYTES = 11486230
HISTORICAL_FAILED_FULL_SHA256 = {"P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks":"4e2a5f6f8bb239f2fd7de2e02c86397bf8010a6a00d0a2234cc90b43f31bb088","P196.Prefixes.Decimal196.ThirtyThreePrefixes.Columns6.Rank.Branch":"ecc9abab2aa524c8ca96201df1ef0594ab51f2823c5d33dfcb97bf1ebb84590c","P196.Prefixes.Decimal196.Prefix620.FiniteListCertificate.Rows.Branch":"6149c2039b81b25ced785c809ff7be41a296f2802e2294971d1fe82bf5f7d421","P196.Prefixes.Decimal196.Prefix620.Walk.ShortClosure":"fc958e67bf49c505599b8694c1b75f248df1935e30009f3027699542ec55a300","P196.Prefixes.Decimal196.Prefix620.Rank.Branch":"53ea6f7cbf48bc68967252420efeb23cbe7ce45d7e3895d82df358d9f1aaf2c0","P196.Prefixes.Decimal196.Prefixes9149And6676.WidthEightCertificate.Branch":"abb30506a95c494ef6c3fec2747786061b87960869e34605c9b16610c652a539","P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Proof.Branch":"a94b01e05d013633e83d3d2dfae5f104428fe9e2fe61d2c80aa865d9c43fcc3c","P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Rows.Rows016":"ceb50c09c11da4bce0a275c3ddebfa07beabf1f85f26930f82035f195380e4fb","P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Rows.Rows007":"f52f94bce7296fd0878be5ea90b281f3d94b76ae4911c7a02c8e61532d7d16a3","P196.Prefixes.Decimal196.FourDigitRefinements.Columns5.Rank.Branch":"d8e54e990e5b2c753a2f27347d7e41e2345ec1ca94a2866d4b6ac740f0820d4d","P196.Obstructions.PrefixMethods.WidthSevenCycle.PrefixesK7":"215aa03e41441d5b0494053c462301627760d44b0698b05e518f00f7d5c24569","P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part04":"91f170b0b036ca3a66fd81a5b9915f2542f9dc89d2cf1d86ec181e2545588397","P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part03":"38049548eb6df3000f82fb3977e5be224a0d9d4bce820de7fb3ed502e4edfabf","P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part02":"d31a767ee59a196b8ce6986fa132511f114da0470073274a14960045ccff6716","P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part01":"877f7072315c68a4c28d68c81e1cdc14d5af03a547497056d440ed6420798238","P196.Obstructions.PrefixMethods.DelayBounds.AttainingWitnesses.Part00":"7a1d0e704143497ed6c5e73d483055659446e8c10be23c991a220cd79c619c90","P196.Periodic.PeriodFour.GraphModels.OuterCatalog":"becba53c109f3c9d1cd1387e1099accf5ff672a0698cc8415e970cc1e07a6d10"}
REPAIRED_MODULES = frozenset(["P196.Automata.FoldedTransducer.ExactGraph.TransducerTablesChecks","P196.Prefixes.Decimal196.ThirtyThreePrefixes.Columns6.Rank.Branch","P196.Prefixes.Decimal196.Prefix620.FiniteListCertificate.Rows.Branch","P196.Prefixes.Decimal196.Prefix620.Walk.ShortClosure","P196.Prefixes.Decimal196.Prefix620.Rank.Branch","P196.Prefixes.Decimal196.Prefixes9149And6676.WidthEightCertificate.Branch","P196.Prefixes.Decimal196.FourDigitRankCertificates.Width6.Rows.Rows007"])
FILE_LIMIT = 16777216
JSON_LIMIT = 25165824
TEST_COUNT = 12
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
SOURCE_FILES = {"diagnostic.py", "test_diagnostic.py", "cache_reader.py", "cache_census.py",
                "run_phase.py", "prepare_runtime.py", "compiler_policy_transition.py",
                "diagnostic-target.json"}
PIN_FIELDS = ("source", "input", "authority", "lease", "lease_original",
              "transport_lease", "transport_lease_original")
ALIASES = {"require": C.require, "identity": C.identity, "canonical": C.canonical,
           "now_text": C.now_text, "remaining": C.remaining, "parse_json": C.parse_json,
           "write_new": C.write_new, "append_journal": C.append_journal,
           "NoRedirect": C.NoRedirect}
globals().update(ALIASES)

def valid_pin(value):
    return (type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 <= value["bytes"] <= FILE_LIMIT
            and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]))

def fixed_subject(manifest, source):
    return {"source_manifest": manifest, "source_approval": source, "target": TARGET_PIN,
            "scope": FIXED["scope"], "target_count": FIXED["target_count"],
            "repository": FIXED["repository"], "ref": FIXED["ref"],
            "candidate_commit": FIXED["candidate_commit"], "candidate_tree": FIXED["candidate_tree"],
            "build_mode": FIXED["build_mode"], "fresh_build_policy": FIXED["fresh_build_policy"],
            "project_configuration": FIXED["project_configuration"],
            "argv": FIXED["argv"], "phase_timeout_seconds": 1230,
            "custody_branch": FIXED["custody_branch"], "expected_parent": FIXED["expected_parent"],
            "official_replays": 0, "full_native_acceptance": False}



def context(env, event, parent):
    require(parent == FIXED["expected_parent"], "exact diagnostic predecessor")
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_EVENT_NAME") == "push", "Actions push required")
    require(env.get("GITHUB_REPOSITORY") == FIXED["repository"] and env.get("GITHUB_REF") == FIXED["ref"], "exact same ref")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1" and env.get("GITHUB_ACTOR_ID") == FIXED["actor_id"], "one attempt and actual actor")
    require(re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")) is not None, "actual run id")
    require(re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None and env["GITHUB_SHA"] != parent, "new controller")
    require(event.get("ref") == FIXED["ref"] and event.get("before") == parent and event.get("after") == env["GITHUB_SHA"],
            "actual fixed diagnostic predecessor transition")
    require(event.get("created") is False and event.get("deleted") is False and event.get("forced") is False,
            "existing-ref nonforce transition")
    return {k: env[k] for k in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}

def approvals(docs, pins, manifest, timestamp):
    source, approved, authority = (docs[n] for n in ("source", "input", "authority"))
    require(source.get("schema") == SCHEMA + ".source-approval.v1"
            and source.get("status") == "APPROVED_SOURCE_ONLY" and source.get("issuer_agent") == 301
            and source.get("actual_complete_source_read") is True
            and source.get("subject") == {"source_manifest": manifest, "scope": FIXED["scope"]}, "genuine current SOURCE")
    subject = fixed_subject(manifest, pins["source"])
    require(approved.get("schema") == SCHEMA + ".input-approval.v1"
            and approved.get("status") == "APPROVED_EXACT_17_TARGET_DIAGNOSTIC_INPUT"
            and approved.get("issuer_agent") == 301 and approved.get("subject") == subject
            and approved.get("safe_to_publish_complete_diagnostic_data") is True, "exact diagnostic INPUT")
    require(authority.get("schema") == SCHEMA + ".authority.v1"
            and authority.get("status") == "AUTHORIZED_SINGLE_DIAGNOSTIC_ATTEMPT"
            and authority.get("issuer_agent") == 301 and authority.get("assembly_fence") == 21
            and authority.get("transport_fence") == 23 and authority.get("subject") == subject
            and authority.get("max_runs") == 1 and authority.get("max_attempt") == 1
            and authority.get("max_project_commands") == 1, "finite diagnostic authority")
    require(authority.get("source_approval") == pins["source"] and authority.get("input_approval") == pins["input"],
            "actual authority approvals")
    issued, expires = C.instant(authority["issued_at"]), C.instant(authority["expires_at"])
    require(0 < expires - issued <= 7200 and issued <= timestamp < expires, "finite current authority time")
    for name, original, fence, schema, task in (
            ("lease", "lease_original", 21, "p196.root.assembly-lease-evidence.v1", "assembly_task"),
            ("transport_lease", "transport_lease_original", 23, "p196.root.transport-lease-evidence.v1", "transport_task")):
        lease = docs[name]
        require(lease.get("schema") == schema and lease.get("agent_id") == 301 and lease.get("fence") == fence
                and lease.get("task") == authority.get(task) and lease.get("original_evidence") == pins[original],
                "genuine current lease " + name)
        require(authority.get(name) == pins[name] and authority.get(original) == pins[original], "authority lease pins")
        require(C.instant(lease["observed_at"]) <= issued < C.instant(lease["expires_at"]), "lease valid when authority issued")
    return subject, authority

def paths():
    workspace = C.no_symlink_path(Path(os.environ["GITHUB_WORKSPACE"]))
    temp = C.no_symlink_path(Path(os.environ["RUNNER_TEMP"]))
    control, evidence = workspace / CONTROL_NAME, temp / OUTPUT_NAME
    require(control.is_dir() and evidence.is_dir(), "fixed control and evidence directories")
    return control, evidence, workspace / "repository"

def target_binding(control, manifest):
    raw = C.read_file(control / "diagnostic-target.json", SMALL_LIMIT)
    actual = identity(raw)
    require(actual == TARGET_PIN == manifest["files"]["diagnostic-target.json"],
            "fixed diagnostic target bytes, embedded pin and manifest")
    require(parse_json(raw) == FIXED, "fixed target value")
    targets = FIXED["targets"]
    require(type(targets) is list and len(targets) == FIXED["target_count"] == 17
            and len({row["module"] for row in targets}) == 17
            and len({row["path"] for row in targets}) == 17,
            "exact seventeen distinct diagnostic targets")
    require(FIXED["argv"] == ["lake", "build"] + ["+" + row["module"] for row in targets],
            "one exact ordered seventeen-target Lake command")
    require(set(row["module"] for row in targets) == set(HISTORICAL_FAILED_FULL_SHA256)
            and len(REPAIRED_MODULES) == 7 and REPAIRED_MODULES <= set(HISTORICAL_FAILED_FULL_SHA256),
            "exact retained seventeen modules and seven observed-repair subjects")
    require(0 < SELECTED_SOURCE_LIMIT <= FILE_LIMIT
            and FIXED["target_source_max_bytes"] == SELECTED_SOURCE_LIMIT,
            "fixed selected-source capacity below existing file limit")
    for row in targets:
        historical = HISTORICAL_FAILED_FULL_SHA256[row["module"]]
        repaired = row["module"] in REPAIRED_MODULES
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", row["module"]) is not None
                and row["path"] == "lean/" + row["module"].replace(".", "/") + ".lean"
                and row["mode"] == "100644" and valid_pin(row["identity"])
                and 0 < row["identity"]["bytes"] <= SELECTED_SOURCE_LIMIT
                and row["failed_full_sha256"] == historical
                and row["repaired_after_observed_oom"] is repaired
                and ((row["identity"]["sha256"] != historical) if repaired
                     else (row["identity"]["sha256"] == historical)),
                "exact current tuple and unchanged historical failed-FULL digest")
    require(max(row["identity"]["bytes"] for row in targets) == SELECTED_SOURCE_LIMIT
            and sum(row["identity"]["bytes"] for row in targets)
                == FIXED["target_source_bytes"] == SELECTED_SOURCE_BYTES,
            "exact selected source maximum and aggregate byte count")
    return actual

def controls(control, evidence):
    mp = parse_json(os.environ["P196_SOURCE_MANIFEST"].encode("ascii"))
    bp = parse_json(os.environ["P196_BINDING"].encode("ascii"))
    mr, br = C.read_file(control / "source-manifest.json", SMALL_LIMIT), C.read_file(control / "binding.json", SMALL_LIMIT)
    C.exact_identity(mr, mp); C.exact_identity(br, bp)
    manifest, binding = parse_json(mr), parse_json(br)
    require(manifest.get("schema") == SCHEMA + ".source-manifest.v1" and set(manifest["files"]) == SOURCE_FILES, "exact diagnostic source set")
    for name, pin in manifest["files"].items():
        C.exact_identity(C.read_file(control / name, SMALL_LIMIT), pin)
    target_binding(control, manifest)
    require(binding.get("schema") == SCHEMA + ".binding.v1" and binding.get("source_manifest") == mp
            and set(binding) == {"schema", "source_manifest", *PIN_FIELDS}, "exact control binding")
    pins = {n: binding[n] for n in PIN_FIELDS}
    docs = {}
    for name, pin in pins.items():
        require(valid_pin(pin) and pin["bytes"] <= SMALL_LIMIT, "bounded genuine control pin")
        raw = C.read_file(control / (name + ".json"), SMALL_LIMIT)
        C.exact_identity(raw, pin); docs[name] = parse_json(raw)
    fresh_subject, authority = approvals(docs, pins, mp, time.time())
    event = parse_json(C.read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576))
    actual_context = context(os.environ, event, FIXED["expected_parent"])
    return {"schema": SCHEMA + ".controls.v1", "source_manifest": mp, "binding": bp,
            "context": actual_context, "build_mode": FIXED["build_mode"], "authority": pins["authority"],
            "authority_expires_at": authority["expires_at"], "subject": docs["input"]["subject"],
            "official_replays": 0, "full_native_acceptance": False}

def tests_passed(root):
    body = C.read_file(root / "tests.json", SMALL_LIMIT)
    value = parse_json(body)
    require(value.get("schema") == SCHEMA + ".tests.v1" and value.get("tests_run") == TEST_COUNT
            and value.get("successful") is True and value.get("failures") == 0 and value.get("errors") == 0
            and value.get("skipped") == 0 and value.get("expected_failures") == 0
            and value.get("unexpected_successes") == 0 and value.get("forbidden_attempts") == [],
            "actual diagnostic boundary tests required")
    exit_value = parse_json(C.read_file(root / "test-exit.json", SMALL_LIMIT))
    require(exit_value.get("returncode") == 0 and exit_value.get("syntax_returncode") == 0, "actual syntax/test exits")
    expected = {n: identity(C.read_file(HERE / n, SMALL_LIMIT)) for n in ("diagnostic.py", "test_diagnostic.py")}
    require(value.get("tested_sources") == expected, "exact tested diagnostic source")
    return identity(body)

def git(repo, args):
    require(args in (["rev-parse", "HEAD"], ["rev-parse", "HEAD^{tree}"],
                     ["status", "--porcelain=v1", "--untracked-files=all"]), "fixed read-only Git argv")
    argv = ["git", "-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m",
            "-c", "core.preloadIndex=false", "-C", str(repo), *args]
    prefix = "P196_DIAGNOSTIC_GIT_V1 "
    started = time.monotonic()
    record = {"schema": SCHEMA + ".git-command.v1", "argv": argv, "cwd": os.getcwd(),
              "timeout_seconds": 30, "kill_wait_seconds": 5, "returncode": None,
              "timed_out": False, "error": None, "cleanup_error": None,
              "complete": False, "stdout": None, "stderr": None}
    print(prefix + canonical({"event": "BEGIN", "argv": argv, "timeout_seconds": 30,
                              "combined_stream_limit": SMALL_LIMIT}).decode("ascii").rstrip("\n"), flush=True)
    process = None
    cleanup_started = False
    stdout = b""
    # Existing RLIMIT_FSIZE remains in force; file-backed capture avoids pipe-buffer growth.
    with tempfile.TemporaryFile() as out_file, tempfile.TemporaryFile() as err_file:
        try:
            process = subprocess.Popen(argv, stdout=out_file, stderr=err_file)
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                record["timed_out"] = True
                cleanup_started = True
                process.kill()
                process.wait(timeout=5)
        except BaseException as exc:
            record["error"] = C.receipt_error(exc)
            if process is not None and not cleanup_started:
                try:
                    if process.poll() is None:
                        cleanup_started = True
                        process.kill()
                        process.wait(timeout=5)
                except BaseException as cleanup:
                    record["cleanup_error"] = C.receipt_error(cleanup)
        finally:
            if process is not None:
                record["returncode"] = process.poll()
            available = SMALL_LIMIT
            for name, stream in (("stdout", out_file), ("stderr", err_file)):
                stream.flush()
                size = os.fstat(stream.fileno()).st_size
                stream.seek(0)
                body = stream.read(min(size, available))
                available -= len(body)
                record[name] = {"file_bytes": size, "retained_identity": identity(body),
                                "complete": len(body) == size,
                                "encoding": "base64", "body": base64.b64encode(body).decode("ascii")}
                if name == "stdout":
                    stdout = body
            record["complete"] = (record["returncode"] is not None
                                  and record["stdout"]["complete"] and record["stderr"]["complete"])
            record["elapsed_seconds"] = time.monotonic() - started
            print(prefix + canonical({"event": "RESULT", **record}).decode("ascii").rstrip("\n"), flush=True)
    require(record["error"] is None and record["cleanup_error"] is None, "Git process/capture failed; exact receipt emitted")
    require(record["complete"], "Git output incomplete or exceeds fixed combined bound; exact prefixes emitted")
    require(not record["timed_out"] and record["returncode"] == 0, "fixed Git source check failed; exact streams emitted")
    return stdout

def source_state(repo):
    require(git(repo, ["rev-parse", "HEAD"]).decode().strip() == FIXED["candidate_commit"], "exact candidate commit")
    require(git(repo, ["rev-parse", "HEAD^{tree}"]).decode().strip() == FIXED["candidate_tree"], "exact candidate tree")
    require(not git(repo, ["status", "--porcelain=v1", "--untracked-files=all"]), "unchanged tracked checkout")
    targets = []
    for row in FIXED["targets"]:
        raw = C.read_file(repo / row["path"], row["identity"]["bytes"])
        C.exact_identity(raw, row["identity"])
        targets.append({"module": row["module"], "path": row["path"], "mode": row["mode"],
                        "identity": identity(raw)})
    configuration = {}
    for name, pin in FIXED["project_configuration"].items():
        body = C.read_file(repo / name, SMALL_LIMIT)
        C.exact_identity(body, pin)
        configuration[name] = identity(body)
    return {"commit": FIXED["candidate_commit"], "tree": FIXED["candidate_tree"],
            "targets": targets, "target_count": len(targets),
            "target_source_bytes": sum(row["identity"]["bytes"] for row in targets),
            "project_configuration": configuration, "git_status": "clean",
            "fresh_build_is_ignored_working_data": True}

def fresh_build_census(repo, require_empty=False):
    policy = FIXED["fresh_build_policy"]
    lean = C.no_symlink_path(repo / "lean")
    output = lean / ".lake"
    require(output.is_dir() and not output.is_symlink(), "regular fresh output root required")
    build = output / "build"
    require(build.is_dir() and not build.is_symlink(), "regular fresh build directory required")
    for name in policy["forbidden_metadata"]:
        require(not (output / name).exists() and not (output / name).is_symlink(),
                "no inherited runtime, replay or saved-cache metadata")
    root_children = list(output.iterdir())
    for path in root_children:
        if path.is_dir():
            require(not path.is_symlink() and path.name in ("build", "packages"),
                    "unlisted project output directory")
    packages = output / "packages"
    if packages.exists() or packages.is_symlink():
        require(packages.is_dir() and not packages.is_symlink() and not any(packages.iterdir()),
                "fixed project declares no external packages")
    # Scan only the fixed active Lean checkout, excluding its separately censused output root.
    source_files, source_directories = 0, 0
    def fail_enumeration(exc):
        raise exc
    for directory, children, names in os.walk(lean, followlinks=False, onerror=fail_enumeration):
        directory = Path(directory)
        require(stat.S_ISDIR(directory.lstat().st_mode) and not directory.is_symlink(),
                "active source directory must be regular")
        source_directories += 1
        require(source_directories <= policy["max_directories"], "active source directory count bound")
        if directory == lean and ".lake" in children:
            children.remove(".lake")
        for child in children:
            path = directory / child
            require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
                    "active source directory cannot redirect imports")
        for name in names:
            path = directory / name
            require(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(),
                    "active source file must be regular")
            require(not name.endswith(tuple(policy["project_compiled_suffixes"])),
                    "no project compiled artifact outside the fresh output root")
            source_files += 1
            require(source_files <= policy["max_files"], "active source file count bound")
    files, directories, total = {}, [], 0
    for directory, children, names in os.walk(output, followlinks=False, onerror=fail_enumeration):
        directory = Path(directory)
        require(stat.S_ISDIR(directory.lstat().st_mode) and not directory.is_symlink(),
                "fresh output directory is not regular")
        relative = directory.relative_to(output).as_posix()
        require(len(relative.encode()) <= policy["max_path_bytes"], "fresh output directory path bound")
        directories.append(relative)
        require(len(directories) <= policy["max_directories"], "fresh output directory count bound")
        for child in children:
            path = directory / child
            require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
                    "fresh output contains a nonregular directory")
        for name in names:
            path = directory / name
            before = path.lstat()
            info, _ = L.read_file(path, policy["max_file_bytes"])
            require(L.stable(before) == L.stable(path.lstat()), "fresh output changed during census")
            relative = path.relative_to(output).as_posix()
            require(len(relative.encode()) <= policy["max_path_bytes"], "fresh output file path bound")
            files[relative] = {**info, "mode": oct(stat.S_IMODE(before.st_mode))}
            total += info["bytes"]
            require(len(files) <= policy["max_files"] and total <= policy["max_total_bytes"],
                    "complete fresh output census bound")
    value = {"schema": SCHEMA + ".fresh-build-state.v1", "build_mode": FIXED["build_mode"],
             "files": dict(sorted(files.items())), "directories": sorted(directories),
             "total_bytes": total, "active_source_files": source_files,
             "active_source_directories": source_directories, "external_packages": 0,
             "inherited_runtime_or_replay_metadata": False}
    if require_empty:
        require(not value["files"] and value["directories"] == policy["initial_directories"]
                and value["total_bytes"] == 0, "checked-empty project output required")
    return value

def fresh_admission(control, root, repo, bound):
    result = {"schema": SCHEMA + ".fresh-admission.v1", "status": "FAILED", "error": None,
              "source": None, "fresh_before": None, "created_directories": [],
              "build_mode": FIXED["build_mode"], "inherited_project_artifacts": None,
              "official_replays": 0, "full_native_acceptance": False}
    try:
        require(not any(name in os.environ for name in ("P196_CACHE_HIT", "P196_MATCHED_KEY")),
                "fresh diagnostic has no cache restore input")
        result["source"] = source_state(repo)
        for path in (repo / "lean/.lake", repo / "lean/.lake/build"):
            if path.exists() or path.is_symlink():
                require(path.is_dir() and not path.is_symlink(), "existing output path must be a regular directory")
            else:
                path.mkdir(mode=0o700)
                result["created_directories"].append(path.relative_to(repo).as_posix())
        before = fresh_build_census(repo, require_empty=True)
        result["fresh_before"] = write_new(root, "fresh-build-before.json", canonical(before), FILE_LIMIT)
        result.update(status="FRESH_EMPTY_PROJECT_OUTPUT_ADMITTED", inherited_project_artifacts=0)
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "fresh-admission.json", canonical(result))
    return 0 if result["status"] == "FRESH_EMPTY_PROJECT_OUTPUT_ADMITTED" else 1

def fresh_prerequisite(root, repo):
    admission = parse_json(C.read_file(root / "fresh-admission.json", SMALL_LIMIT))
    require(admission.get("status") == "FRESH_EMPTY_PROJECT_OUTPUT_ADMITTED"
            and admission.get("build_mode") == FIXED["build_mode"], "actual fresh admission required")
    before = C.read_file(root / "fresh-build-before.json", FILE_LIMIT)
    C.exact_identity(before, admission["fresh_before"])
    require(parse_json(before) == fresh_build_census(repo, require_empty=True),
            "fresh output remains exactly empty before compiler and project command")
    return identity(before)


def prepared_compiler_matches(value):
    require(value.get("compiler_policy") == FIXED["compiler_policy"], "same exact compiler policy")
    require(value.get("wall_seconds") == 1200 and value.get("cpu_seconds") == 1200
            and value.get("virtual_memory_kib") == 8388608 and value.get("stack_kib") == 65536, "unchanged compiler limits")
    require(value["native"] == FIXED["retained_compiler_native"]
            and value["wrapper"] == FIXED["retained_compiler_wrapper"], "exact retained native/wrapper bytes, modes and paths")
    require(P.identity(Path(value["native"]["path"])) == value["native"]
            and P.identity(Path(value["wrapper"]["path"])) == value["wrapper"], "actual compiler bytes unchanged")
    require(Path(value["wrapper"]["path"]).read_bytes() == P.compiler_wrapper_bytes(Path(value["native"]["path"])),
            "byte-exact2e73 compiler wrapper")
    return value

def compiler_setup(root, repo):
    result = {"schema": SCHEMA + ".compiler-setup.v1", "status": "FAILED", "commands": [],
              "compiler": None, "lake": None, "error": None, "checker_prepared": False,
              "official_replays": 0, "full_runtime_acceptance": False}
    def command(argv, maximum=60):
        entry = {"argv": list(map(str, argv)), "cwd": str(repo / "lean"), "started": now_text()}
        result["commands"].append(entry)
        log_path = root / ("compiler-command-%02d.log" % len(result["commands"]))
        entry.update(log=log_path.name, timeout_seconds=maximum, returncode=None, output=None,
                     complete_forwarding=False, stream_offset=sum(x.get("output", {}).get("bytes", 0)
                     for x in result["commands"][:-1] if x.get("output") is not None))
        observed = None
        try:
            with log_path.open("xb") as stream:
                observed = subprocess.run(entry["argv"], cwd=repo / "lean", stdout=stream,
                                          stderr=subprocess.STDOUT, timeout=maximum, check=False)
                stream.flush(); os.fsync(stream.fileno())
            entry["returncode"] = observed.returncode
        except subprocess.TimeoutExpired:
            entry["status"] = "timed-out"
            raise
        finally:
            entry["finished"] = now_text()
            if log_path.is_file():
                body = C.read_file(log_path, FILE_LIMIT)
                entry["output"] = identity(body)
                sys.stdout.buffer.write(body); sys.stdout.buffer.flush()
                entry["complete_forwarding"] = True
        require(observed is not None and observed.returncode == 0, "compiler setup command failed")
        return body
    try:
        fresh_prerequisite(root, repo)
        require(P.compiler_policy() == FIXED["compiler_policy"], "byte-exact runtime preparer policy")
        require(Path(os.environ["ELAN_HOME"]).resolve() == Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-final-elan",
                "fixed job-local toolchain root")
        command(["elan", "toolchain", "install", FIXED["toolchain"]], 600)
        selected = Path(command(["elan", "which", "lean"]).decode().strip())
        home = Path(os.environ["ELAN_HOME"]).resolve()
        require(selected.is_absolute() and not selected.is_symlink()
                and selected.resolve().is_relative_to(home / "toolchains") and selected.name == "lean",
                "actual pinned job-local compiler path")
        executable = selected.resolve()
        native = executable.with_name("lean.p196-native-v419")
        candidate = native if native.exists() else executable
        require({k: P.identity(candidate)[k] for k in ("bytes", "sha256")} == FIXED["native_lean"],
                "native bytes authenticated before invoking compiler")
        compiler = P.install_lean_wrapper(executable)
        prepared_compiler_matches(compiler)
        version = command([str(executable), "--version"])
        githash = command([str(executable), "--githash"])
        require(b"version 4.19.0," in version and githash.decode("ascii").strip() == FIXED["lean_commit"], "official version and commit")
        require(command([str(executable), "--version"]) == version
                and command([str(executable), "--githash"]) == githash, "wrapped identity probes")
        lake = executable.with_name("lake")
        require(lake.is_file() and not lake.is_symlink() and os.access(lake, os.X_OK), "actual same-toolchain Lake")
        with Path(os.environ["GITHUB_PATH"]).open("a") as output:
            output.write(str(executable.parent) + "\n"); output.flush(); os.fsync(output.fileno())
        with Path(os.environ["GITHUB_ENV"]).open("a") as output:
            output.write("ELAN_TOOLCHAIN=" + FIXED["toolchain"] + "\nLEAN_NUM_THREADS=1\n")
            output.flush(); os.fsync(output.fileno())
        result.update(status="EXACT_COMPILER_ONLY_PREPARED", compiler=compiler, lake=P.identity(lake),
                      version=version.decode().strip(), githash=githash.decode().strip())
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "compiler-setup.json", canonical(result))
    return 0 if result["status"] == "EXACT_COMPILER_ONLY_PREPARED" else 1

def runtime_admission(root):
    value = parse_json(C.read_file(root / "compiler-setup.json", SMALL_LIMIT))
    require(value.get("status") == "EXACT_COMPILER_ONLY_PREPARED", "actual compiler setup")
    prepared_compiler_matches(value["compiler"])
    require(P.identity(Path(value["lake"]["path"])) == value["lake"]
            and Path(shutil.which("lake") or "").resolve() == Path(value["lake"]["path"]).resolve(), "actual Lake PATH identity")
    require(os.environ.get("LEAN_NUM_THREADS") == "1" and os.environ.get("ELAN_TOOLCHAIN") == FIXED["toolchain"], "exact outer threads/toolchain")
    require(not any(n in os.environ for n in ("LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN", "LEAN_PATH", "LEAN_SRC_PATH",
                                             "PYTHONPATH", "PYTHONHOME", "PYTHONINSPECT", "PYTHONSTARTUP", "LEAN4CHECKER")),
            "no alternate compiler, import or checker selectors")
    return value

def admit_command(root, repo, bound):
    require(C.instant(bound["authority_expires_at"]) - time.time() >= 1260, "authority must cover1230-second diagnostic")
    source = source_state(repo); runtime = runtime_admission(root)
    fresh_before = fresh_prerequisite(root, repo)
    for name in (FIXED["phase"] + ".json", FIXED["phase"] + ".log", "diagnostic-admission.json"):
        require(not (root / name).exists(), "one diagnostic command; no retry")
    value = {"schema": SCHEMA + ".command-admission.v1", "status": "ADMITTED_ONE_FIXED_DIAGNOSTIC",
             "target_count": FIXED["target_count"], "per_target_outcomes": None,
             "source": source, "compiler_setup": identity(C.read_file(root / "compiler-setup.json", SMALL_LIMIT)),
             "argv": FIXED["argv"], "cwd": str(repo / "lean"), "timeout_seconds": 1230,
             "build_mode": FIXED["build_mode"], "fresh_before": fresh_before, "empty_at_command_admission": True,
             "binding": bound["binding"], "official_replays": 0, "full_native_acceptance": False}
    write_new(root, "diagnostic-admission.json", canonical(value))
    return 0

def diagnostic_phase_exact(phase, log, cwd):
    require(phase.get("phase") == FIXED["phase"] and phase.get("argv") == FIXED["argv"]
            and phase.get("argv_exact") is True and phase.get("cwd") == cwd and phase.get("timeout_seconds") == 1230,
            "exact sole diagnostic argv/cwd/budget")
    require(phase.get("status") in ("passed", "failed", "timed-out", "interrupted")
            and type(phase.get("runner_exit_code")) is int, "actual terminal diagnostic exit")
    actual = identity(log)
    require(phase["log"].get("bytes") == actual["bytes"] and phase["log"].get("sha256") == actual["sha256"]
            and phase["log"].get("stream_bytes") == actual["bytes"] and phase["log"].get("stream_sha256") == actual["sha256"]
            and phase["log"].get("file_fsync_succeeded") is True and phase["log"].get("finalization") == "completed",
            "complete raw combined diagnostic stream required")
    return actual

def after(root, repo, bound):
    result = {"schema": SCHEMA + ".result.v1", "status": "INCOMPLETE_DIAGNOSTIC_DATA",
              "diagnostic_exit": None, "phase": None, "log": None, "fresh_after": None,
              "target_count": FIXED["target_count"], "per_target_outcomes": None,
              "target_outcome_qualification": "One aggregate command; individual target completion is not inferred.",
              "source_after": None, "error": None, "build_mode": FIXED["build_mode"],
              "official_replays": 0, "full_native_acceptance": False}
    try:
        admission = parse_json(C.read_file(root / "diagnostic-admission.json", SMALL_LIMIT))
        require(admission.get("binding") == bound["binding"] and admission.get("argv") == FIXED["argv"]
                and admission.get("build_mode") == FIXED["build_mode"]
                and admission.get("empty_at_command_admission") is True, "actual fresh command admission")
        before = C.read_file(root / "fresh-build-before.json", FILE_LIMIT)
        C.exact_identity(before, admission["fresh_before"])
        phase_raw = C.read_file(root / (FIXED["phase"] + ".json"), SMALL_LIMIT)
        phase = parse_json(phase_raw)
        log = C.read_file(root / (FIXED["phase"] + ".log"), FILE_LIMIT)
        result["log"] = diagnostic_phase_exact(phase, log, str(repo / "lean"))
        require(phase.get("source", {}).get("commit") == FIXED["candidate_commit"]
                and phase.get("source", {}).get("tree") == FIXED["candidate_tree"], "actual diagnostic source receipt")
        outer = parse_json(C.read_file(root / "diagnostic-outer-exit.json", SMALL_LIMIT))
        require(outer.get("schema") == SCHEMA + ".command-exit.v1"
                and outer.get("command") == FIXED["phase"]
                and type(outer.get("returncode")) is int
                and outer["returncode"] == phase["runner_exit_code"], "actual outer diagnostic exit equality")
        result["phase"] = identity(phase_raw); result["diagnostic_exit"] = phase["runner_exit_code"]
        result["source_after"] = source_state(repo); runtime_admission(root)
        value = fresh_build_census(repo, require_empty=False)
        result["fresh_after"] = write_new(root, "fresh-build-after.json", canonical(value), FILE_LIMIT)
        result["status"] = "COMPLETE_DIAGNOSTIC_DATA"
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "diagnostic-result.json", canonical(result))
    return 0 if result["status"] == "COMPLETE_DIAGNOSTIC_DATA" else 1



class API:
    def __init__(self, root, token, authorize, opener=None):
        require(bool(token) and "\n" not in token and "\r" not in token, "API credential absent or malformed")
        self.root, self.token, self.authorize = root, token, authorize
        self.opener = opener or urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.sequence = 0

    def request(self, role, method, suffix, payload=None, cap=SMALL_LIMIT, seconds=15):
        require(re.fullmatch(r"[a-z0-9-]+", role) is not None, "HTTP role")
        require(method in ("GET", "POST"), "HTTP method")
        require(suffix.startswith("/git/") and "?" not in suffix and "#" not in suffix and "://" not in suffix, "Git API only")
        require(not any(x in suffix for x in ("/../", "//", "%")), "unsafe API suffix")
        allowed = (method == "GET" and re.fullmatch(r"/git/(?:blobs|trees|commits)/[0-9a-f]{40}", suffix)) or (
            method == "GET" and suffix == "/git/ref/heads/" + FIXED["custody_branch"]) or (
            method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs"))
        require(bool(allowed), "unlisted Git API route")
        if method == "POST":
            self.authorize()
        encoded = None if payload is None else canonical(payload)
        require(encoded is None or len(encoded) <= JSON_LIMIT, "request JSON exceeds bound")
        self.sequence += 1
        require(self.sequence <= 48, "HTTP call count exceeds bound")
        prefix = "http-" + str(self.sequence).zfill(2) + "-" + role
        request = urllib.request.Request(API_BASE + suffix, data=encoded, method=method,
            headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "Accept-Encoding": "identity",
                     "Content-Type": "application/json", "User-Agent": "p196-exact-carrier261419"})
        event = {"role": role, "method": method, "url": API_BASE + suffix, "started": now_text(),
                 "request_identity": None if encoded is None else identity(encoded), "response_status": None,
                 "response_complete": False, "response_identity": None, "error_type": None}
        response = None
        body = bytearray()
        try:
            try:
                response = self.opener.open(request, timeout=remaining(seconds))
            except urllib.error.HTTPError as exc:
                response = exc
            event["response_status"] = response.status
            require(response.headers.get("Content-Encoding", "identity").lower() == "identity", "encoded HTTP response")
            while True:
                remaining(seconds)
                block = response.read(min(65_536, cap + 1 - len(body)))
                if not block:
                    event["response_complete"] = True
                    break
                body.extend(block)
                require(len(body) <= cap, "HTTP response bound exceeded; retained prefix is incomplete")
            raw = bytes(body)
            require(self.token.encode() not in raw, "credential unexpectedly echoed in response")
            require(response.status == (201 if method == "POST" else 200), "unexpected HTTP status " + str(response.status))
            value = parse_json(raw)
            require(isinstance(value, dict), "HTTP JSON object required")
            return value
        except BaseException as exc:
            event["error_type"] = type(exc).__name__
            raise
        finally:
            if response is not None:
                response.close()
            raw = bytes(body)
            event["response_identity"] = identity(raw)
            event["finished"] = now_text()
            if self.token.encode() in raw:
                event["response_withheld"] = "credential echoed; no body persisted"
            else:
                event["response_file"] = prefix + ".json"
                write_new(self.root, prefix + ".json", raw, cap + 1)
            append_journal(self.root, event, self.token)


SMALL_ROLES = ("source-validation.json", "authorization-preflight.stdout", "authorization-preflight.stderr",
               "authorization-exit.json", "test-exit.json", "tests.json", "tests.stdout", "tests.stderr",
               "syntax.stdout", "syntax.stderr", "fresh-admission.json", "fresh-guard.json",
               "compiler-setup.json", "compiler-setup-phase.json", "elan-install.json",
               "diagnostic-admission.json", "diagnostic-admit.json", "diagnostic-result.json", "diagnostic-after.json",
               "job-outcomes.json", "diagnostic-outer-exit.json",
               "authorization.stdout", "authorization.stderr",
               "authorize-control-failure.json", "fresh-control-failure.json", "setup-control-failure.json",
               "admit-control-failure.json", "after-control-failure.json", "publish-control-failure.json")
LARGE_ROLES = ("fresh-build-before.json", "fresh-build-after.json",
               "diagnostic-repaired-seven-of-seventeen.json", "diagnostic-repaired-seven-of-seventeen.log",
               "compiler-setup-phase.log", "elan-install.log",
               "fresh-guard.log", "diagnostic-admit.log", "diagnostic-after.log",
               "compiler-command-01.log", "compiler-command-02.log", "compiler-command-03.log",
               "compiler-command-04.log", "compiler-command-05.log", "compiler-command-06.log")


def publication_large_bodies(root):
    return {name: C.read_file(root / name, FILE_LIMIT) for name in LARGE_ROLES if (root / name).exists()}

def publish(control, root, bound):
    token = os.environ.pop("GITHUB_TOKEN", "")
    final = {"schema": SCHEMA + ".publication.v1", "status": "FAILED", "source": bound,
             "created_commit": None, "created_tree": None, "actual_ref_readback": None, "error": None,
             "later_provider_terminal": None, "later_artifact_upload": None, "full_native_acceptance": False}
    try:
        tests_passed(root)
        result_path = root / "diagnostic-result.json"
        result = parse_json(C.read_file(result_path, SMALL_LIMIT)) if result_path.exists() else None
        complete = result is not None and result.get("status") == "COMPLETE_DIAGNOSTIC_DATA"
        bodies = publication_large_bodies(root)
        if complete:
            needed = set(LARGE_ROLES)
            require(set(bodies) == needed, "complete diagnostic DATA roles")
            for name, pin in ((FIXED["phase"] + ".log", result["log"]), (FIXED["phase"] + ".json", result["phase"]),
                              ("fresh-build-after.json", result["fresh_after"])):
                C.exact_identity(bodies[name], pin)
        capsule = {"schema": SCHEMA + ".capsule.v1", "source": bound, "records": {}, "absent": [],
                   "full_native_acceptance": False}
        for name in SMALL_ROLES:
            path = root / name
            if path.exists() or path.is_symlink():
                raw = C.read_file(path, SMALL_LIMIT)
                require(token.encode() not in raw, "credential in evidence")
                capsule["records"][name] = {"identity": identity(raw), "encoding": "base64",
                                            "complete_body": base64.b64encode(raw).decode("ascii")}
            else:
                capsule["absent"].append(name)
        bodies["diagnostic-capsule.json"] = canonical(capsule)
        require(len(bodies["diagnostic-capsule.json"]) <= FILE_LIMIT, "bounded complete diagnostic capsule")
        request = {"schema": SCHEMA + ".publication-request.v1", "source": bound,
                   "diagnostic_data_complete": complete, "diagnostic_exit": None if result is None else result.get("diagnostic_exit"),
                   "bodies": {n: identity(b) for n, b in bodies.items()}, "custody_branch": FIXED["custody_branch"],
                   "parents": [], "publication": None, "provider_terminal": None, "upload": None,
                   "full_native_acceptance": False}
        bodies["publication-request.json"] = canonical(request)
        write_new(root, "publication-request.json", bodies["publication-request.json"])
        estimated_http_bytes = sum(4 * ((len(body) + 2) // 3) + 4096 for body in bodies.values()) + 48 * 4096
        require(C.output_bytes(root) + estimated_http_bytes + 1048576 <= C.EVIDENCE_LIMIT,
                "complete DATA and response custody must fit unchanged aggregate bound")
        api = API(root, token, lambda: controls(control, root))
        entries = []
        for number, (name, raw) in enumerate(sorted(bodies.items()), 1):
            require(len(raw) <= FILE_LIMIT and token.encode() not in raw, "bounded credential-free DATA")
            pin = identity(raw)
            posted = api.request("body-" + str(number), "POST", "/git/blobs",
                                 {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, seconds=60)
            require(posted.get("sha") == pin["git_blob"], "posted blob identity")
            observed = api.request("body-read-" + str(number), "GET", "/git/blobs/" + pin["git_blob"],
                                   cap=JSON_LIMIT, seconds=60)
            require(C.decode_blob(observed, pin, FILE_LIMIT) == raw, "complete literal Git readback")
            entries.append({"path": name, "mode": "100644", "type": "blob", "sha": pin["git_blob"]})
        tree = C.git_tree_identity(entries)
        posted = api.request("tree", "POST", "/git/trees", {"tree": entries})
        require(posted.get("sha") == tree, "created raw tree")
        observed = api.request("tree-read", "GET", "/git/trees/" + tree)
        require(observed.get("truncated") is False and C.git_tree_identity(observed["tree"]) == tree, "whole raw tree readback")
        normal = lambda rows: sorted(({k: x[k] for k in ("path", "mode", "type", "sha")} for x in rows), key=lambda x: x["path"])
        require(normal(observed["tree"]) == normal(entries), "exact DATA leaves")
        commit = api.request("commit", "POST", "/git/commits",
                             {"message": "Retain one fixed seventeen-target diagnostic " + os.environ["GITHUB_RUN_ID"] + "/1",
                              "tree": tree, "parents": []})["sha"]
        require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "actual custody commit")
        actual = api.request("commit-read", "GET", "/git/commits/" + commit)
        require(actual.get("sha") == commit and actual["tree"]["sha"] == tree and actual.get("parents") == [], "orphan custody")
        ref = "refs/heads/" + FIXED["custody_branch"]
        created = api.request("ref", "POST", "/git/refs", {"ref": ref, "sha": commit})
        require(created.get("ref") == ref and created["object"]["sha"] == commit, "fresh custody ref only")
        observed = api.request("ref-read", "GET", "/git/ref/heads/" + FIXED["custody_branch"])
        require(observed.get("ref") == ref and observed["object"]["sha"] == commit, "actual custody readback")
        final.update(status="DIAGNOSTIC_DATA_CUSTODY_VERIFIED" if complete else "FAILURE_DATA_CUSTODY_VERIFIED",
                     created_commit=commit, created_tree=tree, actual_ref_readback=observed)
    except BaseException as exc:
        final["error"] = C.receipt_error(exc, token)
    finally:
        if C.INTERRUPTED is not None:
            final["status"] = "FAILED"
        final["interruption_signal"] = C.INTERRUPTED
        write_new(root, "publication.json", canonical(final))
        print(json.dumps({"status": final["status"], "commit": final["created_commit"], "tree": final["created_tree"],
                          "full_native_acceptance": False}, sort_keys=True))
    return 0 if final["status"] == "DIAGNOSTIC_DATA_CUSTODY_VERIFIED" else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("authorize", "fresh", "setup", "admit", "after", "publish"))
    args = parser.parse_args()
    seconds = 180 if args.command == "publish" else 200 if args.command in ("fresh", "after") else 525 if args.command == "setup" else 45
    if args.command == "setup":
        # DATA publication file limits do not apply to runtime installation.
        C.DEADLINE = time.monotonic() + seconds
        for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
            signal.signal(signum, C.signal_stop)
        signal.setitimer(signal.ITIMER_REAL, seconds)
    else:
        C.begin_limits(seconds)
    control, root, repo = paths()
    try:
        bound = controls(control, root)
        if args.command == "authorize":
            write_new(root, "source-validation.json", canonical(bound)); return 0
        tests_passed(root)
        if args.command == "fresh":
            return fresh_admission(control, root, repo, bound)
        if args.command == "setup":
            return compiler_setup(root, repo)
        if args.command == "admit":
            return admit_command(root, repo, bound)
        if args.command == "after":
            return after(root, repo, bound)
        return publish(control, root, bound)
    except BaseException as exc:
        name = args.command + "-control-failure.json"
        write_new(root, name, canonical({"schema": SCHEMA + ".failure.v1", "status": "FAILED",
                                        "error": C.receipt_error(exc), "full_native_acceptance": False}))
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
