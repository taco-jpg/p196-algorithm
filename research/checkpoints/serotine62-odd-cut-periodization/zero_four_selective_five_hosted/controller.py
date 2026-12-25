#!/usr/bin/env python3
"""Inactive six-module growth/zero-four cohort; exact92 accepted inputs; no old proof actions."""
import argparse, base64, gzip, hashlib, io, json, os, re, shutil, signal, sys, tarfile, time, zipfile
from pathlib import Path
import urllib.request
import reviewed_runner as reviewed
from runtime_reuse import SafeRedirect, digest, file_sha, require, save_json
from lean_source import strip as strip_lean, imports, banned_matches, meta_matches
Hold, utc_now, parse_axioms = reviewed.Hold, reviewed.utc_now, reviewed.parse_axioms
LIMITS, ALLOWED_AXIOMS = reviewed.LIMITS, reviewed.ALLOWED_AXIOMS
GATE_WALL_BUDGET_SECONDS = reviewed.GATE_WALL_BUDGET_SECONDS
MODULES = ['P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth', 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample', 'P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth', 'P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor', 'P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor']
SOURCE_PINS = {'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth': (11674, '8f2937a784f5d50ea084450eaccb7521d94f3cb73a83737143923cd92ced138e'), 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample': (2993, 'b6ac03ba0571f20674ee45604040c2c805582c391e7f9f7e72b83e1700dd7373'), 'P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth': (8996, 'f7d8ff864477fd9ba2c80ff00c6225f0218a93423869b735f7d0491c0189c8e3'), 'P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor': (5119, '5f15e660f836b2a34d41874664369865f77fc84e83c90e5d85fba6194c2f42ca'), 'P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor': (7384, 'cba5bb3a07aa2261cbc2fa2a29eba27541bb06e551b8c76fddcc75d83317bbe5')}
ENDPOINTS = {'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth': ['P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth.shared_future_fourth'], 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample': ['P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample.whole_future_fourteen_counterexample'], 'P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth': ['P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth.same_word_past_future_fourth'], 'P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor': ['P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor.actual_predecessor_fourth_three'], 'P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor': ['P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor.same_history_with_predecessor']}
AUDIT_PINS = {'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth': 'e8fa87a682f8209ad36637ebbf7eaebb02aa7f5014da04b34072e536aef886a2', 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample': '037e7c677e4b9bfb510ceb5a4a3b21c4f821598dd19ace1e162c5b54dae6a109', 'P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth': 'b1a413a133542d022399569f65f83f61b30c45e377c83b7df9db24d8f3e81909', 'P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor': '6661355943a8f34929c7294be655b11e7701709fcfb94b1df2a786e507d74b7c', 'P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor': '25a8f4dde40f7698f520c916bc1c4a65e1aeec3ab03f287616c7eeb2816a8dac'}
TYPE_REVIEW_PINS = {'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth': [['source_reviews/ZeroFourFutureFourth.independent_review.json', 'a24e294909f04c578841464c73873203bfc5e6c25602e4b8d7afc0acf1e541da'], ['source_reviews/ZeroFourFutureFourth.repair1.independent_review.json', 'c0798a663910e61e07f5f1a20c3635af9eecf818bf32e4e6ed8f1e30747997f2']], 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample': [['source_reviews/ZeroFourFutureFourthCounterexample.independent_review.json', '809f36c590d5eca2be266ddb1f7b4ed25402702d6bd93aaaee6e954a347190d2']], 'P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth': [['source_reviews/ZeroFourPastFutureFourth.independent_review.json', 'e27ec94fab6e514ce2e938f72b0cb57cf772637785d291c596b23c4a3045d09b']], 'P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor': [['source_reviews/ZeroFourImmediatePredecessor.core_tactic_repair.independent_review.json', '1e9469a7681fc2db58b39cdd49e1c97187b7d0e4ffef53d03023f46a2f1cd63d'], ['source_reviews/ZeroFourImmediatePredecessor.audit_output_contract_repair.independent_review.json', '78af2309c2c9ef6260e161c5bd44897ec120ad2c685b7094e9f47325ab92fc1d']], 'P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor': [['source_reviews/ZeroFourWithPredecessor.independent_review.json', 'e64adfcc93e8a57daf9493167fd56ff4bf98508f0c629eae51f88ffcadd77aa9'], ['source_reviews/ZeroFourWithPredecessor.audit_output_contract_repair.independent_review.json', 'fc44a123822ff275a4be72d91392a6b250bec6498b7bcf8667d1a5b2fdaac3c0'], ['source_reviews/ZeroFourWithPredecessor.root_source_review.json', 'bff51ec4d6818d66c6f9ada68de672c636f1dc7a1d5cb3deb304dac802468c54']]}
REVIEWED_RUNNER_SHA256 = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
CONTEXT_SHA256 = '43b397f070e77701a5fdfaaf63c17df37c9baca31ddf2dcf1a5a3f222a856ae2'
ACCEPTED_RECEIPT_SHA256 = '2d2ad9c90697de99d067b8707ce960e20e19736a2d3018d34dd63b645182db11'
ACCEPTED_PINS_SHA256 = '716bfb78cfb39c25e11ab2f285f114c2e5805fb0568aa33880cf823154c0a80b'

SUPPORT_ARCHIVE = {"repository":"taco-jpg/p196-algorithm","ref":"6b3e77826252ea2b23e487a397769c4bd9d2acec","path":"research/checkpoints/serotine92-outer11-support/evidence/run-51668700440-1/actual-evidence.tar.gz","git_blob":"faf41914f9aa0b4d08c8a8cdb40227fbccf0899b","bytes":6608039,"sha256":"ac081c490eaa10d1140d4a4251a1041df3611e5cfeee3202843bde6d5e3a25af"}
SUPPORT_KEYS = {"P196.Actual196NongrowthAdjacency.OuterElevenSupport":"438c4ad9dd302e09a05ea9dab08ab6c6a4dd080f44643535e9dd3cd669e87449","P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix":"ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction":"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9","P196.Foundations.LychrelDigitSums":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"}
SUPPORT_EVIDENCE_PINS = {"support_evidence/ImportedAudit.lean.txt":"79f9aca573661196231d6c04ceb445240d69650013be2fdd9099ab17f0447ba4","support_evidence/SHA256SUMS.json":"60a11122a9501e4ad8a7dcb140b22571459a5a16143f2df1b8c761bf5b06c4dd","support_evidence/acceptance.json":"f9663e02fbb5faccaa930a6144fb36be4300d88eb4bd41441a216c9490e5ab17","support_evidence/accepted_carrier_handoff.json":"5af9a41f87bc5f73f08e5f9d27532585000c767e3065244348155ee55d0c7453","support_evidence/archive_selection.json":"43e4190ac946c6bdce7b0f4d5495821c74123b0d700194549687543947ab4422","support_evidence/dependency-acceptance.json":"0a1fc50f1110f901b99440817f3a845f1ac7154668100ce66dde0ff56f510aad","support_evidence/four_pair_delta.json":"2e20f75eaa0e7854ec956b086126c8ef6d146521894801c03da7eb5daf9f603d","support_evidence/import-intake.json":"b065b82664799f8299272a4bb8c719f5732e7e52f1ba39d3959a211418cdc77b","support_evidence/incoming-acceptance.json":"cfc0e597a13413d718897de4652330d61aaa734f36808ca5b48c87a0a9f833e9","support_evidence/official-checker-identity.json":"9f0dffdd8cecd078af1e276a6c65b762d85e9715b9be7ca996847e9983407dcf","support_evidence/prebuilt-progress.json":"6d38c7fa73fee500afc615d66dae2d168e43e1bd14e9b9a9e65044ba83b3adce","support_evidence/verification.json":"0877455831ab1b4665bee71b770a8cda46c10f282ed747e2bceb8bbd342f16a3","support_evidence/original_verify.py.txt":"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"}

FOUNDATION_EVIDENCE_PINS = {'foundation_evidence/independent_review.json': '46a33894b36cd1358310440aac36117157820d70407d5c6d1c5e353b0eccfbf0', 'foundation_evidence/kernel-replay-ok.json': '5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09', 'foundation_evidence/lean/P196/Foundations/LychrelDigitSums.lean': 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57', 'foundation_evidence/lean/P196/Foundations/LychrelDigitSums.trace': '9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea', 'foundation_evidence/lean/lean-toolchain': '55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea', 'foundation_evidence/manifest.json': '15bf3c147a4502a6e533c18ecfb3e73bf8c775b5ba72e84f059cc15e1bcc3bf1', 'foundation_evidence/native_replay_ledger_binding.json': '2282659c4ea2c7ca21fb07786578bb902efb135052998daccf70fa40b873e758', 'foundation_evidence/original_92af_verification.json': '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d', 'foundation_evidence/original_incoming_only_ledger.json': 'b2f3bf6a3a48d9f00bc5d783cc8b966ac3ccad65f7a384a9d81942cea8c67a00', 'foundation_evidence/original_recovery_receipt.json': '8a52a2fa64973206f43828c9ffae7ab92604f022b3a58b04e5a42234aa424bcd', 'foundation_evidence/verification.json': 'b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81'}

NAMESPACES = {'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth': 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth', 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample': 'P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample', 'P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth': 'P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth', 'P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor': 'P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor', 'P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor': 'P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor'}
WORKFLOW_FILE = 'serotine62-zero-four-selective-five.yml'
POSITIVE_MODULE = "P196.UniformSixRelaxationProbe.MirroredNongrowthThreeTail"
POSITIVE_ENDPOINT = "UniformSixRelaxationProbe.MirroredNongrowthThreeTail.actual_nongrowth_three_tail"
POSITIVE_SOURCE = (4492, '76fac9b9e24f38407da5f7df342e99ad86633d5d1d1a00096a6b1a5411615980')
POSITIVE_OBJECT = (408920, 'e3de04821fe97a9961260a1ace5dee84b83d916cffa2ef0a7a0b9a8170938bdc')
POSITIVE_PRODUCER = {"run":51702302839,"job":159826376923,"artifact":17815940533,"attempt":1,"workflow_id":467502371,"source_commit":"11677ef8fb78aca6b14a46a4aae36245de48f4a0","held_source_checkpoint":"cbe5cfe9f942b0b7600e4099bf3d7668a45ffe61"}
POSITIVE_ROLE_PINS = {"source":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/target_sources/P196/UniformSixRelaxationProbe/MirroredNongrowthThreeTail.lean","bytes":4492,"sha256":"76fac9b9e24f38407da5f7df342e99ad86633d5d1d1a00096a6b1a5411615980","git_blob":"453a054d622314d63b2ff1aaa6a3a1cbf09136de","file":"positive_evidence/source.lean.txt"},"object":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/target_objects/P196/UniformSixRelaxationProbe/MirroredNongrowthThreeTail.olean","bytes":408920,"sha256":"e3de04821fe97a9961260a1ace5dee84b83d916cffa2ef0a7a0b9a8170938bdc","git_blob":"502dfe3e464387959416bb39a2eb294c34602057","file":"positive_evidence/object.olean"},"master_receipt":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/receipt.json","bytes":19609,"sha256":"7f7188b0a85de291035a10f6222e9465a10aa1a09d50d526b2cff2a57197931c","git_blob":"fe5ba12c36d3049813ccbcdd1ca3c7fde622b267","file":"positive_evidence/receipt.json"},"module_receipt":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/module_receipts/MirroredNongrowthThreeTail.json","bytes":2840,"sha256":"19c3a2831021afe7c49a1827f4e1ed3a1a6863acd445a422facbacf7c62ec1de","git_blob":"e85a3391e6f2ec96705d9b4ae19a7bed0ee8c369","file":"positive_evidence/module_receipt.json"},"full_type_audit":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/frozen_packet/audits/MirroredNongrowthThreeTailImportedAudit.lean.txt","bytes":681,"sha256":"3c4804a84b46fa46ab39b7a90503b4edcfdb1a6d90b3f7f761e0e53a111502df","git_blob":"a544bad8e789bee8dc420fb3d4ea64c5225ecf5c","file":"positive_evidence/ImportedAudit.lean.txt"},"released_pins":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/released_pins.json","bytes":14717,"sha256":"e78c179ad722c3339a873e8e6b921400ff05f2b094b7900c630a1d7756825e24","git_blob":"26f5e3824488566567abea5843a9a2e502efe55e","file":"positive_evidence/pins.json"},"imported_endpoint_audit_log":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/logs/01_MirroredNongrowthThreeTail_imported_endpoint_audit.log","bytes":125,"sha256":"a253307c19a4f739c6ee532a34165e1085c426ca885b748dbf4731a50eff7659","git_blob":"9dbfd8097105253ce34569cf7b763fbd1b6cf3df","file":"positive_evidence/logs/imported_endpoint_audit.log"},"official_same_object_replay_log":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/logs/01_MirroredNongrowthThreeTail_official_same_object_replay.log","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","file":"positive_evidence/logs/official_same_object_replay.log"},"strict_compile_log":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/logs/01_MirroredNongrowthThreeTail_strict_compile.log","bytes":125,"sha256":"a253307c19a4f739c6ee532a34165e1085c426ca885b748dbf4731a50eff7659","git_blob":"9dbfd8097105253ce34569cf7b763fbd1b6cf3df","file":"positive_evidence/logs/strict_compile.log"},"runtime_identity_log":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/logs/runtime_identity.log","bytes":78,"sha256":"5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b","git_blob":"507e58dc270fb40a999f3a0a9f2245cc58f7fa19","file":"positive_evidence/logs/runtime_identity.log"},"runtime_manifest":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/runtime_provenance/MANIFEST.json","bytes":9774,"sha256":"f6a0e7b5b3d583225951c19c98fd78b540c5622dd617a0bbde413453b4f53e3f","git_blob":"a25492fc8ae63021b9f15bac6ebdcdadc45b2712","file":"positive_evidence/runtime/MANIFEST.json"},"runtime_execution":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/runtime_provenance/execution.json","bytes":23236,"sha256":"b77f933390ee9ad63f766940aea096d9840b1908ffccc33108ad3cc5aea02ce9","git_blob":"d0c6155a57f82b63e8aa701348a227fd25f94d16","file":"positive_evidence/runtime/execution.json"},"runtime_file_registry":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/runtime_provenance/runtime-files.json","bytes":970108,"sha256":"65493bf59773e996c2c921c53f1c433f3cf71a4347e189d7594a5ff3c86fc999","git_blob":"1bdd6c07b8f574f676267f91dda654e4e6cf3e3c","file":"positive_evidence/runtime/runtime-files.json"},"checker_source_bundle":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/runtime_provenance/lean4checker-source.bundle","bytes":93485,"sha256":"c8f3a9b8277c5fca1ee17acb40dab7163be7f8d802b83f6767875989a2189a9e","git_blob":"54fb53fcf8bad81b7cfa1a73bf5ef587859ec9ba","file":"selection_evidence/lean4checker-source.bundle"},"original_controller":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/frozen_packet/controller.py","bytes":69730,"sha256":"017075aae967a25f8930e5bc1e3d25bd72babe4ec80f262e35904af48567bbe4","git_blob":"798d218475fd0bd8da6f7b57a7855897ebb49f7c","file":"reference/accepted_positive_controller.py.txt"},"inherited_native_engine":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/original_members/frozen_packet/reviewed_runner.py","bytes":55591,"sha256":"d97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b","git_blob":"70204fb4b90a7efad7fccbb2e1ecd6b4615df9ff","file":"reviewed_runner.py"},"provider_run":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/provider_run.json","bytes":12615,"sha256":"4cc72486a618aa1bf3f1174d39e206bf1cd998e14534a12566731216f1a78714","git_blob":"7e05cb645ab4bec634da9e5b8e590c4fe7316bc7","file":"positive_evidence/provider_run.json"},"provider_jobs":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/provider_jobs.json","bytes":2084,"sha256":"ccead0a845c5bea8ec203e076bef4876e5f94bab7ffaa7b4cd3cdfb46c2e1ad5","git_blob":"eac65b32e75d18ac19e3cb02ccef61bf1246c26d","file":"positive_evidence/provider_jobs.json"},"provider_artifacts":{"path":"research/checkpoints/serotine62-odd-cut-periodization/positive_retry1_actual_51702302839/provider_artifacts.json","bytes":907,"sha256":"a27b2b7c7f65faaaced866733700ce9a68bc28e974efba3b4582d2729ddcba13","git_blob":"d1c7e9e333155d48295f6e1d566053eb2b104800","file":"positive_evidence/provider_artifacts.json"}}
MIRROR_REUSE_PINS = {"receipt":{"file":"mirror_evidence/receipt.json","bytes":29606,"sha256":"43f8462e0f78b220df5d482e6350cfb687c8db9021505d0ee0b38a0faef3f20b","git_blob":"481cf6ffad9c1f06356ee7df7921044d77ce7fc4","path":"research/checkpoints/serotine62-odd-cut-periodization/mirror_retry1_actual_51698562056/original_members/receipt.json"},"pins":{"file":"mirror_evidence/pins.json","bytes":15004,"sha256":"5fb6eef02ba643947518214e5ebd44b0cb32c5163009f0b278748ef1bf214e43","git_blob":"a45d48c4917d3f403713e6fa49b2b3bd60f0c055","path":"research/checkpoints/serotine62-odd-cut-periodization/mirror_retry1_actual_51698562056/released_pins.json"},"selection":{"file":"mirror_evidence/selection.json","bytes":4411,"sha256":"23decf01c7969c82aa8ea83392be59ad756cd5810fe246c77c88552c989d19b2","git_blob":"d611ae1ea8b5e492330bd7379dee9ce16d4ddd23","path":"research/checkpoints/serotine62-odd-cut-periodization/mirror_retry1_actual_51698562056/original_members/frozen_packet/dependency_selection.json"}}
CHECKER_SELECTION_EVIDENCE_PINS = {"selection_evidence/CheckerMain.lean.txt":"7d1b069e43b77bf5963a5e32eb6c706ccf22c31693fe16d56c7d7b3ee65477e4","selection_evidence/LeanName.lean.txt":"32947e265f7ebde2aa8b4a08d459c33637c1f3b94898e34524fcd8a0389d11bb","selection_evidence/prefix_semantics_review.json":"0cc21eaa55f8c57d4a2195343266c2e3681fc2a05880197b325131131fe4b14e"}

PRIOR_SIX_PINS = {'prior_six_run/dependency_selection.json': {'bytes': 17131, 'sha256': 'b77bf8316f1aee0a913de1efc267b12d86f94c66d9c6bfd605f069a8f7b97fb5', 'git_blob': '23a978d452232d2915f0f177e71ee0a06ac50df9'}, 'prior_six_run/failed_compile.log': {'bytes': 2992, 'sha256': '5726f94a4b0c237cae536fb85df36c0ccd4d2afb3011e126844b056715d97643', 'git_blob': '19643ad10d84c86f0aa05a1bf787292c7d593788'}, 'prior_six_run/failed_future_module.json': {'bytes': 1502, 'sha256': '6bc3f44db7838b60a3ac86d3e509cda68cbcffd39266a879835fc7577cb2ff27', 'git_blob': '16a01cab648b43709c339377d6e011449872adbd'}, 'prior_six_run/failed_future_source.lean.txt': {'bytes': 11104, 'sha256': '75a148e136228b2f4884105334b6f77438fa024805ca46dab07e77d46fe7ac12', 'git_blob': '6297f1bc21f5ec4b92b96fec126a1dc2064fa57c'}, 'prior_six_run/growth_module.json': {'bytes': 3007, 'sha256': 'd5871031ac4d42a4d9d685ba7e970fc3d73a6439e4cc40d4fc08a8b081f3acf9', 'git_blob': '99dd2dc806201c101cbf90d8fa9c7bb30d8c51b0'}, 'prior_six_run/independent_prefix_handoff.json': {'bytes': 19161, 'sha256': '69c89b0ee2e32a6b916f00629ea5194fc858705d68cc74bb3e197b9e98ab5bce', 'git_blob': '083f9c97dc207cef08332a4568868af31e1b91ff'}, 'prior_six_run/independent_review.json': {'bytes': 32368, 'sha256': '0acbdbde18675b292e20a22d20748276fc905118b2cb8d5781182014351cdeac', 'git_blob': 'd781b60b421077f5ba083837bd52cac2fcd5b70c'}, 'prior_six_run/pins.json': {'bytes': 24970, 'sha256': '26e2b3ec2572644ab36a731ea907494f429473fd795e2b5f97453cf5e865462b', 'git_blob': 'f66c85d1cc8266ac180c272186d1413cde0b2653'}, 'prior_six_run/provider_artifacts.json': {'bytes': 791, 'sha256': 'd259ed1b51f2e494898ceeab2a90430e554eb51e6177d45ec9dd746f3fef9d9e', 'git_blob': '57085a279df209edf387d64262ccd5b946d01182'}, 'prior_six_run/provider_jobs.json': {'bytes': 2072, 'sha256': '118b401c7d84e20c53a380312e11cc104e49312b8e1976e29d2dd281400ffe87', 'git_blob': '28089a84c47c32ba1aa86d6703f75c8de4723245'}, 'prior_six_run/provider_run.json': {'bytes': 13027, 'sha256': '06e9067a4d5c7ec620d86656c53f41f15bc60d545543fa71f851a55a05e6d5b6', 'git_blob': '44bd11d1b1272ecd8d2aababa1ccfad06ad31b94'}, 'prior_six_run/receipt.json': {'bytes': 28508, 'sha256': '041a38fe6982bc970eba219425b69e18a1cbab6373ec6c33499d54598545ada7', 'git_blob': '5b8b9632cc64f60112c923069f28deb7b193241e'}}
PRIOR_SIX_OUTCOME_SHA256 = '5478ad4ba39015f8264aa10c97c6ef4124c03192bfff7d4f64e484e4a1e90cec'
TARGET_REACHABLE_INPUTS = ['P196.Foundations.LychrelDigitSums', 'P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction', 'P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix', 'P196.Actual196NongrowthAdjacency.OuterElevenSupport']

class ZeroFourSelectiveFiveGate(reviewed.Gate):
    def frozen_json(self, name):
        data = self.packet_file(name).read_bytes()
        return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)

    def runtime_identity(self):
        return {'compiler_sha256':self.p['runtime']['compiler_sha256'],
                'checker_sha256':self.p['runtime']['checker_sha256'],
                'checker_commit':self.p['runtime']['checker_source_commit'],'toolchain':self.p['toolchain']}

    def preflight(self):
        require(self.p['schema']=='p196-r62-zero-four-selective-five-gate-v1' and
                self.p['repository']=='taco-jpg/p196-algorithm', 'fixed five-module selective zero-four scope')
        if self.p.get('source_freeze_status')!='FROZEN_REVIEWED_SOURCE_INPUTS':
            raise Hold('Final author source and full intended-type audit inputs are not frozen')
        require(self.p['module_count']==5 and self.p['endpoint_count']==5 and
                [r['module'] for r in self.p['modules']]==MODULES, 'five ordered frozen targets and five endpoints')
        require(self.p['resource_limits']==LIMITS and self.p['allowed_axioms']==ALLOWED_AXIOMS and
                self.p['whole_gate_wall_budget_seconds']==GATE_WALL_BUDGET_SECONDS and
                self.p['workflow_timeout_minutes']==360, 'unchanged native caps and axiom policy')
        require(file_sha(self.packet_file('reviewed_runner.py'))==REVIEWED_RUNNER_SHA256 and
                file_sha(self.packet_file('runtime_reuse.py'))=='ddcf8d8518789c86b4e333348c3eaf17576179557ec5aaed8f8648f78939c368' and
                file_sha(self.packet_file('lean_source.py'))=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764',
                'unchanged reviewed process/runtime/lexer implementations')
        require('controller.py' in self.p['prepared_files'], 'controller is pinned')
        for name,h in self.p['prepared_files'].items():
            require(file_sha(self.packet_file(name))==h, 'frozen file: '+name)
        require(self.p['dependency_compilations']==self.p['dependency_replays']==0, 'no dependency proof actions')
        self.validate_accepted_context()
        self.validate_support_acceptance()
        self.validate_foundation_original_acceptance()
        self.validate_accepted_mirror_reuse()
        self.validate_positive_acceptance()
        self.validate_original_six_outcome()
        require(self.p['workflow_file']==WORKFLOW_FILE and self.p['prior_run_scope']==
                {'workflow_file':WORKFLOW_FILE,'target_modules':MODULES} and
                self.p['prior_run_policy']=='HOLD_ON_ANY_PRIOR_RUN_PENDING_EXPLICIT_EVIDENCE_REVIEW',
                'new exact cohort has no inherited retry exception')
        require(self.p['accepted_dependency_pairs']==92 and self.p['accepted_extended_context_pairs']==396 and
                self.p['scope']['maximum_native_processes']==16 and
                self.p['scope']['complete_source_closure_count']==97 and
                self.p['scope']['new_modules']==5 and self.p['scope']['new_endpoints']==5,
                'fixed accepted input, source and native process inventories')
        require(self.frozen_json('targets.json')==self.p['modules'] and
                self.frozen_json('namespace_map.json')==NAMESPACES==self.p['namespace_map'],
                'explicit complete module interfaces and namespaces')
        for name,h in CHECKER_SELECTION_EVIDENCE_PINS.items():
            require(file_sha(self.packet_file(name))==h, 'original checker component-prefix evidence')
        self.sources={}
        audit_spec=self.frozen_json('intended_types.json')
        require(list(audit_spec['modules'])==MODULES, 'ordered full intended-type audit specifications')
        for i,row in enumerate(self.p['modules']):
            m=row['module'];data=self.packet_file(row['source_file']).read_bytes();source=data.decode();clean=strip_lean(source)
            require((len(data),digest(data))==SOURCE_PINS[m]==(row['source_bytes'],row['source_sha256']), 'exact author-frozen source')
            require(not list(banned_matches(clean)) and not list(meta_matches(clean)) and not re.search(r'\bsorryAx\b',clean), 'checked proof mechanisms')
            require(row['namespace']==NAMESPACES[m] and row['endpoints']==ENDPOINTS[m] and
                    row['imports']==imports(source), 'exact source interface')
            require(all(x not in MODULES or x in MODULES[:i] for x in row['imports']), 'new targets precede consumers')
            require(re.findall(r'^#print axioms (\S+)$',clean,re.M)==[x.removeprefix(row['namespace']+'.') for x in ENDPOINTS[m]],
                    'all exact source axiom prints')
            spec=audit_spec['modules'][m]
            require([a['endpoint'] for a in spec['assertions']]==ENDPOINTS[m] and
                    spec['source_sha256']==row['source_sha256'], 'source-bound complete intended types')
            require(spec['independently_reviewed'] and
                    spec['review_references']==[r[0] for r in TYPE_REVIEW_PINS[m]]==row['source_review_files'] and
                    all(file_sha(self.packet_file(name))==h for name,h in TYPE_REVIEW_PINS[m]),
                    'exact source and final-audit independent review chain')
            audit=self.packet_file(row['audit_file']).read_bytes()
            require(digest(audit)==row['audit_sha256']==spec['audit_sha256']==AUDIT_PINS[m], 'exact independently frozen full-type audit')
            require(imports(audit.decode())==[m], 'audit imports only its accepted target')
            aclean=strip_lean(audit.decode())
            require(not list(banned_matches(aclean)) and not list(meta_matches(aclean)) and not re.search(r'\bsorryAx\b',aclean),
                    'checked imported audit mechanisms')
            declarations=[x.strip() for x in re.findall(r'^example\b.*?(?=^example\b|^#print\b|^end\b|\Z)',aclean,re.M|re.S)]
            require(declarations==[a['declaration'].strip() for a in spec['assertions']] and
                    len(declarations)==len(ENDPOINTS[m]) and
                    re.findall(r'^#print axioms (\S+)$',aclean,re.M)==ENDPOINTS[m] and not re.search(r'^\s*#check\b',aclean,re.M),
                    'one exact complete intended-type assertion and axiom print per named endpoint')
            require(all(':=' in a['declaration'] and a['declaration'].count(a['endpoint'])==1 for a in spec['assertions']),
                    'each independently reviewed assertion directly names its endpoint')
            self.sources[m]=source
        selection=self.frozen_json('dependency_selection.json')
        original=self.prior_six_selection
        order=selection['dependency_order']
        require(selection['accepted_context_sha256']==CONTEXT_SHA256 and selection['dependency_count']==92 and
                order==original['dependency_order'] and len(order)==len(set(order))==92 and
                all(m in self.context_rows for m in order) and not set(MODULES)&set(order) and
                'P196.UniformSixRelaxationProbe.MirroredGrowthThreeTail' not in order,
                'retain exactly the original92 accepted input identities and order; no Growth input')
        self.rows={m:self.context_rows[m] for m in order}
        self.dependency_order=order
        self.dependencies=self.rows
        require({group:sum(r['group']==group for r in self.rows.values()) for group in
                 ['COHERENT128','ORIGINAL_SUPPORT_FOUR','ACTUAL_ACCEPTED_POSITIVE']}==
                {'COHERENT128':87,'ORIGINAL_SUPPORT_FOUR':4,'ACTUAL_ACCEPTED_POSITIVE':1}, 'exact source-bound retained groups')
        require(all(r['group'] in {'COHERENT128','ORIGINAL_SUPPORT_FOUR','ACTUAL_ACCEPTED_POSITIVE'}
                    for r in self.rows.values()), 'only the three exact accepted input groups')
        require([m for m in order if m!=POSITIVE_MODULE]==selection['accepted_mirror_old_order']==self.mirror_old_order,
                'all old91 identities and relative import order are reused unchanged')
        require(selection['restoration_order']==original['restoration_order']==self.mirror_old_order+[POSITIVE_MODULE] and
                selection['extended_context_count']==396 and selection['source_closure_count']==97 and
                selection['retained_source_graph_count']==97 and selection['target_order']==MODULES,
                'unchanged restoration order and explicit retained97 source graph')
        for retained_order in (order,selection['restoration_order']):
            prior=set()
            for m in retained_order:
                require(m not in prior and all(not c.startswith('P196.') or c in prior
                        for c in self.rows[m]['imports']), 'both original input orders remain closed and topological')
                prior.add(m)
            require(prior==set(self.rows), 'all92 retained input nodes covered once')
        node_imports={m:r['imports'] for m,r in self.rows.items()}
        node_imports.update({r['module']:r['imports'] for r in self.p['modules']})
        target_seen,target_active,target_order=set(),set(),[]
        def target_visit(m):
            if not m.startswith('P196.') or m in target_seen:return
            require(m in node_imports and m not in target_active, 'target-reachable source graph is closed and acyclic')
            target_active.add(m)
            for child in node_imports[m]:target_visit(child)
            target_active.remove(m);target_seen.add(m);target_order.append(m)
        for m in MODULES:target_visit(m)
        reachable=[m for m in target_order if m not in MODULES]
        unused=[m for m in order if m not in reachable]
        require(target_order==selection['target_reachable_source_order'] and len(target_order)==9 and
                reachable==selection['target_reachable_dependency_order']==TARGET_REACHABLE_INPUTS and len(reachable)==4 and
                selection['target_reachable_dependency_count']==self.p['scope']['target_reachable_dependency_count']==4 and
                selection['target_reachable_source_count']==self.p['scope']['target_reachable_source_count']==9 and
                unused==selection['retained_unused_by_targets'] and len(unused)==88 and
                selection['retained_unused_by_targets_count']==self.p['scope']['retained_unused_by_targets_count']==88,
                'truthful minimal target closure4/9 and distinct retained unused88 inputs')
        full_order=selection['complete_source_order']
        require(full_order==[m for m in original['complete_source_order']
                            if m!='P196.UniformSixRelaxationProbe.MirroredGrowthThreeTail'] and
                len(full_order)==len(set(full_order))==len(node_imports)==97 and
                set(full_order)==set(node_imports), 'original98 order minus Growth is exact retained97 graph')
        full_seen=set()
        for m in full_order:
            require(m not in full_seen and all(not c.startswith('P196.') or c in full_seen
                    for c in node_imports[m]), 'complete retained97 source graph is closed and topological')
            full_seen.add(m)
        require(all(m==n or not n.startswith(m+'.') for m in MODULES for n in full_seen),
                'each exact checker Name prefix selects only its new target across every retained old node')
        for m,row in self.rows.items():
            require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+',m) is not None, 'canonical module')
            for kind in ['lean','olean']:
                e=row[kind];prefix='sources/' if kind=='lean' else 'objects/'
                require(e['member']==prefix+m.replace('.','/')+'.'+kind and isinstance(e['bytes'],int) and e['bytes']>0 and
                        re.fullmatch('[0-9a-f]{64}',e['sha256']) is not None, 'canonical exact input member')
        self.report.update(local_source_and_acceptance_metadata_passed=True,recorded_accepted_context_pairs=396,recorded_prior_context_pairs=391,
            recorded_accepted_dependency_pairs=92,unused_context_pairs_not_materialized=304,
            accepted_dependency_tree_materialized=False,requested_endpoint_count=5,
            imported_audit_scope='Explicit complete intended-type assertions and exact named-endpoint axiom inventories',
            imported_full_type_assertions_requested=5,
            retained_source_graph_count=97,target_reachable_source_count=9,
            target_reachable_accepted_pairs=4,retained_inputs_unused_by_targets=88,
            target_reachable_accepted_modules=TARGET_REACHABLE_INPUTS)
        self.save()

    def validate_original_six_outcome(self):
        require(file_sha(self.packet_file('prior_six_outcome.json'))==PRIOR_SIX_OUTCOME_SHA256,
                'fixed original failed-cohort and accepted-prefix provenance')
        history=self.frozen_json('prior_six_outcome.json')
        require(history['roles']==PRIOR_SIX_PINS and
                history['permanent_archive_commit']=='14067ac22be86778899b2cb506ff10f754fc9336',
                'original151-member archive is permanently retained')
        for name,pin in PRIOR_SIX_PINS.items():
            data=self.packet_file(name).read_bytes()
            require(len(data)==pin['bytes'] and digest(data)==pin['sha256'] and
                    hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()==pin['git_blob'],
                    'byte-exact original six-cohort role: '+name)
        master=self.frozen_json('prior_six_run/receipt.json')
        oldpins=self.frozen_json('prior_six_run/pins.json')
        growth=self.frozen_json('prior_six_run/growth_module.json')
        failed=self.frozen_json('prior_six_run/failed_future_module.json')
        run=self.frozen_json('prior_six_run/provider_run.json')
        jobs=self.frozen_json('prior_six_run/provider_jobs.json')['jobs']
        artifacts=self.frozen_json('prior_six_run/provider_artifacts.json')['artifacts']
        growth_name='P196.UniformSixRelaxationProbe.MirroredGrowthThreeTail'
        failed_name='P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth'
        old_head='32c3e1af69027e70b685ac3401934e0a4888c4dc'
        require(run['id']==51709585794 and run['head_sha']==old_head and
                run['workflow_id']==467555029 and run['run_attempt']==1 and
                run['status']=='completed' and run['conclusion']=='failure',
                'actual original failed producer identity')
        require(len(jobs)==1 and jobs[0]['id']==159850304729 and jobs[0]['run_id']==run['id'] and
                jobs[0]['head_sha']==old_head and jobs[0]['status']=='completed' and jobs[0]['conclusion']=='failure',
                'actual original failed job')
        require(len(artifacts)==1 and artifacts[0]['id']==17818861833 and artifacts[0]['size_in_bytes']==3563777 and
                artifacts[0]['digest']=='sha256:b0c11115367b67190dfcb3987346c0d1eed61b45bb58eefb91c1e838f086a792' and
                artifacts[0]['workflow_run']['id']==run['id'] and artifacts[0]['workflow_run']['head_sha']==old_head,
                'actual original immutable ZIP identity; not downloaded again')
        require(master['workflow_run']==str(run['id']) and master['workflow_commit']==old_head and
                master['workflow_attempt']=='1' and master['status']=='FAILED' and
                master['accepted_endpoint_count']==0 and master['all_target_endpoints_verified'] is False and
                master['phase']=='02_ZeroFourFutureFourth_strict_compile' and
                master['completed_modules']==[growth_name] and master['target_modules']==[growth_name]+MODULES,
                'retain the original global FAILED count0 and exact accepted prefix')
        require(master['modules']==[growth,failed] and
                master['pins_sha256']==file_sha(self.packet_file('prior_six_run/pins.json')) and
                master['runner_sha256']==file_sha(self.packet_file('reference/original_six_controller.py.txt')) and
                master['reviewed_native_controller_sha256']==REVIEWED_RUNNER_SHA256 and
                oldpins['resource_limits']==self.p['resource_limits'] and oldpins['runtime']==self.p['runtime'],
                'original raw standalone module records, controller and same runtime bounds')
        require(growth['verified'] is True and growth['same_object'] is True and
                growth['imported_full_type_assertions'] is True and growth['imported_type_assertion_count']==2 and
                growth['dependency_bytes_unchanged'] is True and
                growth['object_sha256_before_replay']==growth['object_sha256_after_replay']==
                growth['object_sha256_after_audit']=='e085579a6e724bba0b9cf0bcb84d0dabfb100dd5c07b80d9657ffc9e8675e718' and
                all(s['status']=='PASSED' and s['exit_code']==0 for s in growth['stages'].values()),
                'only historical Growth2 acceptance; no new import or proof action')
        require(failed['verified'] is False and failed['status']=='FAILED' and
                failed['object_present_at_exit'] is False and failed['partial_object_preserved'] is False and
                failed['stages']['strict_compile']['exit_code']==1 and
                failed['stages']['official_same_object_replay']['process_started'] is False and
                failed['stages']['imported_endpoint_audit']['process_started'] is False and
                failed['source_sha256']==file_sha(self.packet_file('prior_six_run/failed_future_source.lean.txt'))==
                '75a148e136228b2f4884105334b6f77438fa024805ca46dab07e77d46fe7ac12' and
                failed['stages']['strict_compile']['log_sha256']==file_sha(self.packet_file('prior_six_run/failed_compile.log')),
                'original first zero-four failure has no object or accepted endpoint')
        require(master['native_processes_started']==5 and master['target_compilations']==2 and
                master['target_replays']==master['imported_audits']==1 and
                master['dependency_compilations']==master['dependency_replays']==0 and
                master.get('dependency_bytes_unchanged') is not True,
                'actual original partial counts; no invented final global postcheck')
        self.prior_six_selection=self.frozen_json('prior_six_run/dependency_selection.json')
        require(self.prior_six_selection['dependency_count']==92 and
                self.prior_six_selection['source_closure_count']==98 and
                self.prior_six_selection['target_order']==[growth_name]+MODULES and
                history['current_continuation']['target_modules']==MODULES and
                history['current_continuation']['prior_run_exception_granted'] is False and
                history['current_continuation']['growth_added_to_inputs'] is False,
                'selective continuation retains old92 without Growth or a prior-run exception')
        self.report['prior_six_original_outcome']={
            'checkpoint':history['permanent_archive_commit'],'run':run['id'],'job':jobs[0]['id'],
            'artifact':artifacts[0]['id'],'head':old_head,'original_status':'FAILED',
            'original_global_accepted_endpoint_count':0,'accepted_prefix_modules':[growth_name],
            'accepted_prefix_endpoints':2,'growth_imported_or_reexecuted':False,
            'failed_module':failed_name,'failed_object_present':False,
            'later_targets_unattempted':MODULES[1:],'prior_run_exception':False,
            'global_post_failure_checksum_claimed':False,'raw_original_records_rewritten':False}

    def validate_accepted_context(self):
        require(file_sha(self.packet_file('accepted_context_manifest.json.gz'))==CONTEXT_SHA256, 'unchanged accepted391 manifest')
        require(file_sha(self.packet_file('evidence/accepted_three_receipt.json'))==ACCEPTED_RECEIPT_SHA256 and
                file_sha(self.packet_file('evidence/accepted_three_pins.json'))==ACCEPTED_PINS_SHA256,
                'exact permanent original accepted run evidence')
        prior=self.frozen_json('evidence/accepted_three_receipt.json')
        pins=self.frozen_json('evidence/accepted_three_pins.json')
        require(prior['status']=='THREE_PERIODIC_CONSUMERS_NINE_ENDPOINTS_PASSED' and
                str(prior['workflow_run'])=='51668830869' and str(prior['workflow_attempt'])=='1' and
                prior['workflow_commit']=='084957e594ce9c2badfc2e85b574f01dc388042b' and
                prior['accepted_endpoint_count']==9 and prior['all_target_endpoints_verified'] and
                prior['verified_dependency_pairs']==391 and prior['dependency_bytes_unchanged'] and
                prior['dependency_compilations']==prior['dependency_replays']==0 and
                prior['pins_sha256']==ACCEPTED_PINS_SHA256, 'actual accepted3/9 and unchanged391 inputs')
        require(len(prior['modules'])==3 and all(r['verified'] and r['same_object'] and
                r['source_unchanged'] and r['dependency_bytes_unchanged'] and
                r['object_sha256_before_replay']==r['object_sha256_after_replay']==r['object_sha256_after_audit']
                for r in prior['modules']), 'original accepted same-object receipts')
        require(pins['dependency_manifest_sha256']==pins['prepared_files']['dependency_manifest.json.gz']==CONTEXT_SHA256 and
                pins['accepted_dependency_pairs']==391 and
                self.p['runtime']==pins['runtime'] and self.p['compiler_version']==pins['compiler_version'] and
                self.p['toolchain']==pins['toolchain']=='leanprover/lean4:v4.19.0' and
                self.p['resource_limits']==pins['resource_limits'] and
                self.p['reviewed_runner_provenance']==pins['reviewed_runner_provenance'], 'same original map/runtime/process policy')
        self.manifest=self.frozen_json('accepted_context_manifest.json.gz')
        self.context_rows=self.manifest['dependencies']
        require(len(self.context_rows)==391 and self.manifest['counts']['accepted_pairs']==391 and
                len(self.manifest['dependency_order'])==391 and set(self.manifest['dependency_order'])==set(self.context_rows) and
                not self.manifest['identity_conflicts'] and not self.manifest['missing_accepted_dependency_pairs'],
                'unchanged complete accepted input registry')
        self.report['accepted_proof_reuse']={'original_commit':'4de0ca2e68cb989cfdfb6885c99d12177bf5fb15',
            'original_run':51668830869,'original_context_pairs':391,'selected_pairs':87,
            'original_receipt_sha256':ACCEPTED_RECEIPT_SHA256,'original_pins_sha256':ACCEPTED_PINS_SHA256,
            'original_context_sha256':CONTEXT_SHA256,'dependency_compilations':0,'dependency_replays':0,
            'original_receipts_rewritten':False,'prior_imported_full_type_checks_claimed':False,
            'inherited_qualification':self.manifest['qualification']}

    def validate_support_acceptance(self):
        require(file_sha(self.packet_file('support_transport.json'))==self.p['support_transport_sha256'],
                'exact original Support transport metadata')
        transport=self.frozen_json('support_transport.json')
        require(transport['schema']=='p196-r62-original-support-four-pair-transport-v1' and
                transport['archive']==SUPPORT_ARCHIVE and transport['new_native_calls']==0 and
                not transport['archive_bytes_recovered_during_preparation'] and
                not transport['original_receipts_rewritten'], 'immutable original carrier; metadata-only preparation')
        for name,h in SUPPORT_EVIDENCE_PINS.items():
            require(file_sha(self.packet_file(name))==h, 'exact original Support receipt: '+name)
        original=self.frozen_json('support_evidence/four_pair_delta.json')
        handoff=self.frozen_json('support_evidence/accepted_carrier_handoff.json')
        sums=self.frozen_json('support_evidence/SHA256SUMS.json')
        selection=self.frozen_json('support_evidence/archive_selection.json')
        acceptance=self.frozen_json('support_evidence/acceptance.json')
        official=self.frozen_json('support_evidence/verification.json')
        intake=self.frozen_json('support_evidence/import-intake.json')
        incoming=self.frozen_json('support_evidence/incoming-acceptance.json')
        prefix=self.frozen_json('support_evidence/dependency-acceptance.json')
        prebuilt=self.frozen_json('support_evidence/prebuilt-progress.json')
        checker=self.frozen_json('support_evidence/official-checker-identity.json')
        require(handoff['archive_locator']==selection['archive_locator']==SUPPORT_ARCHIVE and
                handoff['actual_run']==51668700440 and handoff['attempt']==1 and
                handoff['verification_mode']=='changed' and handoff['native_calls']==handoff['old_proof_replays']==0 and
                selection['archive_materialized_by_this_intake'] is False and
                selection['member_count']==len(selection['members'])==41 and
                sum(e['bytes'] for e in selection['members'].values())==selection['selected_uncompressed_bytes'],
                'source-bound original carrier intake without reconstructed acceptance')
        require(set(transport['dependencies'])==set(original)==set(SUPPORT_KEYS) and
                not set(original)&set(self.context_rows), 'exact four additional input names; no overlap')
        require(acceptance['status']=='passed' and
                acceptance['source_commit']==official['source_commit']=='7ddb93b2069664517a3324249e8b98f556d5a933' and
                official['status']=='passed' and official['mode']=='changed' and not official['errors'] and
                official['toolchain']==self.p['toolchain'] and official['compiler_version']==self.p['compiler_version'] and
                set(official['allowed_axioms'])==set(ALLOWED_AXIOMS) and
                all(official['phases'][phase]['status']=='passed' for phase in ['rules','build','kernel_replay','axioms']),
                'original successful changed-module verification, not full-project verification')
        replay=official['phases']['kernel_replay']
        require(official['phases']['build']['returncode']==0 and official['phases']['build']['selected_module_count']==4 and
                replay['requested_replay_count']==replay['module_count']==4 and replay['incomplete_count']==0 and
                replay['accepted_module_keys']==acceptance['target_keys'] and
                official['phases']['axioms']['endpoint_entries_checked']==11 and
                official['endpoint_audits']['Actual196OuterElevenSupport']['observed_axioms']==acceptance['axioms'] and
                set(acceptance['endpoints'])==set(acceptance['axioms']) and
                all(set(xs)<=set(ALLOWED_AXIOMS) for xs in acceptance['axioms'].values()),
                'original target replay keys and exact named-endpoint axiom scope')
        verifier=self.packet_file('support_evidence/original_verify.py.txt').read_bytes()
        require(digest(verifier)==official['verification_script_sha256']==
                '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9' and
                transport['replay_key_function_source'] in verifier.decode(),
                'unaltered original replay-key serialization source; never executed')
        require(checker['toolchain']==self.p['toolchain'] and checker['tracked_tree_clean'] and
                checker['source_commit']==self.p['runtime']['checker_source_commit'] and
                checker['executable_sha256']==self.p['runtime']['checker_sha256'],
                'original official checker identity agrees with reused runtime')
        foundation='P196.Foundations.LychrelDigitSums'
        prefix_module='P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction'
        incoming_module='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
        support='P196.Actual196NongrowthAdjacency.OuterElevenSupport'
        require(acceptance['reused_import_keys']=={m:SUPPORT_KEYS[m] for m in [foundation,prefix_module,incoming_module]} and
                acceptance['target_keys'][support]==SUPPORT_KEYS[support] and
                incoming['status']=='passed' and incoming['target_key']==SUPPORT_KEYS[incoming_module] and
                incoming['foundation_key']==SUPPORT_KEYS[foundation] and incoming['prefix_key']==SUPPORT_KEYS[prefix_module] and
                prefix['status']=='freshly-checked-regeneration' and prefix['prefix_key']==SUPPORT_KEYS[prefix_module] and
                not prefix['ledger_manually_changed'] and prefix['new_mathematical_credit']==0,
                'original prerequisite acceptance keys, without a new Foundation receipt')
        require(intake['status']=='passed' and intake['old_modules_built']==intake['old_modules_replayed']==[] and
                not intake['ledger_manually_changed'] and intake['original_ledger_sha256']==
                sums['original-kernel-replay-ok.json']['sha256'] and
                prebuilt['status']=='compiled-pending-replay' and not prebuilt['native_acceptance'] and
                prebuilt['official_replay_and_endpoint_audit_required'] and
                prebuilt['object_trace_keys'][support]==SUPPORT_KEYS[support],
                'historical pending build remains historical; later acceptance is the qualifying record')
        for name,e in transport['evidence_files'].items():
            b=self.packet_file(name).read_bytes()
            require(len(b)==e['bytes'] and digest(b)==e['sha256'], 'unchanged raw receipt bytes')
            if e.get('archive_member'):
                require(sums[e['archive_member']]=={'bytes':len(b),'sha256':digest(b)},
                        'receipt bytes match the original archive member')
        for member,e in selection['members'].items():
            require(sums[member]==e, 'selected member bound to original SHA256SUMS')
        for module,row in transport['dependencies'].items():
            old=original[module]
            require(row['module']==module and row['group']==old['group']=='ORIGINAL_SUPPORT_FOUR' and
                    row['imports']==old['imports'] and row['accepted_key']==old['accepted_key']==SUPPORT_KEYS[module] and
                    row['archive_locator']==old['archive_locator']==SUPPORT_ARCHIVE and
                    row['acceptance']==old['acceptance'] and row['trace']==old['trace'],
                    'unaltered original four-pair identities and provenance')
            for kind,prefix_name in [('lean','sources/'),('olean','objects/')]:
                expected={**old[kind],'archive_member':old[kind]['member'],
                          'member':prefix_name+module.replace('.','/')+'.'+kind}
                require(row[kind]==expected and
                        sums[old[kind]['member']]=={'bytes':old[kind]['bytes'],'sha256':old[kind]['sha256']},
                        'original member maps to one canonical source/object destination')
            require(sums[row['trace']['member']]=={'bytes':row['trace']['bytes'],'sha256':row['trace']['sha256']},
                    'original trace identity')
            source=self.packet_file(row['source_file']).read_bytes()
            require(len(source)==row['lean']['bytes'] and digest(source)==row['lean']['sha256']==
                    official['source_modules_sha256'][module] and imports(source.decode())==row['imports'] and
                    hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()==row['lean']['git_blob'],
                    'exact original source bytes and dependency imports')
            if module==support:
                require(acceptance['source_modules_sha256'][module]==row['lean']['sha256'] and
                        prebuilt['source_modules_sha256'][module]==row['lean']['sha256'], 'accepted Support source binding')
                restored=prebuilt['restored_files']
            else:
                restored=intake['restored_files']
            for kind in ['olean','trace']:
                member=old[kind]['member'].removeprefix('actual-files/')
                require(restored[member]=={'bytes':old[kind]['bytes'],'sha256':old[kind]['sha256']},
                        'original restored object/trace facets')
            if module==prefix_module:
                require(prefix['source_sha256']==row['lean']['sha256'] and
                        prefix['object_sha256']==row['olean']['sha256'] and
                        prefix['trace_sha256']==row['trace']['sha256'], 'original Prefix receipt binding')
            if module==incoming_module:
                require(incoming['source_sha256']==row['lean']['sha256'], 'original Incoming source receipt')
            self.context_rows[module]=row
        require(len(self.context_rows)==395, 'original391 plus exactly four accepted inputs')
        self.support_transport,self.support_sums,self.support_selection=transport,sums,selection
        self.report['support_input_reuse']={
            'original_commit':SUPPORT_ARCHIVE['ref'],'original_run':51668700440,'original_mode':'changed',
            'new_pairs':4,'source_object_archive_materialized':False,'old_proof_compilations':0,'old_proof_replays':0,
            'earlier_prebuilt_status':'compiled-pending-replay','earlier_prebuilt_native_acceptance':False,
            'later_original_target_acceptance':'passed','original_receipts_rewritten':False,
            'foundation_original_key_and_ledger_reference_only':True,
            'transport_preparation_limitation':'Normal fetch_file encoding=base64 returned Transport closed twice; no archive bytes recovered locally',
            'qualification':handoff['qualifications']}

    def validate_foundation_original_acceptance(self):
        transport=self.frozen_json('foundation_original_transport.json')
        require(file_sha(self.packet_file('foundation_original_transport.json'))==
                self.p['foundation_original_transport_sha256'], 'exact original Foundation evidence transport')
        require(transport['schema']=='p196-r62-original-foundation-A6-and-92af-binding-v1' and
                transport['new_native_calls']==0 and not transport['original_records_rewritten'],
                'original Foundation acceptance is reused without a new proof action')
        for name,h in FOUNDATION_EVIDENCE_PINS.items():
            data=self.packet_file(name).read_bytes(); entry=transport['files'][name]
            require(digest(data)==h==entry['sha256'] and len(data)==entry['bytes'] and
                    hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==entry['git_blob'],
                    'exact original Foundation evidence bytes and Git identity')
        foundation='P196.Foundations.LychrelDigitSums'
        incoming='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
        ledger=self.frozen_json('foundation_evidence/kernel-replay-ok.json')
        binding=self.frozen_json('foundation_evidence/native_replay_ledger_binding.json')
        manifest=self.frozen_json('foundation_evidence/manifest.json')
        report=self.frozen_json('foundation_evidence/verification.json')
        original=self.frozen_json('foundation_evidence/original_92af_verification.json')
        recovery=self.frozen_json('foundation_evidence/original_recovery_receipt.json')
        toolchain=self.packet_file('foundation_evidence/lean/lean-toolchain').read_bytes()
        require(toolchain.decode().strip()==self.p['toolchain'] and len(ledger)==6981 and
                ledger[foundation]==SUPPORT_KEYS[foundation], 'genuine original A6 Foundation ledger entry')
        require(binding=={
            'accepted_selected_modules':16,'entries_created_or_modified':False,
            'ledger_sha256':'5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09',
            'report_sha256':'b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81',
            'run_id':'51635700482','source_commit':'b22aec9e3fb24a372f956535e3ce1804ea1648ae',
            'status':'EXACT_OFFICIAL_LEDGER_COPY'}, 'unchanged original A6 ledger/report binding')
        require(report['status']=='passed' and not report['errors'] and
                report['source_commit']==binding['source_commit'] and
                report['toolchain']==self.p['toolchain'] and
                report['compiler_version']==self.p['compiler_version'] and
                report['verification_script_sha256']==
                '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
                'original A6 report identity and unchanged canonical verifier')
        selected=report['phases']['kernel_replay']
        require(selected['status']=='passed' and not selected['errors'] and
                selected['module_count']==16 and selected['requested_replay_count']==15 and
                selected['accepted_unchanged_count']==1 and selected['incomplete_count']==0 and
                len(selected['accepted_module_keys'])==16 and
                all(ledger[m]==key for m,key in selected['accepted_module_keys'].items()) and
                foundation not in selected['accepted_module_keys'] and
                foundation not in report['requested_build_modules'],
                'A6 selected sixteen remain distinct from inherited Foundation acceptance')
        require(original['status']=='passed' and original['mode']=='full' and not original['errors'] and
                original['source_commit']=='92af573a93dc23479019fd189ca711318fb086a1' and
                original['toolchain']==self.p['toolchain'] and
                original['compiler_version']==self.p['compiler_version'] and
                original['verification_script_sha256']==report['verification_script_sha256'] and
                foundation in original['requested_build_modules'] and
                all(original['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms']),
                'genuine original full report explicitly selected Foundation')
        original_replay=original['phases']['kernel_replay']
        require(not original_replay['errors'] and original_replay['incomplete_count']==0 and
                original_replay['module_count']==6784 and original_replay['requested_replay_count']==463 and
                original_replay['accepted_unchanged_count']==6321 and
                original_replay['accepted_module_keys'][foundation]==ledger[foundation],
                'original 92af accepted Foundation key, without claiming its replay was fresh in that run')
        require(manifest['source_commit']==manifest['github_sha']==manifest['report_source_commit']==binding['source_commit'] and
                manifest['run_id']==binding['run_id'] and manifest['run_attempt']=='1' and
                manifest['gate_status']==manifest['reported_gate_status']=='passed' and
                manifest['report_sha256']==binding['report_sha256'] and
                manifest['toolchain']==self.p['toolchain'] and
                manifest['toolchain_file_sha256']==digest(toolchain), 'original A6 manifest identity')
        candidates=[r for r in manifest['modules'] if r['module']==foundation]
        require(len(candidates)==1, 'exactly one original Foundation manifest record')
        old=candidates[0]; row=self.context_rows[foundation]
        require(old['computed_kernel_key']==row['accepted_key']==ledger[foundation] and
                old['current_gate_kernel_acceptance'] is False and old['selected_by_report'] is False and
                old['reported_kernel_key'] is None and old['fresh_replay_status']=='not_claimed' and
                old['verification_status']=='present_unselected_cache_object' and
                old['source_matches_report'] is True and old['imports']==[] and
                [m for m in row['imports'] if m.startswith('P196.')]==old['imports'] and
                row['imports']==['Std'],
                'preserve original unselected A6 cache qualification')
        files={x['path']:x for x in old['files']}
        for kind, suffix in [('lean','.lean'),('olean','.olean'),('trace','.trace')]:
            path='lean/P196/Foundations/LychrelDigitSums'+suffix
            require(files[path]=={'path':path,'bytes':row[kind]['bytes'],'sha256':row[kind]['sha256']},
                    'A6 and Support exact Foundation source/object/trace identities agree')
        require(report['source_modules_sha256'][foundation]==original['source_modules_sha256'][foundation]==
                old['source_sha256']==row['lean']['sha256'] and old['olean_sha256']==row['olean']['sha256'],
                'both original reports bind the same Foundation source and object identity')
        require(self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.lean').read_bytes()==
                self.packet_file(row['source_file']).read_bytes() and
                file_sha(self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.trace'))==
                row['trace']['sha256'], 'exact original A6 source and trace retained')
        require(recovery['actual_run']==51635700482 and recovery['artifact_id']==17788453198 and
                recovery['archive_sha256']=='a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1' and
                recovery['archive_bytes']==22153212 and recovery['archive_members']==426 and
                recovery['computed_original_object_trace_key']==recovery['foundation_original_ledger_key']==ledger[foundation] and
                recovery['foundation_is_fresh_target_of_A6'] is False and
                recovery['new_native_calls']==recovery['new_mathematical_credit']==0 and
                recovery['original_ledger_rewritten'] is False, 'data-only exact original A6 artifact recovery')
        one_target=self.packet_file('foundation_evidence/original_incoming_only_ledger.json').read_bytes()
        require(digest(one_target)==self.support_sums['original-kernel-replay-ok.json']['sha256'] and
                len(one_target)==self.support_sums['original-kernel-replay-ok.json']['bytes'] and
                json.loads(one_target)=={incoming:SUPPORT_KEYS[incoming]},
                'original Incoming ledger remains one-target evidence without a Foundation insertion')
        self.foundation_original_key=ledger[foundation]
        self.report['support_input_reuse'].update(
            foundation_original_key_and_ledger_reference_only=False,
            foundation_acceptance={
                'status':'ORIGINAL_92AF_REPORT_AND_INHERITED_A6_LEDGER_BOUND',
                'original_report_source':'92af573a93dc23479019fd189ca711318fb086a1',
                'original_report_sha256':digest(self.packet_file('foundation_evidence/original_92af_verification.json').read_bytes()),
                'A6_run':51635700482,'A6_source':binding['source_commit'],
                'A6_ledger_sha256':binding['ledger_sha256'],'key':ledger[foundation],
                'fresh_replay_in_A6_claimed':False,'fresh_replay_in_92af_claimed':False,
                'new_native_actions':0,'original_ledgers_rewritten':False})
        self.save()

    def restore_support_inputs(self):
        archive=self.fetch_blob(SUPPORT_ARCHIVE,'original immutable Support evidence archive')
        archive_path=self.work/'original_support_actual_evidence.tar.gz'
        with archive_path.open('xb') as out:out.write(archive)
        selected=self.support_selection['members']
        expected=self.support_sums
        seen,captured=set(),{}
        manifest_bytes=self.packet_file('support_evidence/SHA256SUMS.json').read_bytes()
        with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tf:
            for member in tf:
                parts=Path(member.name).parts
                require(not member.name.startswith('/') and '..' not in parts,
                        'only safe relative original archive paths')
                name=Path(member.name).as_posix()
                if member.isdir():continue
                require(member.isfile() and not member.issym() and not member.islnk() and
                        name not in seen and (name in expected or name=='SHA256SUMS.json'),
                        'only exact regular original Support members; no duplicates')
                spec=expected.get(name,{'bytes':len(manifest_bytes),'sha256':digest(manifest_bytes)})
                require(member.size==spec['bytes'], 'original Support member size')
                b=tf.extractfile(member).read()
                require(len(b)==spec['bytes'] and digest(b)==spec['sha256'],
                        'every original Support archive member hash')
                if name=='SHA256SUMS.json':require(b==manifest_bytes, 'unchanged original archive manifest')
                if name in selected:captured[name]=b
                seen.add(name)
        require(seen-{'SHA256SUMS.json'}==set(expected) and set(captured)==set(selected),
                'whole original member inventory and all exact selected bytes verified')
        for name,e in self.support_transport['evidence_files'].items():
            member=e.get('archive_member')
            if member in captured:
                require(captured[member]==self.packet_file(name).read_bytes(),
                        'restored original evidence equals frozen raw receipt')
        foundation='P196.Foundations.LychrelDigitSums'
        support='P196.Actual196NongrowthAdjacency.OuterElevenSupport'
        original_ledger=json.loads(captured['original-kernel-replay-ok.json'])
        actual_ledger=json.loads(captured['actual-kernel-replay-ok.json'])
        incoming='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
        require(captured['original-kernel-replay-ok.json']==
                self.packet_file('foundation_evidence/original_incoming_only_ledger.json').read_bytes() and
                original_ledger=={incoming:SUPPORT_KEYS[incoming]} and
                actual_ledger[support]==SUPPORT_KEYS[support],
                'original Incoming-only ledger and later actual Support ledger retain distinct scopes')
        foundation_row=self.context_rows[foundation]
        require(captured[foundation_row['lean']['archive_member']]==
                self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.lean').read_bytes() and
                captured[foundation_row['trace']['member']]==
                self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.trace').read_bytes(),
                'Support materialization retains exact original A6 Foundation source and trace')
        original_keys={}
        for module in self.dependency_order:
            row=self.rows[module]
            if row['group']!='ORIGINAL_SUPPORT_FOUR':continue
            source=captured[row['lean']['archive_member']]
            obj=captured[row['olean']['archive_member']]
            trace=captured[row['trace']['member']]
            require(source==self.packet_file(row['source_file']).read_bytes() and
                    imports(source.decode())==row['imports'], 'same original source before materialization')
            h=hashlib.sha256(self.p['toolchain'].strip().encode());h.update(obj);h.update(trace)
            require(h.hexdigest()==row['accepted_key']==SUPPORT_KEYS[module],
                    'original accepted replay key from exact old object and trace; no replay')
            if module==foundation:
                require(h.hexdigest()==self.foundation_original_key,
                        'restored Foundation object and trace match original92af/A6 acceptance')
            original_keys[module]=h.hexdigest()
            self.save_dependency_file(row['lean'],source)
            self.save_dependency_file(row['olean'],obj)
            self.source_map[module]=source.decode()
            self.report['restored_dependency_pairs']+=1
        evidence_root=self.output/'reused_support_original_evidence'
        for member,b in captured.items():
            if member.startswith('actual-files/'):continue
            dest=evidence_root/member;dest.parent.mkdir(parents=True,exist_ok=True)
            require(not dest.exists(), 'original evidence is never overwritten')
            dest.write_bytes(b)
        self.report['support_input_reuse'].update(
            source_object_archive_materialized=True,archive_sha256=digest(archive),
            original_archive_file_count=len(seen),selected_original_member_count=len(captured),
            actual_original_keys=original_keys,old_proof_compilations=0,old_proof_replays=0)
        self.save()

    def validate_accepted_mirror_reuse(self):
        reuse=self.frozen_json('mirror_input_reuse.json')
        require(reuse['schema']=='p196-r62-accepted-mirror91-input-provenance-v1' and
                reuse['checkpoint']=='151977b72ef88ec932808c542bdb31602bb6bef4' and
                reuse['run']==51698562056 and reuse['new_native_actions']==0 and
                reuse['original_receipts_rewritten'] is False, 'original accepted Mirror input provenance')
        for role,e in MIRROR_REUSE_PINS.items():
            require(reuse['roles'][role]==e, 'frozen original Mirror locator')
            b=self.packet_file(e['file']).read_bytes()
            require(len(b)==e['bytes'] and digest(b)==e['sha256'] and
                    hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==e['git_blob'],
                    'original Mirror evidence bytes')
        prior=self.frozen_json(reuse['roles']['receipt']['file'])
        pins=self.frozen_json(reuse['roles']['pins']['file'])
        selection=self.frozen_json(reuse['roles']['selection']['file'])
        require(prior['status']=='MIRRORED_OUTER_THREE_TWO_ENDPOINTS_PASSED' and
                str(prior['workflow_run'])=='51698562056' and str(prior['workflow_attempt'])=='1' and
                prior['workflow_commit']==reuse['source_commit']=='8cc2eed342e6190c96767847b04695cfd1dd0305' and
                prior['all_target_endpoints_verified'] and prior['accepted_endpoint_count']==2 and
                prior['dependency_bytes_unchanged'] and prior['verified_dependency_pairs']==91 and
                prior['restored_dependency_pairs']==91 and
                prior['dependency_compilations']==prior['dependency_replays']==0 and
                prior['pins_sha256']==reuse['roles']['pins']['sha256'],
                'actual accepted Mirror cohort and original unchanged91 inputs')
        require(len(prior['modules'])==2 and all(r['verified'] and r['same_object'] and
                r['source_unchanged'] and r['dependency_bytes_unchanged'] and
                r['object_sha256_before_replay']==r['object_sha256_after_replay']==r['object_sha256_after_audit']
                for r in prior['modules']), 'preserved actual earlier consumer records')
        require(pins['runtime']==self.p['runtime'] and pins['resource_limits']==LIMITS and
                pins['reviewed_runner_provenance']==self.p['reviewed_runner_provenance'] and
                pins['toolchain']==self.p['toolchain'] and pins['accepted_dependency_pairs']==91 and
                pins['accepted_extended_context_pairs']==395 and
                pins['prepared_files']['accepted_context_manifest.json.gz']==CONTEXT_SHA256 and
                pins['support_transport_sha256']==self.p['support_transport_sha256'] and
                pins['foundation_original_transport_sha256']==self.p['foundation_original_transport_sha256'],
                'same exact old accepted context, Support and original Foundation carriers')
        require(selection['dependency_count']==91 and len(selection['dependency_order'])==91 and
                len(set(selection['dependency_order']))==91 and selection['group_counts']==
                {'COHERENT128':87,'ORIGINAL_SUPPORT_FOUR':4} and
                selection['accepted_context_sha256']==CONTEXT_SHA256 and
                all(m in self.context_rows for m in selection['dependency_order']),
                'original accepted91 selection retained')
        self.mirror_old_order=selection['dependency_order']
        self.report['accepted_mirror_input_reuse']={
            'checkpoint':reuse['checkpoint'],'run':51698562056,'selected_old_pairs':91,
            'original_receipt_sha256':reuse['roles']['receipt']['sha256'],
            'original_pins_sha256':reuse['roles']['pins']['sha256'],
            'original_zero_native_failure':prior['reviewed_prior_failure'],
            'new_compilations':0,'new_replays':0,'original_receipts_rewritten':False}

    def validate_positive_acceptance(self):
        transport=self.frozen_json('positive_transport.json')
        require(file_sha(self.packet_file('positive_transport.json'))==self.p['positive_transport_sha256'] and
                transport['schema']=='p196-r62-accepted-positive-input-transport-v1' and
                transport['checkpoint']=='ad99ed07eb706aa82d3324df823db17462e40e18' and
                transport['producer']==POSITIVE_PRODUCER and transport['new_native_actions']==0 and
                transport['raw_original_records_rewritten'] is False and transport['canonical_module_key'] is None,
                'genuine original accepted Positive input, without a fabricated canonical key')
        require(transport['roles']==POSITIVE_ROLE_PINS, 'exact original Positive evidence roles')
        for role,e in POSITIVE_ROLE_PINS.items():
            b=self.packet_file(e['file']).read_bytes()
            require(len(b)==e['bytes'] and digest(b)==e['sha256'] and
                    hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==e['git_blob'],
                    'unchanged original Positive bytes: '+role)
        def raw(role): return self.packet_file(POSITIVE_ROLE_PINS[role]['file']).read_bytes()
        def obj(role): return json.loads(raw(role))
        prior,record,pins=obj('master_receipt'),obj('module_receipt'),obj('released_pins')
        require(prior['status']=='MIRRORED_NONGROWTH_THREE_TAIL_ONE_ENDPOINT_PASSED' and
                str(prior['workflow_run'])=='51702302839' and str(prior['workflow_attempt'])=='1' and
                prior['workflow_commit']=='11677ef8fb78aca6b14a46a4aae36245de48f4a0' and
                prior['completed_modules']==prior['target_modules']==[POSITIVE_MODULE] and
                prior['modules']==[record] and prior['all_target_endpoints_verified'] and
                prior['accepted_endpoint_count']==prior['imported_full_type_assertions_verified']==1 and
                prior['target_compilations']==prior['target_replays']==prior['imported_audits']==1 and
                prior['native_processes_started']==4 and len(prior['steps'])==4 and
                prior['verified_dependency_pairs']==prior['restored_dependency_pairs']==88 and
                prior['recorded_accepted_context_pairs']==395 and
                prior['dependency_bytes_unchanged'] and prior['dependency_compilations']==prior['dependency_replays']==0,
                'actual accepted one-module Positive producer and unchanged old88 inputs')
        require(prior['pins_sha256']==POSITIVE_ROLE_PINS['released_pins']['sha256'] and
                prior['runner_sha256']==POSITIVE_ROLE_PINS['original_controller']['sha256'] and
                prior['reviewed_native_controller_sha256']==REVIEWED_RUNNER_SHA256 and
                pins['prepared_files']['controller.py']==prior['runner_sha256'] and
                pins['prepared_files']['reviewed_runner.py']==REVIEWED_RUNNER_SHA256 and
                pins['prepared_files']['accepted_context_manifest.json.gz']==CONTEXT_SHA256 and
                pins['runtime']==self.p['runtime'] and pins['toolchain']==self.p['toolchain'] and
                pins['compiler_version']==self.p['compiler_version'] and pins['resource_limits']==LIMITS and
                pins['whole_gate_wall_budget_seconds']==GATE_WALL_BUDGET_SECONDS and
                pins['reviewed_runner_provenance']==self.p['reviewed_runner_provenance'] and
                pins['support_transport_sha256']==self.p['support_transport_sha256'] and
                pins['foundation_original_transport_sha256']==self.p['foundation_original_transport_sha256'] and
                pins['accepted_dependency_pairs']==88 and pins['accepted_extended_context_pairs']==395,
                'original same runtime, exact context and inherited acceptance carriers')
        require(record['module']==POSITIVE_MODULE and record['expected_endpoints']==[POSITIVE_ENDPOINT] and
                record['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED' and
                record['verified'] and record['same_object'] and record['source_unchanged'] and
                record['dependency_bytes_unchanged'] and record['imported_full_type_assertions'] and
                record['imported_type_assertion_count']==1 and record['object_present_at_exit'] and
                record['source_present_at_exit'] and not record['partial_object_preserved'] and
                record['source_sha256']==POSITIVE_SOURCE[1] and record['object_bytes']==POSITIVE_OBJECT[0] and
                record['object_sha256_before_replay']==record['object_sha256_after_replay']==
                record['object_sha256_after_audit']==POSITIVE_OBJECT[1] and
                record['imported_audit_source_sha256']==POSITIVE_ROLE_PINS['full_type_audit']['sha256'],
                'same source and same exact accepted object through all three original stages')
        require((len(raw('source')),digest(raw('source')))==POSITIVE_SOURCE and
                (len(raw('object')),digest(raw('object')))==POSITIVE_OBJECT and
                record['source_at_exit']['sha256']==POSITIVE_SOURCE[1] and
                record['object_at_exit']['sha256']==POSITIVE_OBJECT[1] and
                record['source_at_exit']['bytes']==POSITIVE_SOURCE[0] and
                record['object_at_exit']['bytes']==POSITIVE_OBJECT[0],
                'the original source/object payloads are retained, not reconstructed')
        roles=['runtime_identity_log','strict_compile_log','official_same_object_replay_log','imported_endpoint_audit_log']
        labels=['runtime_identity','01_MirroredNongrowthThreeTail_strict_compile',
                '01_MirroredNongrowthThreeTail_official_same_object_replay',
                '01_MirroredNongrowthThreeTail_imported_endpoint_audit']
        require([s['label'] for s in prior['steps']]==labels, 'exact original stage order')
        for i,(step,role) in enumerate(zip(prior['steps'],roles)):
            require(step['status']=='PASSED' and step['exit_code']==0 and not step['wall_timeout'] and
                    step['child_reaped'] and step['child_wait_attempted'] and step['process_group_cleanup_attempted'] and
                    not step['cleanup_errors'] and not step['control_errors'] and step['limits']==LIMITS and
                    step['log_sha256']==digest(raw(role)) and
                    step['environment']==prior['steps'][0]['environment'],
                    'genuine original successful stage, unchanged raw log and native policy')
            if i: require(prior['steps'][i-1]['finished_at_utc']<=step['started_at_utc'], 'original serial stage times')
        for phase in ['strict_compile','official_same_object_replay','imported_endpoint_audit']:
            s=record['stages'][phase]
            step=next(r for r in prior['steps'] if r['label']==s['native_label'])
            require(s['status']==s['native_status']=='PASSED' and s['process_started'] and
                    s['exit_code']==0 and not s['wall_timeout'] and s['log_sha256']==step['log_sha256'],
                    'original module receipt equals the original successful stage')
        environment=prior['steps'][0]['environment']
        lean=environment['LEAN_SYSROOT']+'/bin/lean'
        candidate=environment['LEAN_PATH']
        stem=candidate+'/'+POSITIVE_MODULE.replace('.','/')
        require(environment['LEAN_NUM_THREADS']==environment['KERNEL_REPLAY_JOBS']==
                environment['KERNEL_REPLAY_BATCH_SIZE']=='1' and
                prior['steps'][0]['command']==[lean,'--version'] and
                prior['steps'][1]['command']==[lean,'-j1','-DwarningAsError=true','--root='+candidate,
                                               '-o',stem+'.olean',stem+'.lean'] and
                prior['steps'][2]['command']==[environment['LEAN_SYSROOT'].rsplit('/',1)[0]+'/lean4checker',POSITIVE_MODULE] and
                prior['steps'][3]['command']==[lean,'-j1','-DwarningAsError=true',
                                               '--root='+prior['steps'][3]['cwd'],
                                               prior['steps'][3]['cwd']+'/ImportedAudit.lean'],
                'actual strict compiler, same-object checker and full imported audit commands')
        require(raw('runtime_identity_log').decode().strip()==self.p['compiler_version'],
                'actual original compiler version output')
        runtime=prior['runtime_reuse']; execution=obj('runtime_execution'); manifest=obj('runtime_manifest')
        require(all(runtime[k]==self.p['runtime'][k] for k in
                ['compiler_sha256','checker_sha256','checker_bundle_sha256','checker_source_commit']) and
                not runtime['runtime_rebuilt'] and not runtime['checker_rebuilt'] and
                execution['compiler_sha256']==runtime['compiler_sha256'] and
                execution['checker_sha256']==runtime['checker_sha256'] and
                execution['checker_commit']==runtime['checker_source_commit'] and
                manifest['status']=='OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED' and
                digest(raw('runtime_manifest'))==self.p['runtime']['manifest_sha256'] and
                digest(raw('runtime_file_registry'))==self.p['runtime']['runtime_files_sha256'] and
                digest(raw('checker_source_bundle'))==self.p['runtime']['checker_bundle_sha256'],
                'same original official runtime and source evidence without a runtime rebuild')
        require(obj('runtime_file_registry')['files']['src/lean/Lean/Data/Name.lean']['sha256']==
                CHECKER_SELECTION_EVIDENCE_PINS['selection_evidence/LeanName.lean.txt'],
                'component-prefix API source belongs to the exact original compiler distribution')
        findings=parse_axioms(raw('imported_endpoint_audit_log').decode())
        require(findings==parse_axioms(raw('strict_compile_log').decode())==
                record['imported_axioms']==transport['observed_axioms']=={POSITIVE_ENDPOINT:['propext','Quot.sound']} and
                imports(raw('full_type_audit').decode())==[POSITIVE_MODULE],
                'actual original full imported audit and exact standard axiom inventory')
        declarations=[x.strip() for x in re.findall(r'^example\b.*?(?=^example\b|^#print\b|^end\b|\Z)',
                      strip_lean(raw('full_type_audit').decode()),re.M|re.S)]
        require(declarations==[transport['complete_type']['declaration']] and
                transport['complete_type']['endpoint']==POSITIVE_ENDPOINT and
                re.findall(r'^#print axioms (\S+)$',strip_lean(raw('full_type_audit').decode()),re.M)==[POSITIVE_ENDPOINT],
                'preserve the complete original accepted intended type')
        run,jobs,artifacts=obj('provider_run'),obj('provider_jobs'),obj('provider_artifacts')
        require(run['id']==51702302839 and run['head_sha']==prior['workflow_commit'] and
                run['status']=='completed' and run['conclusion']=='success' and run['run_attempt']==1 and
                run['workflow_id']==467502371 and
                len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==159826376923 and
                jobs['jobs'][0]['run_id']==run['id'] and jobs['jobs'][0]['conclusion']=='success',
                'original provider run and job bind this accepted producer')
        selected=[a for a in artifacts['artifacts'] if a['id']==17815940533]
        require(len(selected)==1 and selected[0]['size_in_bytes']==2960779 and
                selected[0]['workflow_run']['id']==run['id'] and
                selected[0]['workflow_run']['head_sha']==prior['workflow_commit'],
                'original provider artifact identity')
        row=transport['dependency']
        require(row['module']==POSITIVE_MODULE and row['group']=='ACTUAL_ACCEPTED_POSITIVE' and
                POSITIVE_MODULE not in self.context_rows and
                row['imports']==imports(raw('source').decode())==
                ['P196.UniformCapLeftTailDynamics.TripleCountermodel','P196.Foundations.LychrelDigitSums'] and
                (row['lean']['bytes'],row['lean']['sha256'])==POSITIVE_SOURCE and
                (row['olean']['bytes'],row['olean']['sha256'])==POSITIVE_OBJECT and
                all(child in self.context_rows for child in row['imports']),
                'exact one additional accepted pair with existing accepted prerequisites')
        self.context_rows[POSITIVE_MODULE]=row
        require(len(self.context_rows)==396, 'original395 plus exactly one genuinely accepted Positive input')
        self.positive_transport=transport
        self.report['accepted_positive_input_reuse']={
            'checkpoint':transport['checkpoint'],'run':51702302839,'job':159826376923,'artifact':17815940533,
            'source_sha256':POSITIVE_SOURCE[1],'object_sha256':POSITIVE_OBJECT[1],
            'full_intended_type_audit_previously_passed':True,'canonical_module_key':None,
            'source_object_materialized':False,'old_compilations':0,'old_replays':0,'old_imported_audits':0,
            'original_prior_failure':prior['reviewed_prior_failure'],
            'original_receipts_rewritten':False,'original88_input_qualification':prior['accepted_proof_reuse'],
            'qualification':transport['qualifications']}
        self.save()

    def restore_positive_input(self):
        row=self.rows[POSITIVE_MODULE]
        roles=self.positive_transport['roles']
        source=self.packet_file(roles['source']['file']).read_bytes()
        obj=self.packet_file(roles['object']['file']).read_bytes()
        require((len(source),digest(source))==POSITIVE_SOURCE and
                (len(obj),digest(obj))==POSITIVE_OBJECT and
                imports(source.decode())==row['imports'], 'exact accepted Positive bytes before copy')
        self.save_dependency_file(row['lean'],source)
        self.save_dependency_file(row['olean'],obj)
        self.source_map[POSITIVE_MODULE]=source.decode()
        self.report['restored_dependency_pairs']+=1
        self.report['accepted_positive_input_reuse'].update(
            source_object_materialized=True,old_compilations=0,old_replays=0,old_imported_audits=0)
        self.save()

    def release_and_dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Source/control packet held before dependency retrieval or native execution')
        require(isinstance(self.p['release_reference'],str) and
                self.p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'), 'recorded exact5/5 release')
        require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1', 'one isolated hosted attempt')
        require(self.p['prior_run_policy']=='HOLD_ON_ANY_PRIOR_RUN_PENDING_EXPLICIT_EVIDENCE_REVIEW', 'no duplicate automatic runs')
        current=int(os.environ['GITHUB_RUN_ID'])
        runs=self.api('/actions/workflows/'+self.p['workflow_file']+'/runs?per_page=100')
        prior=[x for x in runs['workflow_runs'] if x['id']!=current]
        if prior or runs.get('total_count',0)>100:
            self.report['prior_workflow_runs']=[{'id':x['id'],'status':x['status'],'conclusion':x['conclusion']} for x in prior]
            self.save()
            raise Hold('Review actual prior workflow evidence before another attempt')

    def fetch_blob(self,spec,label):
        require(re.fullmatch('[0-9a-f]{40}',spec['git_blob']) is not None, 'immutable Git identity')
        if spec.get('kind')=='FROZEN_PACKET_FILE':
            data=self.packet_file(spec['file']).read_bytes()
        else:
            result=self.api('/git/blobs/'+spec['git_blob'])
            require(result['sha']==spec['git_blob'] and result['encoding']=='base64', 'actual Git blob response')
            data=base64.b64decode(''.join(result['content'].split()),validate=True)
            require(len(data)==result['size'], 'actual response size')
        require(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==spec['git_blob'], 'exact retrieved bytes: '+label)
        if spec.get('bytes') is not None:require(len(data)==spec['bytes'], 'pinned byte count: '+label)
        if spec.get('sha256') is not None:require(digest(data)==spec['sha256'], 'pinned digest: '+label)
        return data

    def save_dependency_file(self,entry,data):
        require(len(data)==entry['bytes'] and digest(data)==entry['sha256'], 'exact accepted source/object bytes')
        require(entry['member'] not in self.archive_members, 'no duplicate or shadowed accepted member')
        path=self.dependency_root/entry['member'];path.parent.mkdir(parents=True,exist_ok=True)
        require(not path.exists(), 'accepted input is never overwritten')
        path.write_bytes(data);self.archive_members[entry['member']]=entry

    def restore_accepted_dependencies(self):
        self.dependency_root=self.work/'accepted_dependencies';self.dependency_root.mkdir()
        self.archive_members,self.source_map={},{}
        spec=self.manifest['transports']['coherent'];archive,transport=spec['archive'],spec['parts']
        require(spec['commit']=='ca0afa15290ad0c3edae058a381a1f0a67b5006d', 'original immutable archive commit')
        require(file_sha(self.packet_file(transport['manifest_file']))==transport['manifest_sha256'], 'original chunk manifest')
        parts=self.frozen_json(transport['manifest_file'])['parts']
        require(parts==transport['parts'] and len(parts)==transport['part_count']==35 and
                [x['path'] for x in parts]==['accepted_dependency_parts/part-'+str(i).zfill(3) for i in range(35)], 'ordered original35 chunks')
        path=self.work/'original128.tar.gz';h=hashlib.sha256();size=0
        with path.open('xb') as out:
            for part in parts:
                data=self.fetch_blob({'git_blob':part['git_blob_sha'],'bytes':part['bytes'],'sha256':part['sha256']},'original archive chunk')
                out.write(data);h.update(data);size+=len(data)
        require(size==archive['bytes']==18120827 and h.hexdigest()==archive['sha256']==
                'f1b06444b8f1a60c3d468d35141d27003ee3f75297d635d69bbbbde4f12942b8', 'original whole archive')
        expected={row[kind]['member']:row[kind] for row in self.context_rows.values() if row['group']=='COHERENT128' for kind in ['lean','olean']}
        selected={row[kind]['member']:row[kind] for row in self.rows.values() if row['group']=='COHERENT128' for kind in ['lean','olean']}
        require(len(expected)==256 and len(selected)==174 and set(selected)<=set(expected), 'exact87 of original128 pairs selected')
        seen,total=set(),0
        with tarfile.open(path,'r:gz') as tf:
            for member in tf:
                require(member.isfile() and not member.issym() and not member.islnk() and member.name in expected and member.name not in seen,
                        'only exact regular original archive members')
                entry=expected[member.name];require(member.size==entry['bytes'], 'original member size')
                data=tf.extractfile(member).read()
                require(len(data)==entry['bytes'] and digest(data)==entry['sha256'], 'every original archive member hash')
                if member.name in selected:
                    self.save_dependency_file(entry,data)
                    if member.name.startswith('sources/'):
                        self.source_map[member.name[len('sources/'):].removesuffix('.lean').replace('/','.')]=data.decode()
                seen.add(member.name);total+=len(data)
        require(seen==set(expected) and len(seen)==archive['member_count']==256 and total==archive['uncompressed_file_bytes'] and
                len(self.source_map)==87 and len(self.archive_members)==174, 'original archive validated; exactly87 pairs materialized')
        self.report['restored_dependency_pairs']=87
        self.save()
        self.restore_support_inputs()
        self.restore_positive_input()
        require(self.report['restored_dependency_pairs']==len(self.source_map)==92 and len(self.archive_members)==184, 'all92 exact selected pairs')
        for module,source in self.source_map.items():
            require(imports(source)==self.rows[module]['imports'], 'every actual source matches selected accepted closure')
        self.object_root=self.dependency_root/'objects';self.check_dependency_bytes()
        require(set(self.object_root.rglob('*.olean'))=={self.dependency_root/row['olean']['member'] for row in self.rows.values()}, 'no unaccepted or unused objects')
        self.report.update(verified_dependency_pairs=92,accepted_dependency_tree_materialized=True,
            source_preflight_passed=True,complete_source_closure_count=97)
        shutil.copyfile(self.pins_path,self.output/'pins.json')
        for name in self.p['prepared_files']:
            dest=self.output/'frozen_packet'/name;dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(self.packet_file(name),dest)
        self.save()

    def __init__(self, args):
        self.started_monotonic = time.monotonic()
        self.pins_path = Path(args.pins).resolve()
        self.packet = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        require(len({self.packet, self.work, self.output}) == 3,
                'packet, work, and evidence directories are distinct')
        require(not self.work.exists() or not any(self.work.iterdir()), 'fresh work directory')
        require(not self.output.exists() or not any(self.output.iterdir()), 'fresh evidence directory')
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.report = {
            'schema': self.p['schema'], 'status': 'PREPARING', 'phase': 'local_source_preflight',
            'started_at_utc': utc_now(), 'workflow_commit': os.environ.get('GITHUB_SHA'),
            'workflow_run': os.environ.get('GITHUB_RUN_ID'),
            'workflow_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'runner_sha256': file_sha(__file__), 'pins_sha256': file_sha(self.pins_path),
            'reviewed_native_controller_sha256': file_sha(self.packet / 'reviewed_runner.py'),
            'target_modules': MODULES, 'target_source_sha256': {module: SOURCE_PINS[module][1] for module in MODULES},
            'modules': [], 'completed_modules': [], 'artifacts': {}, 'steps': [],
            'native_processes_started': 0, 'target_compilations': 0, 'target_replays': 0,
            'imported_audits': 0, 'dependency_compilations': 0, 'dependency_replays': 0,
            'all_target_endpoints_verified': False, 'accepted_endpoint_count': 0,
            'canonical_whole_project_pass': False, 'p196_proved_or_disproved': False,
            'physical_cap_claimed': False, 'ordinary_reverse_add_return_claimed': False,
            'scope': self.p['scope']}
        self.extra_payload = {}
        self.source_map = {}
        self.save()

    def verify_targets(self):
        # Lean and the official checker need one real namespace tree. New
        # sources and objects share this root with92 accepted objects.
        candidate = self.object_root
        accepted_objects = {candidate / member.removeprefix('objects/')
                            for member in self.archive_members if member.startswith('objects/')}
        require(len(accepted_objects) == 92 and set(candidate.rglob('*.olean')) == accepted_objects,
                'exactly92 accepted objects before new compilation')
        require(all(not path.is_symlink() for path in candidate.rglob('*')),
                'one real directory tree without object or directory symlinks')
        require(all(a != b and not a.startswith(b + '.') and not b.startswith(a + '.')
                    for i, a in enumerate(MODULES) for b in MODULES[i + 1:]),
                'official checker prefixes identify one explicit new target each')
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(candidate), LEAN_SYSROOT=str(self.sysroot), LEAN_NUM_THREADS='1',
                   KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        version = self.run_native('runtime_identity', [lean, '--version'], candidate, env)
        require(version.read_text().strip() == self.p['compiler_version'], 'actual pinned compiler version')
        completed_objects = {}
        for index, row in enumerate(self.p['modules']):
            module, short = row['module'], row['module'].split('.')[-1]
            source = candidate / (module.replace('.', '/') + '.lean')
            obj = source.with_suffix('.olean')
            record = {
                'module': module, 'source_sha256': row['source_sha256'],
                'expected_endpoints': ENDPOINTS[module], 'status': 'SOURCE_ONLY', 'verified': False,
                'stages': {name: {'status': 'NOT_REQUESTED', 'process_started': False}
                           for name in ['strict_compile', 'official_same_object_replay', 'imported_endpoint_audit']},
                'prior_completed_modules': list(self.report['completed_modules'])}
            self.report['modules'].append(record)
            current_stage = None
            self.save_module(record)
            try:
                expected_before = accepted_objects | set(completed_objects)
                require(set(candidate.rglob('*.olean')) == expected_before,
                        'only accepted dependencies and earlier verified targets before compilation')
                self.check_dependency_bytes()
                require(all(file_sha(path) == h for path, h in completed_objects.items()),
                        'earlier verified target objects unchanged')
                source.parent.mkdir(parents=True, exist_ok=True)
                require(not source.exists() and not obj.exists(), 'one new source and output; no replacement')
                source.write_bytes(self.packet_file(row['source_file']).read_bytes())
                audit_root = self.work / 'imported_audits' / short
                audit_root.mkdir(parents=True)
                audit = audit_root / 'ImportedAudit.lean'
                audit.write_bytes(self.packet_file(row['audit_file']).read_bytes())
                self.preserve_target_bytes(record, source, obj)
                current_stage = 'strict_compile'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record.update(status='IN_PROGRESS', stage=current_stage)
                self.save_module(record)
                compile_log = self.run_native(label,
                    [lean, '-j1', '-DwarningAsError=true', '--root=' + str(candidate),
                     '-o', str(obj), str(source)], candidate, env, counter='target_compilations')
                require(obj.is_file() and not obj.is_symlink(), 'actual regular compiler output')
                object_hash = file_sha(obj)
                record.update(object_sha256_before_replay=object_hash, object_bytes=obj.stat().st_size)
                self.preserve_target_bytes(record, source, obj)
                require(set(candidate.rglob('*.olean')) == expected_before | {obj},
                        'exactly one new object for this stage')
                require(file_sha(source) == row['source_sha256'], 'unchanged source after compile')
                self.check_dependency_bytes()
                record['stages'][current_stage]['status'] = 'PASSED'
                self.save_module(record)

                current_stage = 'official_same_object_replay'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record['stage'] = current_stage
                self.save_module(record)
                self.run_native(label, [str(self.checker), module], candidate, env, counter='target_replays')
                require(file_sha(obj) == object_hash, 'official replay used unchanged compiled object')
                record['object_sha256_after_replay'] = object_hash
                record['stages'][current_stage]['status'] = 'PASSED'
                self.save_module(record)

                current_stage = 'imported_endpoint_audit'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record['stage'] = current_stage
                self.save_module(record)
                audit_log = self.run_native(label,
                    [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audit_root), str(audit)],
                    audit_root, env, counter='imported_audits')
                findings = parse_axioms(audit_log.read_text())
                require(set(findings) == set(ENDPOINTS[module]), 'all exact imported endpoints audited')
                require(all(set(xs) <= set(ALLOWED_AXIOMS) for xs in findings.values()),
                        'only original standard axioms in imported endpoints')
                require(parse_axioms(compile_log.read_text()) == findings,
                        'compile and independent imported endpoint audits agree exactly')
                require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                        'same source and object after every gate')
                require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                        file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                        'unchanged official compiler and checker')
                require(set(candidate.rglob('*.olean')) == expected_before | {obj} and
                        not list(audit_root.rglob('*.olean')), 'no extra compiler outputs')
                self.check_dependency_bytes()
                require(all(file_sha(path) == h for path, h in completed_objects.items()),
                        'earlier accepted target objects unchanged')
                record['stages'][current_stage]['status'] = 'PASSED'
                record.update(status='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED',
                              stage='complete', verified=True, same_object=True,
                              object_sha256_after_audit=object_hash, source_unchanged=True,
                              imported_axioms=findings, dependency_bytes_unchanged=True,
                              imported_full_type_assertions=True, imported_type_assertion_count=len(ENDPOINTS[module]),
                              imported_audit_source_sha256=row['audit_sha256'])
                completed_objects[obj] = object_hash
                self.report['completed_modules'].append(module)
                self.report['status'] = 'PARTIAL_TARGET_PROGRESS_SAVED'
            except Exception as exc:
                record.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc))
                if current_stage and record['stages'][current_stage]['status'] == 'REQUESTED':
                    record['stages'][current_stage]['status'] = 'FAILED_OR_NOT_STARTED'
                raise
            finally:
                for stage in record['stages'].values():
                    step = next((item for item in self.report['steps']
                                 if item['label'] == stage.get('native_label')), None)
                    if step is not None:
                        stage.update(process_started='pid' in step, native_status=step['status'])
                        for key in ['exit_code', 'log_sha256', 'wall_timeout']:
                            if key in step:
                                stage[key] = step[key]
                try:
                    self.preserve_target_bytes(record, source, obj)
                finally:
                    record['saved_at_utc'] = utc_now()
                    self.save_module(record)
        require(self.report['completed_modules'] == MODULES, 'all five frozen selective zero-four targets independently completed')
        self.report.update(status='ZERO_FOUR_SELECTIVE_FIVE_MODULES_FIVE_ENDPOINTS_PASSED',
                           phase='complete', all_target_endpoints_verified=True,
                           accepted_endpoint_count=5, dependency_bytes_unchanged=True,
                           imported_full_type_assertions_verified=5)
        self.save()

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--pins',required=True)
    parser.add_argument('--work',required=True)
    parser.add_argument('--output',required=True)
    parser.add_argument('--validate-only',action='store_true')
    args=parser.parse_args()
    gate=ZeroFourSelectiveFiveGate(args)
    try:
        if not args.validate_only:
            for signum in reviewed.NATIVE_STOP_SIGNALS:
                signal.signal(signum,reviewed.native_signal_handler)
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='LOCAL_SOURCE_ACCEPTANCE_METADATA_ONLY_NO_NATIVE',phase='complete')
        else:
            gate.release_and_dedup()
            gate.restore_accepted_dependencies()
            gate.restore_runtime()
            gate.verify_targets()
        gate.report['finished_at_utc']=utc_now()
        gate.save()
        print(gate.report['status'])
        return 0
    except Hold as exc:
        gate.report.update(status='HELD_NO_NATIVE',error=str(exc),finished_at_utc=utc_now())
        gate.save()
        print(str(exc),file=sys.stderr)
        return 2
    except Exception as exc:
        gate.report.update(status='FAILED',error=type(exc).__name__+': '+str(exc),finished_at_utc=utc_now())
        gate.save()
        print(gate.report['error'],file=sys.stderr)
        return 1

if __name__=='__main__':
    sys.exit(main())
