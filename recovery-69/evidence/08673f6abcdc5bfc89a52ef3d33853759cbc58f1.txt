"""Exact fixed185 historical manifest roles and complete original byte envelopes.

Original prepared, copied, held and type-rejected scopes remain historical.
This adapter performs local byte and metadata checks and grants no execution authority.
"""
import copy
import json
from pathlib import Path
import audit_fixed179_manifests as H

B, F = H.B, H.F
DATA_FILE = "fixed185_manifest_bindings.json"
DATA_PIN = json.loads("{\"bytes\":478088,\"sha256\":\"c2c1348129854724a45a693a7a95650392479c9f1cd5314d6e439a9e499899a9\",\"git_blob\":\"fffaca5d59f30bc907cd4b4de56b6d17e2c568c6\"}")
DEPENDENCIES = json.loads("{\"audit_fixed_original_manifests.py\":{\"bytes\":31784,\"sha256\":\"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1\",\"git_blob\":\"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7\"},\"audit_fixed99_ffba_manifests.py\":{\"bytes\":42137,\"sha256\":\"121f42d66f284091c404b30982cfcf1a1733fa4bcb683a21069d0513675134bd\",\"git_blob\":\"00d6420b6fc98e18432d55119f73ce764c6273c9\"},\"audit_fixed177_manifests.py\":{\"bytes\":41697,\"sha256\":\"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20\",\"git_blob\":\"61a1ffbab46a347ff6e045416a5759c15de1e17e\"},\"audit_fixed176_manifests.py\":{\"bytes\":72129,\"sha256\":\"b86bbb2b44740e4e1ca0f06a6f420997ff6f528bd97ea5d03358c377ea3aa24a\",\"git_blob\":\"9fb2b80c39ca015240b746fb02e3ce70eade1b7e\"},\"audit_fixed210_manifests.py\":{\"bytes\":100067,\"sha256\":\"bd3d2c2cd810862824ed967c3b7307a3112313efa4b53aca420a59776c08a607\",\"git_blob\":\"89dc20c1d2fc2cef6fd75b6c5111730c4278b69a\"},\"audit_fixed_interval_manifests.py\":{\"bytes\":106205,\"sha256\":\"6dece2ded14a292f358de445c46c69d21028f7f846109a720c329c26c5fe20f3\",\"git_blob\":\"c3e41c58c57ec13cbf34a8979dd3a44bde50443d\"},\"fixed_interval_manifest_bindings.json\":{\"bytes\":540582,\"sha256\":\"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273\",\"git_blob\":\"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6\"},\"audit_fixed127_manifests.py\":{\"bytes\":55672,\"sha256\":\"05a3240b07e03506da84c182a98dd48854f8077858e48b24a78719a11e96063a\",\"git_blob\":\"94a2ee13cc1dcac8ca3dd997d50b4d185aa9e74d\"},\"fixed127_manifest_bindings.json\":{\"bytes\":139913,\"sha256\":\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\",\"git_blob\":\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\"},\"audit_fixed179_manifests.py\":{\"bytes\":80645,\"sha256\":\"1524ba18b0841a52ae32fcc996af97696f64f8831cf9920d3c14565b1370f72e\",\"git_blob\":\"7e4bd13900f28f69b0385adc321f0ce5336d10d2\"},\"fixed179_manifest_bindings.json\":{\"bytes\":486440,\"sha256\":\"8e495884724d3c1f411b0253f93b7f6b407677ab29583e67a47dbd47b052d2e5\",\"git_blob\":\"851e14017299e6ffacfd5a0ad8842f069bdb6699\"}}")
EXPECTED = json.loads("{\"08d8231c461ff7387102d439bf719a488f7662fb\":{\"identity\":{\"bytes\":325330,\"sha256\":\"a9daa40f93aa4029348201102daf53809d304181bb96bd0c8f562823b40e2f3c\",\"git_blob\":\"08d8231c461ff7387102d439bf719a488f7662fb\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--08d8231c461f.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native11/MANIFEST_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE11_MANIFEST_WHOLE_INVERSE_V1\",\"recorded_status\":\"EXACT_CURRENT127_AND_THREE_CLOSED_SOURCE_PACKETS\",\"kind\":\"finite196-envelope\"},\"0d40bfdbcd1d86413d6e2e09e3838acf889d4239\":{\"identity\":{\"bytes\":75310,\"sha256\":\"f914d355903e433ccca6e50b8a0a6477431ea3c01fc459abf0f2fe20ea74926e\",\"git_blob\":\"0d40bfdbcd1d86413d6e2e09e3838acf889d4239\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--0d40bfdbcd1d.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native11/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE11_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"0d40cc79a6e7e42e0f1191b2bbaf7beb1ed65dd8\":{\"identity\":{\"bytes\":19663,\"sha256\":\"8775d00abc641bbc8a5543a614582ff31431c48ec3fb3e240d5f3cb9f5bd83d6\",\"git_blob\":\"0d40cc79a6e7e42e0f1191b2bbaf7beb1ed65dd8\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/periodic-safety/control-records/manifest--0d40cc79a6e7.json\",\"original_roles\":[\"research/checkpoints/494839-held-base-safety-type1/MANIFEST.json\",\"research/checkpoints/494839-held-base-safety-type1/original/raw/MANIFEST.json\"],\"schema\":\"P196_HELD_BASE_SAFETY_TYPE1_MANIFEST_V1\",\"recorded_status\":\"FIXED_CORRECTED_TYPE_ONLY_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"held-type-only\"},\"12127d1286aedf6e615be07540a398cede3780c7\":{\"identity\":{\"bytes\":18512,\"sha256\":\"c6478d2c96efca1e3549038db4a908e8885ac5d803a02094ea861d9fe1849c2e\",\"git_blob\":\"12127d1286aedf6e615be07540a398cede3780c7\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--12127d1286ae.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native13/MANIFEST_BUILDER_INVERSE.json\"],\"schema\":\"P196_NATIVE13_MANIFEST_BUILDER_COMPLETE_INVERSE_V1\",\"recorded_status\":null,\"kind\":\"finite196-envelope\"},\"20cdf5118b02c74b103021cdcf525e33ea5c374d\":{\"identity\":{\"bytes\":8984,\"sha256\":\"8dc6cbcabcfc82553fdb779e28ffa282edd68b320233ab834343cbea32f81d8d\",\"git_blob\":\"20cdf5118b02c74b103021cdcf525e33ea5c374d\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger157-literal-parts-manifest--20cdf5118b02.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp323/ledger157LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"2e49e9d9eeba7d7281742150aae7831294f1833d\":{\"identity\":{\"bytes\":16030,\"sha256\":\"30e9d37c820d6afbe893ecf42a11284bb6e50ce40c2239d2d1c32b844c9abbe5\",\"git_blob\":\"2e49e9d9eeba7d7281742150aae7831294f1833d\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--2e49e9d9eeba.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native10/MANIFEST_BUILDER_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE10_MANIFEST_BUILDER_INVERSE_V1\",\"recorded_status\":\"EXACT_CURRENT_AUTHORITY_AND_CLOSED_SOURCE_TUPLES_BOUND\",\"kind\":\"finite196-envelope\"},\"3692f20a90a225675f6ba2cec43a05662e2e587e\":{\"identity\":{\"bytes\":11052,\"sha256\":\"1553ba4b9a9aa4d144cfd5fccec690d17da231fa32d4145391ad8ecfe39bf0ff\",\"git_blob\":\"3692f20a90a225675f6ba2cec43a05662e2e587e\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--3692f20a90a2.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native9/MANIFEST_BUILDER_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE9_MANIFEST_BUILDER_DERIVATIVE_V1\",\"recorded_status\":null,\"kind\":\"finite196-envelope\"},\"432125550fecb803d6017bd0ede996ace8f9f1d4\":{\"identity\":{\"bytes\":50662,\"sha256\":\"d528718dd83d49c3c1736a36297cd07e42986915c01cca5c7bc26b5ec99c77c4\",\"git_blob\":\"432125550fecb803d6017bd0ede996ace8f9f1d4\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/manifest--432125550fec.json\",\"original_roles\":[\"research/checkpoints/original196-mod11-count-nine-two-source-minimal2-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-inline-control\"},\"52b6adfd807ac0832eb08269ca278d64f6f9b499\":{\"identity\":{\"bytes\":50145,\"sha256\":\"1c32a06a3ab0f790e7e3d630cdfce54e535625d5d6ae2bd4e2b027c0a20dcdfc\",\"git_blob\":\"52b6adfd807ac0832eb08269ca278d64f6f9b499\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/fixed-depth-two-base/control-records/manifest--52b6adfd807a.json\",\"original_roles\":[\"research/checkpoints/original196-count-four-history-three-source-minimal2-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-inline-control\"},\"53332c1e182fbc49f108c073d48b380f8246100e\":{\"identity\":{\"bytes\":162122,\"sha256\":\"98983682668ed9180267218caed4a1b58dc0affbd54cca7df2a7b19ed5f118c0\",\"git_blob\":\"53332c1e182fbc49f108c073d48b380f8246100e\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--53332c1e182f.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native12/MANIFEST_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE12_MANIFEST_WHOLE_INVERSE_V1\",\"recorded_status\":null,\"kind\":\"finite196-envelope\"},\"5457ee6f7342ca9c769b2c8e2ffcdf73e70e8e01\":{\"identity\":{\"bytes\":78149,\"sha256\":\"2d985eee4d230065bd9f9fa7b2fc2c55ea8b2eef0f7e1c3753781f3c2c10be03\",\"git_blob\":\"5457ee6f7342ca9c769b2c8e2ffcdf73e70e8e01\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--5457ee6f7342.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native10/MANIFEST.json\",\"research/checkpoints/494839-finite196-native10/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE10_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"55eec6c5fffada61d1be502c56e4ac1dc158c7b7\":{\"identity\":{\"bytes\":312259,\"sha256\":\"4a77a93f001d5d7ecd419e14e0a50380089738da5ec08d8cfcef0f82446a1803\",\"git_blob\":\"55eec6c5fffada61d1be502c56e4ac1dc158c7b7\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--55eec6c5fffa.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native8/MANIFEST_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE8_WHOLE_MANIFEST_DERIVATIVE_V1\",\"recorded_status\":null,\"kind\":\"finite196-envelope\"},\"590998fd116bca80b993a38abdf2f6a8a59d82d1\":{\"identity\":{\"bytes\":50404,\"sha256\":\"ec01757d737ac8d1b8e5dfcccaf2da368a1942219474764654e141a0f7cef9ab\",\"git_blob\":\"590998fd116bca80b993a38abdf2f6a8a59d82d1\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/carry-parity/control-records/manifest--590998fd116b.json\",\"original_roles\":[\"research/checkpoints/original196-carry-parity-two-source-current10-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-inline-control\"},\"704f4d14b303ba3b03f09a3864f3d67273645515\":{\"identity\":{\"bytes\":47940,\"sha256\":\"bec8aa65dcf3c18ebe4e1f9de2aa284301f5f621e9b9fde9178606f5799c4550\",\"git_blob\":\"704f4d14b303ba3b03f09a3864f3d67273645515\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/fixed-depth-two-base/control-records/manifest--704f4d14b303.json\",\"original_roles\":[\"research/checkpoints/original196-count-four-measured-repair-two-source-minimal2-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-inline-control\"},\"75768093c4ba56764c810898a4d8629f98564ad4\":{\"identity\":{\"bytes\":9243,\"sha256\":\"a5c3dec6287bc7971b6ff06e91310296c5d71c2b647633c274f1bf3057789685\",\"git_blob\":\"75768093c4ba56764c810898a4d8629f98564ad4\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger158-literal-parts-manifest--75768093c4ba.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp324/ledger158LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"78ac6c78136f9850115fce58be51398e8c8f8216\":{\"identity\":{\"bytes\":319950,\"sha256\":\"5aac17108a864ec549e076ff84dac03078661da5731bff0d6b12c699baf55eb1\",\"git_blob\":\"78ac6c78136f9850115fce58be51398e8c8f8216\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--78ac6c78136f.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native9/MANIFEST_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE9_MANIFEST_WHOLE_INVERSE_V1\",\"recorded_status\":null,\"kind\":\"finite196-envelope\"},\"880b1fe0a88d647b2c82aaafcc139bf101dfe611\":{\"identity\":{\"bytes\":48925,\"sha256\":\"920206ae26fc7f0de97e165d2b2e7b11e07cecb25bb23357f3aec7de8e34bb3b\",\"git_blob\":\"880b1fe0a88d647b2c82aaafcc139bf101dfe611\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/correlated-predecessors/control-records/manifest-prepared--880b1fe0a88d.json\",\"original_roles\":[\"research/checkpoints/original196-correlated-predecessors-equality-two-source-current12-artifact-only/MANIFEST_PREPARED.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL\",\"kind\":\"ffba-inline-control\"},\"8e7aef3c382e1764add76d9514a3cf997d0e73be\":{\"identity\":{\"bytes\":340760,\"sha256\":\"1b9ff7c7be32b2807101bf29e7c231a057339de0753e2e1ae756bd7467cdfa02\",\"git_blob\":\"8e7aef3c382e1764add76d9514a3cf997d0e73be\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--8e7aef3c382e.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native13/MANIFEST_INVERSE.json\"],\"schema\":\"P196_NATIVE13_COMPLETE_MANIFEST_INVERSE_V1\",\"recorded_status\":null,\"kind\":\"finite196-envelope\"},\"a492e09e1d7366ebf40e392a3fc19018eb4cf4e6\":{\"identity\":{\"bytes\":11446,\"sha256\":\"d181d7549929591acccedf205a89cb98fab30c5af5a299623bc399eec28d4c7d\",\"git_blob\":\"a492e09e1d7366ebf40e392a3fc19018eb4cf4e6\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--a492e09e1d73.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native11/MANIFEST_BUILDER_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE11_MANIFEST_BUILDER_WHOLE_INVERSE_V1\",\"recorded_status\":\"PROVISIONAL_SOURCE_LIST_DRIVEN_BUILDER_NO_MANIFEST_FROZEN\",\"kind\":\"finite196-envelope\"},\"b4247dfac32156ecc8a751836bb2ed3eeee4d523\":{\"identity\":{\"bytes\":47012,\"sha256\":\"a8320c62e27dd980eebedd1db6116cdc6af7868d32e78f7a2345d2bf4d5bcfb9\",\"git_blob\":\"b4247dfac32156ecc8a751836bb2ed3eeee4d523\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/fixed-depth-two-base/control-records/prepared-manifest--b4247dfac321.json\",\"original_roles\":[\"research/checkpoints/original196-count-four-measured-repair-two-source-minimal2-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_REVIEW_AND_EXACT_ACTIVATION\",\"kind\":\"ffba-inline-control\"},\"b8c8eee103d68aa24a2ae70fa9a96b13195a352b\":{\"identity\":{\"bytes\":328374,\"sha256\":\"396087988975e6b5fe63b46cc9f7e74e9e3c10a78c705d31de8291741515a2b7\",\"git_blob\":\"b8c8eee103d68aa24a2ae70fa9a96b13195a352b\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--b8c8eee103d6.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native10/MANIFEST_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE10_MANIFEST_WHOLE_INVERSE_V1\",\"recorded_status\":null,\"kind\":\"finite196-envelope\"},\"baab02b893391c9dc647586a03e3babc55077820\":{\"identity\":{\"bytes\":84769,\"sha256\":\"61f9d6a8e3ea6ffd850b20b07abb302eab8404ab4c143e8197a731bbf8399471\",\"git_blob\":\"baab02b893391c9dc647586a03e3babc55077820\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--baab02b89339.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native13/MANIFEST.json\",\"research/checkpoints/494839-finite196-native13/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE13_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"bfa87fdf6a91d83bc9158621b7b4f46ae5f397fa\":{\"identity\":{\"bytes\":49778,\"sha256\":\"67b7280d4a91c98df14510126e048195773b842e4c0d9399625940cf01d57a90\",\"git_blob\":\"bfa87fdf6a91d83bc9158621b7b4f46ae5f397fa\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/prepared-manifest--bfa87fdf6a91.json\",\"original_roles\":[\"research/checkpoints/original196-mod11-count-nine-two-source-minimal2-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_REVIEW_AND_EXACT_ACTIVATION\",\"kind\":\"ffba-inline-control\"},\"c5847ec79990520bb2805b6520a32a44c50b7b38\":{\"identity\":{\"bytes\":74059,\"sha256\":\"6b6b25cf9cbbfdb3088b7a6bbcee6a61fb8b4c4252ff5a344f064b7010eb95de\",\"git_blob\":\"c5847ec79990520bb2805b6520a32a44c50b7b38\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--c5847ec79990.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native8/MANIFEST.json\",\"research/checkpoints/494839-finite196-native8/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE8_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"ce844d2606119f3b0a47738d1012963bfa3eeb7c\":{\"identity\":{\"bytes\":8984,\"sha256\":\"19b4d9ee0ffd506b8166c401cf255fe16aab65443c5d3658c71531ebd4c4a824\",\"git_blob\":\"ce844d2606119f3b0a47738d1012963bfa3eeb7c\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger159-literal-parts-manifest--ce844d260611.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp326/ledger159LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"d78e4c2e7f051840ed40fb63bd3db6a72a51bed6\":{\"identity\":{\"bytes\":8984,\"sha256\":\"6c3e9bd7917adfb6f3d850e3c5828c054234e01cf75d913e3ec4b169f680521c\",\"git_blob\":\"d78e4c2e7f051840ed40fb63bd3db6a72a51bed6\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger160-literal-parts-manifest--d78e4c2e7f05.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp330/ledger160LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"d8084538a0cfdd43d301906c9b1312d4061b5c12\":{\"identity\":{\"bytes\":75310,\"sha256\":\"d5148343eb0ffa252930bb59feb92ae5f87a213c7db01e254d6b25e86e8a4370\",\"git_blob\":\"d8084538a0cfdd43d301906c9b1312d4061b5c12\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--d8084538a0cf.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native12/MANIFEST.json\",\"research/checkpoints/494839-finite196-native12/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE12_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"dda191840c127a0583964c9ccd3f67fcbaf400a8\":{\"identity\":{\"bytes\":43724,\"sha256\":\"9d1ddf130d249f6e39218596ae876af099f13d04c645afe894a05c5f89786873\",\"git_blob\":\"dda191840c127a0583964c9ccd3f67fcbaf400a8\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/manifest--dda191840c12.json\",\"original_roles\":[\"research/checkpoints/original196-mod11-sample266-two-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-inline-control\"},\"def0a87d20506889fa18af0310726c00732818e8\":{\"identity\":{\"bytes\":2851,\"sha256\":\"880527acd86ccfa3b6ce525b949f6a652e3900f0f36f6f52fe65087fd09c067b\",\"git_blob\":\"def0a87d20506889fa18af0310726c00732818e8\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/manifest--def0a87d2050.json\",\"original_roles\":[\"research/checkpoints/original196-mod11-object-once-transport01/MANIFEST.json\"],\"schema\":\"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_TRANSPORT\",\"kind\":\"object-transport-metadata\"},\"ef6ce31b03d72fa6e8d565e84f669beec294c1ba\":{\"identity\":{\"bytes\":49831,\"sha256\":\"e424ee36dbf02b19748c51ade075460e6e4201fd5dab476bd0bb6a165a43c863\",\"git_blob\":\"ef6ce31b03d72fa6e8d565e84f669beec294c1ba\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/correlated-predecessors/control-records/manifest--ef6ce31b03d7.json\",\"original_roles\":[\"research/checkpoints/original196-correlated-predecessors-equality-two-source-current12-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-inline-control\"},\"f34a71fe46cb36ebfa6b974350ec623081bc2a7e\":{\"identity\":{\"bytes\":76762,\"sha256\":\"83e37b74daf3f09332af9369e43038abedfbc8ed049f3d27dd7fc75c476a5551\",\"git_blob\":\"f34a71fe46cb36ebfa6b974350ec623081bc2a7e\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--f34a71fe46cb.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native9/MANIFEST.json\",\"research/checkpoints/494839-finite196-native9/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE9_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"}}")
ROW_PINS = json.loads("{\"08d8231c461ff7387102d439bf719a488f7662fb\":{\"bytes\":3177,\"sha256\":\"26f3161bbb7545bb78bdda715adde5e0aa1d5972aa839ec824fdd162b6acacf5\",\"git_blob\":\"7852bdfcca1a44427175994d5cda855cfc4a4a95\"},\"0d40bfdbcd1d86413d6e2e09e3838acf889d4239\":{\"bytes\":5704,\"sha256\":\"3392f5fceba39ccab63bf254c638bdd0e5b499172f2b734a9e40d1fab0008f00\",\"git_blob\":\"39870b4863a99c0765c10480fdac1da59ca55511\"},\"0d40cc79a6e7e42e0f1191b2bbaf7beb1ed65dd8\":{\"bytes\":7780,\"sha256\":\"a858cdac0055320e35d137019ca58391d7d36dc8a91584e44b7b090ed0d7e185\",\"git_blob\":\"b0d61468bd4475e01ecc7f2e0de80f227ad4ad45\"},\"12127d1286aedf6e615be07540a398cede3780c7\":{\"bytes\":14810,\"sha256\":\"c2fa002d591dfd4946b05e2d8124e4848d9365400b42a2ca463a82fbe9d118d9\",\"git_blob\":\"f992b69f83fa87d2972dd6df23deee1392eea18f\"},\"20cdf5118b02c74b103021cdcf525e33ea5c374d\":{\"bytes\":4649,\"sha256\":\"1908226c0b5d0ddea3174259e1ba39bec352f088675a29d9192286d73700473e\",\"git_blob\":\"8ca22a3efade9f61a06037d001aaef755c3c485f\"},\"2e49e9d9eeba7d7281742150aae7831294f1833d\":{\"bytes\":3270,\"sha256\":\"da5a0a7236a9b57bd2865460d7fc407608e0fc5492bcb6065e5f185231680f52\",\"git_blob\":\"73f109366b57a81cd67bb361a7b35afb12361564\"},\"3692f20a90a225675f6ba2cec43a05662e2e587e\":{\"bytes\":2351,\"sha256\":\"7bb9df2aa7541255d96786e7b23dc2d79969fc3577c2d9d041ef71fdb17343a5\",\"git_blob\":\"c2b312452ce3548bdd913c7b6afd9eb7bf99c5f7\"},\"432125550fecb803d6017bd0ede996ace8f9f1d4\":{\"bytes\":12723,\"sha256\":\"a296c5714872c1d9194c3f128dd06a88bb0acbdc81d1bf2a112bf7a7bc99ebbe\",\"git_blob\":\"1466fbc099ef35c4c30d30ff2432ad5dd33730ce\"},\"52b6adfd807ac0832eb08269ca278d64f6f9b499\":{\"bytes\":13000,\"sha256\":\"7d4a21a0e0739bdcd4da455019e2061a2527b699c64e6089d4efbd59a5a84245\",\"git_blob\":\"a5c12645f39c99727a28fad8cdea95c7ad37eaaf\"},\"53332c1e182fbc49f108c073d48b380f8246100e\":{\"bytes\":2559,\"sha256\":\"9b3da98abd591a722327cffa267bfea12321643affc3145a999cc42381130011\",\"git_blob\":\"ce6262700dc18652e508fe2e56dac1c05945026d\"},\"5457ee6f7342ca9c769b2c8e2ffcdf73e70e8e01\":{\"bytes\":5876,\"sha256\":\"42c0af8e27c4c35ae6c3aae1a1126c5fde5b3f98a7500fef3e617e679c6903de\",\"git_blob\":\"5a896d94b70fd000940ae38342c5306d2c875f85\"},\"55eec6c5fffada61d1be502c56e4ac1dc158c7b7\":{\"bytes\":3521,\"sha256\":\"30aaa7b4cc87574ba95926d508b13771be52f05bb484fc26066019b897b1d9c1\",\"git_blob\":\"529ce3d225ff1c0cf9d44e6958428306fac7991b\"},\"590998fd116bca80b993a38abdf2f6a8a59d82d1\":{\"bytes\":13032,\"sha256\":\"2c6486ded1126165dd19eb664d1ba334d40c68ff21b6aa864b4944d5ed669403\",\"git_blob\":\"1be40ce8f6e6ae6fbab1550ff1259a44ec70587e\"},\"704f4d14b303ba3b03f09a3864f3d67273645515\":{\"bytes\":12784,\"sha256\":\"55daf591705f2d177e1def1859200a126fcb1ccbdef4e8981a46daee8ae07795\",\"git_blob\":\"a9deab0af2cd3ce8f479672d6f2d85080ef0b86a\"},\"75768093c4ba56764c810898a4d8629f98564ad4\":{\"bytes\":4841,\"sha256\":\"140b661c053d81767bdad3c9e86606e7487e4c3826956f3f3261c5f49972ae33\",\"git_blob\":\"20832c6d6d8a3677954c0ca7e17a4dbb2f0647d1\"},\"78ac6c78136f9850115fce58be51398e8c8f8216\":{\"bytes\":3198,\"sha256\":\"018ad9753eb9d8e50a2260fb34dff45f63d06ce7f6bc5b69d11f1d9699f0ca48\",\"git_blob\":\"427e0a5b3d366eada275fab0f85543181d885234\"},\"880b1fe0a88d647b2c82aaafcc139bf101dfe611\":{\"bytes\":13176,\"sha256\":\"af59a2e27be1505432262b685f7f348e69af70177a0301aae19439761bc4f846\",\"git_blob\":\"6b987ff237abd6945699d272c8e17468bc3b71fc\"},\"8e7aef3c382e1764add76d9514a3cf997d0e73be\":{\"bytes\":174570,\"sha256\":\"2d95d838a4744ff945250929af1c4c4dca68d591ac6aa9648833df8f7ee18aaa\",\"git_blob\":\"dc03467c7e283fc15232efd3c37426216c6478a0\"},\"a492e09e1d7366ebf40e392a3fc19018eb4cf4e6\":{\"bytes\":3242,\"sha256\":\"e321319e3fcc6385f6e177d1f8a6a5a4f0749a67dc3e757d678fe819e6b555d6\",\"git_blob\":\"546911aed48243e91335063f6b561b06a55cfab3\"},\"b4247dfac32156ecc8a751836bb2ed3eeee4d523\":{\"bytes\":12890,\"sha256\":\"66e6e87437321b7eeeffb1f29b2ccb77bc55a4725d08b99b8d533f4a1e268304\",\"git_blob\":\"f500295686e1cabb2e42fc0a277b6226b78ba676\"},\"b8c8eee103d68aa24a2ae70fa9a96b13195a352b\":{\"bytes\":2893,\"sha256\":\"15757ad27a2e59053a5e552bc983af70b4335d7b41350804e0f5a110409379df\",\"git_blob\":\"d8922eae6571e695598b965867e30d0eab3640c9\"},\"baab02b893391c9dc647586a03e3babc55077820\":{\"bytes\":6095,\"sha256\":\"b992b9588ba8ea8ce6051c1c5dcfc9341bc47b81d4d7e125057dae7785632e74\",\"git_blob\":\"37f8b1d081258bffad4fd2f6b21283388be77fa0\"},\"bfa87fdf6a91d83bc9158621b7b4f46ae5f397fa\":{\"bytes\":12829,\"sha256\":\"ccce934c59729234c7927cf773dababdbf98adf23062aacef2ee7cee11641721\",\"git_blob\":\"95c71bd88c164b0ca5155c3fe47f337a0ce70eec\"},\"c5847ec79990520bb2805b6520a32a44c50b7b38\":{\"bytes\":5870,\"sha256\":\"da3405de1aa9db65a78a10c4ecd3f03261e3e973102f0f887ab2f86fe583a998\",\"git_blob\":\"ae9048cbfb0dd77592cfe7f0a929ce39cd3356b4\"},\"ce844d2606119f3b0a47738d1012963bfa3eeb7c\":{\"bytes\":4649,\"sha256\":\"1b3dbaa551818c98a50601927a953781cd952b34761683f44a95f4d94f9cc953\",\"git_blob\":\"ee1cb650ea6d1d8bd631fddd57272ed8a003c9e9\"},\"d78e4c2e7f051840ed40fb63bd3db6a72a51bed6\":{\"bytes\":4649,\"sha256\":\"d67e8f009eef7afc587c5dc2bd2f7bd9c899481474fe48009adbb152a8435dc8\",\"git_blob\":\"72d9472272b18153426515d35e31ac3e8f77dd2e\"},\"d8084538a0cfdd43d301906c9b1312d4061b5c12\":{\"bytes\":5780,\"sha256\":\"cb36aed83f04713f671262e4a253ae524bef4054e02d99a244edcd68cb238de0\",\"git_blob\":\"809b629b4e878a713757a96f8f8af2fd1758f27a\"},\"dda191840c127a0583964c9ccd3f67fcbaf400a8\":{\"bytes\":12488,\"sha256\":\"52cfd206e046cc3c2200cac231dcc1e773a926133711769128d8e610e475219c\",\"git_blob\":\"b0efb81b0a8cfa696620ff3e4246691e74ac6c6a\"},\"def0a87d20506889fa18af0310726c00732818e8\":{\"bytes\":5838,\"sha256\":\"b2bda81ca279fb58aa45b669d64418cf9ef0bd8e6461e602039cb044674612e8\",\"git_blob\":\"40a87b1feaa1c2a4b163be8096232fb3f2e2c73e\"},\"ef6ce31b03d72fa6e8d565e84f669beec294c1ba\":{\"bytes\":13110,\"sha256\":\"85bdce8833913677f2ebc93297a13a598011e890f6e5c7c39745b4cca9d84459\",\"git_blob\":\"eda127c424bbdc81c8eeb7e44242db4acd8ad968\"},\"f34a71fe46cb36ebfa6b974350ec623081bc2a7e\":{\"bytes\":5868,\"sha256\":\"1347df68ea1c0d86c5d4fd02d84176df6c96223b98d5d0f672685f0dccfc20bd\",\"git_blob\":\"b663bbfd6034ed2b96fe7a8916f1f828d87ca055\"}}")
SELECTION = json.loads("{\"actual_commit\":\"70b74634c85328cdb99f6f20703d229bf9c6c4c4\",\"actual_tree\":\"53d3bf356752e502c3818a7af1a1d44ae62e138b\",\"locator\":{\"bytes\":82214,\"sha256\":\"942ec40aa6c37bf538b297561ca331c86a4d6f3b603535337b5fbab7ec90d7b0\",\"git_blob\":\"c52dd3348ae6eafe09153b5c7a1956bf7479a689\"},\"actual_membership\":{\"bytes\":138938,\"sha256\":\"dcdffd22526c4cae461d448642a1d7548cd9e4134baadd4cce6f7ae579a34962\",\"git_blob\":\"94394526ce18b1ececf3f95c7cfd90e062801b77\"},\"automatic_bodies\":31,\"automatic_original_roles\":37,\"nonautomatic_selection_bodies\":2,\"nonautomatic_selection_roles\":2,\"aggregate_origin_profile_selected\":false}")
NONAUTOMATIC = json.loads("[{\"identity\":{\"bytes\":16753,\"sha256\":\"e4febca08553277a1ae9eb79d497abb54d8df812b5dc8237bdded16f655b20e9\",\"git_blob\":\"151b9c976ff14b64fc98d4d93178f23f31cffd07\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-source-selection--151b9c976ff1.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp324/Native159SourceSelection.json\"],\"schema\":\"p196.native159.exact-source-selection.v1\",\"recorded_status\":\"ALL_CURRENT_SOURCE_API_PEERS_CLOSED_NATIVE0\",\"qualification\":\"Structured original source-selection JSON only; no automatic owner or native claim.\"},{\"identity\":{\"bytes\":16682,\"sha256\":\"383cc819ab87368d0b10fff82781d8712025cf6ba2fd602d97d5d2692bf85f61\",\"git_blob\":\"bc8b7fbce4826c79d0c8b41480b7c03aacdf72e5\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-source-selection--bc8b7fbce482.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp327/Native160SourceSelection.json\"],\"schema\":\"p196.native160.exact-reviewed-source-selection.v1\",\"recorded_status\":\"FROZEN_CURRENT_SOURCES_NOT_ACTIVATED\",\"qualification\":\"Structured original source-selection JSON only; no automatic owner or native claim.\"}]")
QUALIFICATION = json.loads("\"Exact original manifest bytes, typed source/status and inverse metadata only. Inline FFBA selections remain complete original proposals; external catalog, object and receipt bytes are not acquired or promoted. All old table scopes remain literal.\"")

MAX_TABLE = H.MAX_TABLE
MAX_BODY = H.MAX_BODY
MAX_NODES = H.MAX_NODES
MAX_DEPTH = H.MAX_DEPTH
ROLE_BODIES = {role: blob for blob, row in EXPECTED.items() for role in row["original_roles"]}
EXCLUSIVE_SCHEMAS = {row["schema"] for row in EXPECTED.values()
                     if row["kind"] not in ("literal-parts-metadata", "ffba-inline-control")}
_BINDINGS = None


def claims(name, value, validator_role=None):
    role = name if validator_role is None else validator_role
    return ((type(role) is str and role in ROLE_BODIES)
            or (type(name) is str and name in {r["canonical_path"] for r in EXPECTED.values()})
            or (type(value) is dict and type(value.get("schema")) is str
                and value["schema"] in EXCLUSIVE_SCHEMAS))


def validate_table(document):
    B.need(type(document) is dict and set(document) ==
           {"schema", "selection", "manifests", "dependencies", "nonautomatic", "qualification"}
           and document["schema"] == "p196.fixed185.historical-manifest-bindings.v1"
           and F.equal(document["selection"], SELECTION)
           and type(document["dependencies"]) is list and not document["dependencies"]
           and F.equal(document["nonautomatic"], NONAUTOMATIC)
           and F.equal(document["qualification"], QUALIFICATION),
           "Exact fixed185 table, two nonautomatic selections and no implicit dependency owners")
    rows = document["manifests"]
    B.need(type(rows) is list and len(rows) == 31, "Exactly thirty-one original manifest bodies")
    table, roles, paths = {}, [], []
    for row in rows:
        B.need(type(row) is dict, "Complete original table row")
        pin = H.exact_pin(row["identity"])
        blob = pin["git_blob"]
        B.need(blob in EXPECTED and blob not in table and 0 < pin["bytes"] <= MAX_BODY,
               "One exact selected whole body")
        for key, expected in EXPECTED[blob].items():
            B.need(F.equal(row.get(key), expected), "Exact selected original field: " + key)
        B.need(F.equal(B.identity(F.canonical(row)), ROW_PINS[blob]),
               "Complete selected table row, including every field identity and constraint")
        B.need(B.safe_path(row["canonical_path"]) and B.strings(row["original_roles"])
               and row["original_roles"] and len(set(row["original_roles"])) == len(row["original_roles"])
               and all(B.safe_path(p) for p in row["original_roles"])
               and row["top_level_fields"] == sorted(set(row["top_level_fields"]))
               and set(row["field_identities"]) == set(row["top_level_fields"])
               and type(row["links"]) is list and not row["links"],
               "Exact original roles, current destination and complete field domain")
        for field in row["field_identities"].values():
            H.exact_pin(field)
        table[blob] = row
        roles.extend(row["original_roles"])
        paths.append(row["canonical_path"])
    B.need(set(table) == set(EXPECTED) and len(roles) == len(set(roles)) == 37
           and set(roles) == set(ROLE_BODIES) and len(paths) == len(set(paths)) == 31,
           "Exact thirty-one-body and thirty-seven-role domain")
    B.need(document["selection"]["aggregate_origin_profile_selected"] is False,
           "A historical adapter cannot select an aggregate origin profile")
    return table


def bindings():
    global _BINDINGS
    if _BINDINGS is None:
        root = Path(__file__).resolve().parent
        for name, pin in DEPENDENCIES.items():
            B.need(F.equal(B.identity(B.read_regular(root, name, pin["bytes"])), pin),
                   "Exact retained validation dependency: " + name)
        raw = B.read_regular(root, DATA_FILE, MAX_TABLE)
        B.need(F.equal(B.identity(raw), DATA_PIN), "Whole exact fixed185 table")
        _BINDINGS = validate_table(F.strict(raw))
    return _BINDINGS


def utf16_position(text, position):
    B.need(type(text) is str and type(position) is int and position >= 0,
           "Typed original UTF16 coordinate")
    encoded = text.encode("utf-16-le")
    B.need(position * 2 <= len(encoded), "Original UTF16 coordinate is bounded")
    return len(encoded[:position * 2].decode("utf-16-le"))


def splice_text(text, position, before, after):
    B.need(type(before) is str and type(after) is str, "Literal original text span")
    offset = utf16_position(text, position)
    B.need(text[offset:offset + len(before)] == before, "Exact sequential original span preimage")
    return text[:offset] + after + text[offset + len(before):]



def envelope_texts(value, constraint):
    texts = []
    for side in ("before", "after"):
        if constraint["flat_text"]:
            pin, text = value[side], value[side + "_utf8"]
        else:
            pin, text = value[side]["pin"], value[side]["whole_utf8"]
        B.need(type(text) is str and len(text.encode("utf-8")) <= MAX_BODY
               and F.equal(B.content_pin(pin), constraint[side])
               and F.equal(B.identity(text.encode("utf-8")), constraint[side]),
               "Complete exact original " + side + " bytes")
        texts.append(text)
    B.need(texts[0] != texts[1], "A selected original derivative changes its complete bytes")
    for key in constraint["zero_counters"]:
        B.need(type(value[key]) is int and value[key] == 0, "Original zero invocation counter: " + key)
    for key in ("forward_exact", "inverse_exact"):
        if key in value:
            B.need(value[key] is True, "Original exact inverse observation")
    return texts


def verify_envelope(value, binding):
    c = binding["constraints"]
    before, after = envelope_texts(value, c)
    mode, byte_inverse, semantic_inverse = c["representation"], False, False
    edits_count = 0
    if mode == "sequential-utf16-spans":
        edits = value[c["edit_key"]]
        B.need(type(edits) is list and len(edits) == c["edit_count"],
               "Complete exact original sequential edit domain")
        forward, backward = before, after
        for index, edit in enumerate(edits):
            B.need(type(edit) is dict and type(edit[c["offset_key"]]) is int,
                   "Typed original sequential span")
            if "index" in edit:
                B.need(type(edit["index"]) is int and edit["index"] == index,
                       "Original sequential region index")
            forward = splice_text(forward, edit[c["offset_key"]], edit["before"], edit["after"])
        for edit in reversed(edits):
            backward = splice_text(backward, edit[c["offset_key"]], edit["after"], edit["before"])
        B.need(forward == after and backward == before, "Whole sequential text forward and inverse")
        byte_inverse, edits_count = True, len(edits)
    elif mode == "literal-substitution-forward":
        substitutions = value["literal_substitutions"]
        B.need(type(substitutions) is dict and F.equal(substitutions, dict(c["substitutions"])),
               "Original ordered literal substitutions, without executing the builder")
        forward, backward, counts = before, after, []
        for old, new in c["substitutions"]:
            B.need(type(old) is str and type(new) is str and old and new,
                   "Typed nonempty original literal substitution")
            counts.append(forward.count(old))
            forward = forward.replace(old, new)
        for (old, new), count in reversed(list(zip(c["substitutions"], counts))):
            B.need(backward.count(new) == count,
                   "Exact original forward and inverse occurrence counts, including a recorded no-op")
            backward = backward.replace(new, old)
        B.need(forward == after and backward == before, "Whole literal substitution forward and inverse")
        byte_inverse, edits_count = True, len(c["substitutions"])
    elif mode == "json-field-inverse":
        original, expected = F.strict(before.encode("utf-8")), F.strict(after.encode("utf-8"))
        B.need(type(original) is dict and type(expected) is dict,
               "Complete original manifest before and after objects")
        edits = value[c["edit_key"]]
        B.need(type(edits) is list and len(edits) == c["edit_count"] == len(c["field_presence"]),
               "Complete finite field edit domain")
        forward, backward, seen = copy.deepcopy(original), copy.deepcopy(expected), set()
        for edit, presence in zip(edits, c["field_presence"]):
            B.need(type(edit) is dict and type(presence) is dict
                   and set(presence) == {"key", "before_present", "after_present"}
                   and type(presence["before_present"]) is bool and type(presence["after_present"]) is bool,
                   "Typed original field-presence contract")
            key = presence["key"]
            B.need(type(key) is str and key not in seen, "One original edit per distinct top-level field")
            seen.add(key)
            if "path" in edit:
                B.need(edit["path"] == [key] and type(edit["before_present"]) is bool
                       and type(edit["after_present"]) is bool
                       and edit["before_present"] is presence["before_present"]
                       and edit["after_present"] is presence["after_present"],
                       "Original explicit one-field path and presence flags")
            else:
                B.need(edit["key"] == key, "Original field name")
            B.need((key in forward) is presence["before_present"]
                   and (key in backward) is presence["after_present"]
                   and F.equal(forward.get(key), edit["before"])
                   and F.equal(backward.get(key), edit["after"]), "Complete original field preimages")
            if presence["after_present"]:
                forward[key] = copy.deepcopy(edit["after"])
            else:
                forward.pop(key, None)
            if presence["before_present"]:
                backward[key] = copy.deepcopy(edit["before"])
            else:
                backward.pop(key, None)
        B.need(F.equal(forward, expected) and F.equal(backward, original),
               "Complete decoded JSON field forward and inverse")
        semantic_inverse, edits_count = True, len(edits)
    else:
        B.need(mode == "authenticated-pair-only",
               "Only an explicitly selected original pair representation")
    return {"historical_envelope_representation": mode, "historical_edit_count": edits_count,
            "complete_original_pair_identities": {"before": c["before"], "after": c["after"]},
            "whole_literal_byte_inverse_checked": byte_inverse,
            "whole_decoded_json_inverse_checked": semantic_inverse,
            "json_renderer_bytes_reconstructed": False,
            "original_builder_or_controller_executed": False,
            "pair_only_has_no_inferred_transform": mode == "authenticated-pair-only"}

def verify_ffba_inline(value, binding):
    c, selection, provider = binding["constraints"], value["source_selection"], value["provider_policy"]
    for field in ("source_selection", "excluded_prior_source_ids"):
        B.need(F.equal(B.identity(F.canonical(value[field])), binding["field_identities"][field]),
               "Exact selected original inline lineage and excluded-source field: " + field)
    count = selection["source_count"]
    B.need(type(count) is int and count == c["source_count"] and count in (2, 3)
           and type(selection["native_entries_at_preparation"]) is int
           and selection["native_entries_at_preparation"] == 0
           and "authoritative_source_only_selection" not in selection,
           "Exact complete inline source selection, with no invented external selection owner")
    rows = selection["source_order"]
    B.need(type(rows) is list and len(rows) == count
           and value["unentered_original_admissions"] == [], "Exact fresh-source domain without inherited continuation")
    modules, sources, vector = set(), set(), []
    for index, row in enumerate(rows, 1):
        B.need(type(row) is dict and type(row["target_index"]) is int and row["target_index"] == index
               and B.module(row["module"]) and row["module"] not in modules
               and B.strings(row["imports"]) and all(B.module(m) for m in row["imports"])
               and len(row["imports"]) == len(set(row["imports"]))
               and B.strings(row["ordered_audits"])
               and len(row["ordered_audits"]) == len(set(row["ordered_audits"]))
               and B.strings(row["imported_type_checks"])
               and len(row["imported_type_checks"]) == len(set(row["imported_type_checks"]))
               and set(row["imported_type_checks"]) <= set(row["ordered_audits"])
               and row["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION",
               "Every original module, import, audit, type check and fresh-entry kind")
        if "consumed_predecessor" in row and row["consumed_predecessor"] is not None:
            predecessor = row["consumed_predecessor"]
            B.need(type(predecessor) is str and len(predecessor) == 40
                   and all(char in "0123456789abcdef" for char in predecessor)
                   and B.strings(value["excluded_prior_source_ids"])
                   and predecessor in value["excluded_prior_source_ids"]
                   and all(predecessor != B.content_pin(other["source"])["git_blob"] for other in rows),
                   "A consumed predecessor is excluded historical provenance, never a selected current source")
        pin = B.content_pin(row["source"])
        B.need(pin["git_blob"] not in sources, "Each selected original source identity is distinct")
        sources.add(pin["git_blob"])
        modules.add(row["module"])
        vector.append(len(row["ordered_audits"]))
    B.need(F.equal(vector, c["audit_vector"])
           and F.equal(selection["inline_audit_vector"], vector)
           and F.equal(selection["imported_audit_vector"], vector),
           "Complete exact original ordered audit vectors")
    edges, pairs = selection["selected_target_dependencies"], set()
    B.need(type(edges) is list and len(edges) == c["edge_count"]
           and len(c["edge_keys"]) == len(edges), "Exact original selected-parent edge domain")
    for edge, fields in zip(edges, c["edge_keys"]):
        B.need(type(edge) is dict and sorted(edge) == fields,
               "Exact original selected-parent field shape")
        consumer_key = "target_index" if "target_index" in edge else "consumer_index"
        provider_key = "dependency_index" if "dependency_index" in edge else "provider_index"
        child_index, parent_index = edge[consumer_key], edge[provider_key]
        B.need(type(child_index) is int and type(parent_index) is int
               and 1 <= parent_index < child_index <= count
               and (child_index, parent_index) not in pairs,
               "A distinct dependency precedes its consumer in the original plan")
        pairs.add((child_index, parent_index))
        parent, child = rows[parent_index - 1], rows[child_index - 1]
        B.need(edge["module"] == parent["module"] and edge["module"] in child["imports"]
               and F.equal(B.content_pin(edge["source"]), B.content_pin(parent["source"]))
               and edge["required_status"] == "REQUIRE_FULL_PASS",
               "The exact future same-run parent PASS is required, not observed by this adapter")
    numeric = ("count", "project_source_compiles", "project_source_replays", "archive_donors",
               "raw_Git_objects", "bounded_zlib_objects", "required_union", "retained_unused",
               "full_union_after_all_selected_PASS")
    B.need(all(type(provider[key]) is int and provider[key] >= 0 for key in numeric)
           and provider["count"] == c["provider_count"] and provider["count"] in (2, 10, 12)
           and provider["source_object_bytes_unchanged"] is True
           and provider["project_source_compiles"] == provider["project_source_replays"]
               == provider["archive_donors"] == provider["retained_unused"] == 0
           and provider["raw_Git_objects"] + provider["bounded_zlib_objects"] == provider["count"]
           and provider["bounded_zlib_objects"] == 1
           and provider["required_union"] == provider["count"]
           and provider["full_union_after_all_selected_PASS"] == provider["count"] + count,
           "Copied original providers and conditional future totals retain their exact distinct scopes")
    for name in ("source_catalog", "provider_catalog", "standard_object_catalog"):
        B.content_pin(value[name])
    preparation = value["preparation"]
    B.need(F.equal(preparation, c["original_preparation"])
           and all(type(preparation[key]) is int and preparation[key] == 0 for key in
                   ("object_payloads_acquired", "accepted_provider_compiles", "accepted_provider_replays",
                    "native_processes", "source_entry_claims", "ref_mutations")),
           "The original preparation acquired no objects and entered no source or replay")
    review = value["review_evidence"]
    B.need(type(review["source_reviews"]) is list and len(review["source_reviews"]) == count
           and [row["status"] for row in review["source_reviews"]] == c["source_peer_statuses"]
           and all(row["status"] == "CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"
                   for row in review["source_reviews"])
           and review["Root_freeze_review"]["status"] == c["root_freeze_status"]
           and review["current_distinct_control_review"]["status"] == c["distinct_control_status"],
           "All original peer and freeze versions retain their source-only or prepared qualification")
    policy = value["root_binding_details"]
    B.need(F.equal(policy, c["original_root_binding"])
           and policy["schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
           and type(policy["source_binding_count"]) is int and policy["source_binding_count"] == count
           and type(policy["source_binding_exact_field_count"]) is int
           and policy["source_binding_exact_field_count"] == 31
           and policy["current_admission_schema"] == "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",
           "Exact conditional original binding schema is preserved without creating current authority")
    B.content_pin(policy["typed_renderer"])
    budget = value["execution_budget"]
    B.need(type(budget["target_native_process_maximum"]) is int
           and budget["target_native_process_maximum"] == 3 * count
           and type(budget["verification_stages_per_entered_target"]) is int
           and budget["verification_stages_per_entered_target"] == 3
           and budget["per_process_limits_unchanged"] is True
           and budget["job_and_wall_deadlines_unchanged"] is True,
           "All three original native gates and existing job limits remain required")
    B.need(F.equal(value["limits"], {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
           and value["runtime"]["version"] == "4.19.0"
           and F.equal(value["checker"], {"commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
                    "repository": "https://github.com/leanprover/lean4checker", "tag": "v4.19.0"})
           and B.strings(value["allowed_axioms"]) and len(value["allowed_axioms"]) == 3
           and set(value["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
           "Original compiler, official checker, axiom and resource policy")
    route = value["read_only_route"]
    B.need(route["API_methods"] == "GET_ONLY"
           and type(route["request_hard_cap"]) is int and route["request_hard_cap"] == 750
           and type(route["entry_request_reserve"]) is int and route["entry_request_reserve"] == 150
           and F.equal(route["permissions"], {"actions": "read", "contents": "read", "issues": "read"})
           and type(value["repository_api_mutations"]) is int and value["repository_api_mutations"] == 0
           and type(value["maximum_artifacts"]) is int and value["maximum_artifacts"] == 16,
           "Exact original read-only request, artifact and mutation limits")
    return {"historical_planned_sources": count, "historical_planned_ordered_axioms": sum(vector),
            "historical_source_identities": [B.content_pin(row["source"]) for row in rows],
            "historical_manifest_status": value["status"], "historical_planned_parent_edges": len(edges),
            "historical_copied_provider_count": provider["count"],
            "historical_unentered_continuation_candidates": 0, "required_parent_pass_observed_here": False,
            "current_source_binding_authority": False, "copied_provider_execution_credit": 0,
            "external_catalog_payloads_read": False}


def verify_held_type(value, binding):
    c, counts = binding["constraints"], value["counts"]
    subject, old, driver = value["subject"], value["original_authority"]["complete_subject_evidence"], value["corrected_type_descriptor"]
    B.need(F.equal(counts, c["counts"]) and all(type(n) is int and n >= 0 for n in counts.values())
           and counts["held_subjects"] == counts["drivers"] == 1
           and counts["new_sources"] == counts["source_consumption_delta"] == 0,
           "Only the single held original subject and a separate corrected type-driver plan")
    B.need(F.equal(old["disposition"], c["original_disposition"])
           and old["disposition"]["status"] == "SOURCE_PASS_TYPE_REJECTED"
           and old["disposition"]["consumed"] is True and old["disposition"]["admitted"] is False
           and old["original_object"]["admitted"] is False
           and old["module"] == subject["module"] == driver["module"]
           and F.equal(B.content_pin(old["source"]), B.content_pin(subject["source"]))
           and F.equal(B.content_pin(old["disposition"]["source"]), B.content_pin(subject["source"]))
           and F.equal(B.content_pin(old["disposition"]["held_object"]), B.content_pin(subject["held_object"]))
           and F.equal(B.content_pin(old["original_object"]["pin"]), B.content_pin(subject["held_object"])),
           "Original source consumption, failed imported types and unadmitted held object remain distinct")
    B.need(F.equal(B.content_pin(driver["source"]), B.content_pin(subject["corrected_driver"]))
           and driver["source"]["bytes"] == counts["driver_bytes"]
           and type(driver["public_type_count"]) is int and driver["public_type_count"] == counts["public_types"]
           and type(driver["structure_field_count"]) is int
           and driver["structure_field_count"] == counts["structure_fields"]
           and B.strings(driver["audits"]) and len(driver["audits"]) == len(set(driver["audits"])) == counts["ordered_audits"]
           and F.equal(value["expected_public_type_names"], c["expected_public_type_names"])
           and len(set(value["expected_public_type_names"])) == counts["public_types"]
           and F.equal(value["held_target"]["public_type_audit"], driver)
           and F.equal(value["public_type_audits_by_module"], {subject["module"]: driver})
           and F.equal(B.content_pin(value["held_target"]["source"]), B.content_pin(subject["source"]))
           and F.equal(value["baseline"], value["current_authority"]),
           "Exact corrected type descriptor, complete public type list and held-source joins")
    gate = value["proof_gate"]
    B.need(F.equal(gate, c["original_proof_gate"])
           and type(gate["original_source_compiler_invocations"]) is int
           and gate["original_source_compiler_invocations"] == 0
           and type(gate["type_compiler_invocations_upper_bound"]) is int
           and gate["type_compiler_invocations_upper_bound"] == 1
           and gate["automatic_retry_allowed"] is False,
           "A held-object type-only plan cannot retry or recompile its original source")
    preservation = value["preservation"]
    B.need(preservation["original_source_evidence_retained_with_original_origin"] is True
           and preservation["qualified_objects_and_held_object_not_recompiled"] is True
           and type(preservation["runner_ref_changes"]) is int and preservation["runner_ref_changes"] == 0
           and type(preservation["old_original_endpoint_requests"]) is int
           and preservation["old_original_endpoint_requests"] == 0
           and F.equal(value["limits"], {"timeout_seconds": 1200, "address_space_bytes": 6442450944, "jobs": 1})
           and value["runtime"]["official_asset_id"] == 250981932,
           "Original preservation, official runtime and finite process limits")
    return {"historical_source_disposition": old["disposition"]["status"],
            "historical_source_consumed": True, "historical_source_admitted": False,
            "historical_held_object_admitted": False, "historical_corrected_type_plan": B.content_pin(driver["source"]),
            "historical_planned_public_types": counts["public_types"],
            "historical_planned_structure_fields": counts["structure_fields"],
            "historical_planned_ordered_axioms": counts["ordered_audits"],
            "corrected_type_pass_observed_here": False, "current_source_consumption_delta": 0}


def verify_transport(value, binding):
    c = binding["constraints"]
    B.need(value["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT" and value["no_proof_execution"] is True
           and type(value["original_run"]) is int and value["original_run"] == c["original_run"]
           and type(value["artifact_id"]) is int and value["artifact_id"] == c["artifact_id"]
           and F.equal(value["limits"], c["limits"])
           and all(type(n) is int and n > 0 for n in value["limits"].values()),
           "Exact original one-transport plan and unchanged finite bounds")
    B.need(F.equal(value["allowed_members"], c["allowed_members"])
           and B.strings(value["allowed_members"])
           and len(value["allowed_members"]) == len(set(value["allowed_members"])) == 5
           and all(B.safe_path(path) for path in value["allowed_members"])
           and value["object_member"] in value["allowed_members"]
           and B.safe_path(value["package_member"]) and value["package_member"].endswith(".tar.gz"),
           "Exact original package and five allowed member names")
    outer = value["outer_archive"]
    B.need(type(outer) is dict and set(outer) == {"bytes", "sha256"}
           and type(outer["bytes"]) is int and 0 < outer["bytes"] <= c["limits"]["tar_bytes"]
           and B.digest(outer["sha256"], 64),
           "Original outer archive has only its recorded byte and SHA256 identity")
    for key in ("package", "object", "source", "original_receipt", "root_adoption",
                "controller", "workflow", "distinct_root_review"):
        B.content_pin(value[key])
    return {"historical_transport_run": value["original_run"],
            "historical_transport_artifact": value["artifact_id"],
            "historical_allowed_members": list(value["allowed_members"]),
            "historical_no_proof_execution": True, "transport_executed_here": False,
            "original_endpoint_requests_here": 0, "transport_payloads_rehashed_here": False}


def verify_metadata(value, binding):
    H.compare_record(value, binding)
    kind = binding["kind"]
    if kind == "literal-parts-metadata":
        result = H.verify_literal_parts(value, binding)
    elif kind == "finite196-control":
        result = H.verify_finite196(value, binding)
    elif kind == "finite196-envelope":
        result = verify_envelope(value, binding)
    elif kind == "held-type-only":
        result = verify_held_type(value, binding)
    elif kind == "ffba-inline-control":
        result = verify_ffba_inline(value, binding)
    else:
        B.need(kind == "object-transport-metadata", "No unknown fixed185 historical record kind")
        result = verify_transport(value, binding)
    return {**result, "complete_nested_identity_fields": binding["metadata_census"]["complete_identities"],
            "historical_status_fields": B.status_fields(value), "historical_fields_only": True,
            "current_compilation_claimed": False, "current_official_replay_credit": 0,
            "native_invocations": 0, "native_acceptance": False, "proof_promotion": False,
            "runtime_authority_granted": False, "source_or_object_execution": False,
            "external_payloads_rehashed": False, "current_origin_profile_admitted": False}


def inspect(name, value, rows, *, root, validator_role=None):
    role = name if validator_role is None else validator_role
    if not claims(name, value, validator_role):
        return None
    scope = "exact fixed185 original bytes, roles and historical constraints; no current authority"
    try:
        B.need(B.safe_path(role) and role in ROLE_BODIES, "An exact selected original manifest role is mandatory")
        table = bindings()
        binding = table[ROLE_BODIES[role]]
        B.need(name in (role, binding["canonical_path"]), "Exact original or selected current path")
        parsed, raw = H.load_object(root, name, binding["identity"])
        B.need(F.equal(parsed, value), "Typed parsed value differs from complete original bytes")
        metadata = verify_metadata(parsed, binding)
        current, observed = name == binding["canonical_path"], B.identity(raw)
        rows.append({"manifest": name, "declared_path": role, "resolved_path": name,
                     "role": "fixed185-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_payload_authenticated": current, "historical_source_view": not current,
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": role, "schema": scope, "status": "inspected",
                "original_schema": binding["schema"], "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"],
                "current_payload_authenticated": current, "historical_source_view": not current,
                "local_dependency_receipts": [], **metadata,
                "note": "Exact historical metadata and whole original text pairs remain source-scoped. "
                        "Prepared plans, copied providers and held objects confer no current source acceptance, "
                        "official replay, origin-profile admission or external-payload custody."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False, "native_acceptance": False,
                "current_official_replay_credit": 0, "runtime_authority_granted": False,
                "current_origin_profile_admitted": False}
