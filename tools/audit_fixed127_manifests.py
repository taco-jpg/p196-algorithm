"""Exact fixed127 historical manifest roles and finite FFBA4/5 source joins.

Original bytes and recorded scopes are preserved. No source/object is executed,
no earlier evidence is relabelled current, and no origin profile is selected.
"""
import json
from pathlib import Path
import audit_fixed_original_manifests as B
import audit_fixed99_ffba_manifests as F
import audit_fixed210_manifests as G
import audit_fixed_interval_manifests as I

DATA_FILE = "fixed127_manifest_bindings.json"
DATA_PIN = json.loads("{\"bytes\":139913,\"sha256\":\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\",\"git_blob\":\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\"}")
DEPENDENCIES = json.loads("{\"audit_fixed_original_manifests.py\":{\"bytes\":31784,\"sha256\":\"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1\",\"git_blob\":\"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7\"},\"audit_fixed99_ffba_manifests.py\":{\"bytes\":42137,\"sha256\":\"121f42d66f284091c404b30982cfcf1a1733fa4bcb683a21069d0513675134bd\",\"git_blob\":\"00d6420b6fc98e18432d55119f73ce764c6273c9\"},\"audit_fixed177_manifests.py\":{\"bytes\":41697,\"sha256\":\"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20\",\"git_blob\":\"61a1ffbab46a347ff6e045416a5759c15de1e17e\"},\"audit_fixed176_manifests.py\":{\"bytes\":72129,\"sha256\":\"b86bbb2b44740e4e1ca0f06a6f420997ff6f528bd97ea5d03358c377ea3aa24a\",\"git_blob\":\"9fb2b80c39ca015240b746fb02e3ce70eade1b7e\"},\"audit_fixed210_manifests.py\":{\"bytes\":100067,\"sha256\":\"bd3d2c2cd810862824ed967c3b7307a3112313efa4b53aca420a59776c08a607\",\"git_blob\":\"89dc20c1d2fc2cef6fd75b6c5111730c4278b69a\"},\"audit_fixed_interval_manifests.py\":{\"bytes\":106205,\"sha256\":\"6dece2ded14a292f358de445c46c69d21028f7f846109a720c329c26c5fe20f3\",\"git_blob\":\"c3e41c58c57ec13cbf34a8979dd3a44bde50443d\"},\"fixed_interval_manifest_bindings.json\":{\"bytes\":540582,\"sha256\":\"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273\",\"git_blob\":\"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6\"}}")
EXPECTED = json.loads("{\"a017fd6c4b5ad7d9c5f09387ea50ba852986feca\":{\"identity\":{\"bytes\":190163,\"sha256\":\"983f339fcda47671e2338fbc24519e9aaf4875193a4ab5e62c1812eec8744501\",\"git_blob\":\"a017fd6c4b5ad7d9c5f09387ea50ba852986feca\"},\"canonical_path\":\"research/orbit196/direct-overflow/actual-prefix-clock/control-records/manifest--a017fd6c4b5a.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp305/Native154Clock2OriginalManifest.json\"],\"schema\":\"P196_ROOT972_HOSTED9187DE_ORIGINAL_BLOB_MANIFEST_V1\",\"recorded_status\":\"ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION\",\"kind\":\"clock2-original-publication\"},\"03e6c849f8d29dc4f77bfe883af56958537eda8a\":{\"identity\":{\"bytes\":1105857,\"sha256\":\"a9a95822d6a5d1422f7a81fe81d6f0803e48c8a8f62e5e4c08858af5e55d0b11\",\"git_blob\":\"03e6c849f8d29dc4f77bfe883af56958537eda8a\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-c-one-manifest--03e6c849f8d2.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp307/Native154RootCOneManifest.json\"],\"schema\":\"p196.native154.c-one.current-dependencies.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"d27399a3e7055b0e8adbae8f870da7378f2f8f4d\":{\"identity\":{\"bytes\":4963,\"sha256\":\"ea8180290461448381043dc4dfc7c381d344913d025dff063359810e8341c730\",\"git_blob\":\"d27399a3e7055b0e8adbae8f870da7378f2f8f4d\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger153-literal-parts-manifest--d27399a3e705.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp309/ledger153LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"f4bcf77059b258a1afd33d8f744257edcb664b02\":{\"identity\":{\"bytes\":4797,\"sha256\":\"a6b470599619fd66c11c923c487f25bab1ed88156bb8d2130f133fdf9e8d10ef\",\"git_blob\":\"f4bcf77059b258a1afd33d8f744257edcb664b02\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger153-clock2-literal-parts-manifest--f4bcf77059b2.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp310/ledger153Clock2LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"bf3cb34ae459822ea6c98cc440f48171b2cc81c2\":{\"identity\":{\"bytes\":73824,\"sha256\":\"050bc137207bdd08dbf1045df307e35de47f1ffe9bb1ab313830523e014403fc\",\"git_blob\":\"bf3cb34ae459822ea6c98cc440f48171b2cc81c2\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--bf3cb34ae459.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native1/MANIFEST.json\",\"research/checkpoints/494839-finite196-native1/original-result/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE1_MANIFEST_V1\",\"recorded_status\":\"FROZEN_PENDING_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"97e4be23f21922b2b65b4ec16adf3bc150dc1f34\":{\"identity\":{\"bytes\":1108,\"sha256\":\"d6bf6b04ae40b1473e287633e80ea4867381aa4ea7d6f1925653489ed964d952\",\"git_blob\":\"97e4be23f21922b2b65b4ec16adf3bc150dc1f34\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-checks--97e4be23f219.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native1/peer-runtime/MANIFEST_CHECKS.json\"],\"schema\":\"P196_FINITE196_NATIVE1_RUNTIME_MANIFEST_PEER_CHECKS_V1\",\"recorded_status\":\"MANIFEST_COMPATIBLE_WHOLE_EXECUTABLE_PEER_PENDING\",\"kind\":\"finite196-peer-checks\"},\"0ad7d26e2d7bec94773008a1fd7a396e2b4bc1b5\":{\"identity\":{\"bytes\":4936,\"sha256\":\"1c97fa3ba085fea86da4a0b42f634a0a2031c568b30f9ca0f26d6e795ef68e19\",\"git_blob\":\"0ad7d26e2d7bec94773008a1fd7a396e2b4bc1b5\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inputs--0ad7d26e2d7b.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native1/peer-runtime/MANIFEST_INPUTS.json\"],\"schema\":\"P196_FINITE196_NATIVE1_RUNTIME_MANIFEST_REVIEW_INPUTS_V1\",\"recorded_status\":null,\"kind\":\"finite196-peer-inputs\"},\"68898fd9c22682acefe749d9b75a6f3b42956c4a\":{\"identity\":{\"bytes\":71892,\"sha256\":\"1dcfbcff4808298dc1b3305f7a98e85a57fae504125767195da36c5b58aad86d\",\"git_blob\":\"68898fd9c22682acefe749d9b75a6f3b42956c4a\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--68898fd9c226.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native2/MANIFEST.json\",\"research/checkpoints/494839-finite196-native2/original-result/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE2_MANIFEST_V1\",\"recorded_status\":\"FIXED_FIVE_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"480d14f415c4800d92545f02d50aafe3a6699f5b\":{\"identity\":{\"bytes\":69730,\"sha256\":\"41798500a9e78fdb0d7f536217e106339b74853d7a4a1f761d9a47b72ab9e60d\",\"git_blob\":\"480d14f415c4800d92545f02d50aafe3a6699f5b\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--480d14f415c4.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native3/MANIFEST.json\",\"research/checkpoints/494839-finite196-native3/original-result/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE3_MANIFEST_V1\",\"recorded_status\":\"FIXED_FOUR_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"bd6320dbd068258f913ce35a8b2863c80ca25856\":{\"identity\":{\"bytes\":6229,\"sha256\":\"380eecfa7691ed2e2f0d020a5fa732c98bfb0d376279ac86959bcf3f7c4c47c5\",\"git_blob\":\"bd6320dbd068258f913ce35a8b2863c80ca25856\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--bd6320dbd068.json\",\"original_roles\":[\"research/checkpoints/494839-modular-object-recovery/MANIFEST.json\"],\"schema\":\"P196_ARCHIVED_MODULAR_OBJECT_RECOVERY_V1\",\"recorded_status\":\"SOURCE_AND_OLD_SUCCESS_RECEIPTS_CHECKED_BYTES_ONLY_RECOVERY_REQUEST\",\"kind\":\"archive-recovery-metadata\"},\"d9b41fc96daa6f8569f7f1403035483a355b489f\":{\"identity\":{\"bytes\":94557,\"sha256\":\"9c870544759b21c94d36818caa75429279d597f813f9730400f0b9ba07953f5b\",\"git_blob\":\"d9b41fc96daa6f8569f7f1403035483a355b489f\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--d9b41fc96daa.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-history-bridge-four-source-artifact-only/MANIFEST.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-port-results123/native-four/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"5ba2745774b947df62091b4f4b892dfb22a5dca3\":{\"identity\":{\"bytes\":93857,\"sha256\":\"3b22772667a98f1f458851df143bd6ae9d0bbe1408931a39945ef11034b10b13\",\"git_blob\":\"5ba2745774b947df62091b4f4b892dfb22a5dca3\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--5ba2745774b9.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-history-bridge-four-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"65b4d0f0bd27cf0da81c773078b13a435455ee9e\":{\"identity\":{\"bytes\":91859,\"sha256\":\"95ca36e107608b254c566f83d8db9448c400fc7230e1b03366b5678b77899a75\",\"git_blob\":\"65b4d0f0bd27cf0da81c773078b13a435455ee9e\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--65b4d0f0bd27.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-following-five-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"06cde30057d1baa214792cf0ad80ec83cb90bac6\":{\"identity\":{\"bytes\":91159,\"sha256\":\"cb8f8446227f925977190e76cc9abe36dc6469d7f6365a5edcee2d1920bd993b\",\"git_blob\":\"06cde30057d1baa214792cf0ad80ec83cb90bac6\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--06cde30057d1.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-following-five-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"c59d1a4e027a5a9843737b5b0a17953bf2e769a2\":{\"identity\":{\"bytes\":1050,\"sha256\":\"9ebf16ab29207eeba235ee1cf09416e680f30956e1b488ab8158b597d1e02e03\",\"git_blob\":\"c59d1a4e027a5a9843737b5b0a17953bf2e769a2\"},\"canonical_path\":\"research/digit-carry/stock-birth/scalar-aliases/control-records/manifest--c59d1a4e027a.json\",\"original_roles\":[\"research/checkpoints/scalar-alias-two-stocks/manifest.json\"],\"schema\":null,\"recorded_status\":null,\"kind\":\"scalar-alias-metadata\"},\"efb0ee7a33be60c902152b36398171d48e8d4446\":{\"identity\":{\"bytes\":1359,\"sha256\":\"15850ea2d8768d8d0ed09c0cd0eceb4f8ab2354035914b2431acc697559f4b7a\",\"git_blob\":\"efb0ee7a33be60c902152b36398171d48e8d4446\"},\"canonical_path\":\"research/digit-carry/stock-birth/neutral-p53-relays/control-records/manifest--efb0ee7a33be.json\",\"original_roles\":[\"research/checkpoints/short-neutral-p53-relay/manifest.json\"],\"schema\":null,\"recorded_status\":null,\"kind\":\"neutral-relay-metadata\"}}")
LOCAL = json.loads("{\"616471601970709ea41ad150232e2e7e8e4e10d2\":{\"identity\":{\"bytes\":18280,\"sha256\":\"6fbe37efbb1ace4344f6d7d3cbf278181c9f30117f10d9b6be77bb1e158a7cae\",\"git_blob\":\"616471601970709ea41ad150232e2e7e8e4e10d2\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--616471601970.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-history-bridge-four-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_ORIGINAL_HISTORY_BRIDGE_FOUR_SOURCE_SELECTION_V1\",\"recorded_status\":\"SOURCE_ONLY_ALL_DISTINCT_REVIEWS_CLOSED_NATIVE_PENDING\"},\"472a8d2c07eea4dc4791c392f01751abfae19d5b\":{\"identity\":{\"bytes\":19803,\"sha256\":\"aa0c1aa2dfdbd2cd4459bf4a4db89bf34341c03b28f9e6d9613e6492f6ac1de9\",\"git_blob\":\"472a8d2c07eea4dc4791c392f01751abfae19d5b\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--472a8d2c07ee.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-following-five-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_ORIGINAL_K7_FOLLOWING_FIVE_SOURCE_SELECTION_V1\",\"recorded_status\":\"FIVE_FRESH_SOURCES_ALL_DISTINCT_PEERS_CLOSED_NATIVE_PENDING\"}}")
ROW_PINS = json.loads("{\"a017fd6c4b5ad7d9c5f09387ea50ba852986feca\":{\"bytes\":5916,\"sha256\":\"b7d7f919b7a95f5b84f24f677688b2f36dc3446828133b4d0a281a7fd0573665\",\"git_blob\":\"5ac3b5526e054331540e95234eda99562d9e198a\"},\"03e6c849f8d29dc4f77bfe883af56958537eda8a\":{\"bytes\":2262,\"sha256\":\"19e055dd66e95cd2736cf0ba27fcf3cfbde0f2e2323f3befd7f8cc6c9ec158b7\",\"git_blob\":\"684994a97427f03e40bf0f8b25dd8db62cb43f01\"},\"d27399a3e7055b0e8adbae8f870da7378f2f8f4d\":{\"bytes\":3251,\"sha256\":\"1c0f002e85e3e49a71315985610bf0602a1e2948b02a9f79019a3f5d4f4c0926\",\"git_blob\":\"d2947d65c5a8e27149d7650b3938a992df5c811d\"},\"f4bcf77059b258a1afd33d8f744257edcb664b02\":{\"bytes\":2925,\"sha256\":\"8b9fb7988a86476f33c7fb9d9649641601a85b94756212dbdbdd504084abd1c9\",\"git_blob\":\"01532f0a95fa44693803a7c987f9d47f78a3bd35\"},\"bf3cb34ae459822ea6c98cc440f48171b2cc81c2\":{\"bytes\":4528,\"sha256\":\"89bf594b2bca83b95c9378e971033bdde8535659789a155e23e1e09a341fac2a\",\"git_blob\":\"182befff87287279e4ced70c70e34e368fc12bae\"},\"97e4be23f21922b2b65b4ec16adf3bc150dc1f34\":{\"bytes\":4082,\"sha256\":\"050640ad669a4a6f58021330e0dcc51c17d79f949351438ed210bbf34a84b10b\",\"git_blob\":\"5167d5c7363ccca609e263f64c1857a178c0437b\"},\"0ad7d26e2d7bec94773008a1fd7a396e2b4bc1b5\":{\"bytes\":3675,\"sha256\":\"59e57fa28abd4f1974c37f5c241e6cef5d68ba6e16177d76b0e1269b7ab1d869\",\"git_blob\":\"1f1aeb37c08e590499e0fee52592fad46fd8fc7c\"},\"68898fd9c22682acefe749d9b75a6f3b42956c4a\":{\"bytes\":4636,\"sha256\":\"d2734e936c5a965f09f256b8bf1b812c47f8a81170fbbccc205bf9aca9f298c4\",\"git_blob\":\"1387b0e2fdb8cdca0a7507ab375e6325a8ecda30\"},\"480d14f415c4800d92545f02d50aafe3a6699f5b\":{\"bytes\":4880,\"sha256\":\"d1a7da0048d35bf46984fca2ad841bd57dab5616f8e181d112027d923a91c5b3\",\"git_blob\":\"d66611d11e0a6fff2f4daa855b93218afeafa699\"},\"bd6320dbd068258f913ce35a8b2863c80ca25856\":{\"bytes\":2760,\"sha256\":\"5facaa33868875f6e7e98917430b4a8673b8c42ef584bc9896b40c4aa474d8c7\",\"git_blob\":\"1be5ac47f668642adc735e06faaa7003f46d220a\"},\"d9b41fc96daa6f8569f7f1403035483a355b489f\":{\"bytes\":13287,\"sha256\":\"69e5275e8853d9ef7d594bb9ae877523556b6e28a2ffec88d752b55cb2838409\",\"git_blob\":\"0a017ee9578a189c4b9cb6857015519a8adc6a29\"},\"5ba2745774b947df62091b4f4b892dfb22a5dca3\":{\"bytes\":13045,\"sha256\":\"4e1c2a9be789d097f0b82d564bb40cde7e4fde68a35c62e4a3d09177d112e255\",\"git_blob\":\"6a655aabe61d78bb57ea5b797f28f34c18509417\"},\"65b4d0f0bd27cf0da81c773078b13a435455ee9e\":{\"bytes\":12947,\"sha256\":\"a11aee43f0cc5567bffcc7f77f961fb24e75a92f4b05d2a8e7e70f3066528aed\",\"git_blob\":\"1200475e4506ec59eb8831cc20c44b2911430e25\"},\"06cde30057d1baa214792cf0ad80ec83cb90bac6\":{\"bytes\":13033,\"sha256\":\"720e303fd4671b43fa15c748706c98a71e7adba371e0dbe6f586452b411809a9\",\"git_blob\":\"129d1e41b7240f34a938c1cd15636b571c145b45\"},\"c59d1a4e027a5a9843737b5b0a17953bf2e769a2\":{\"bytes\":1866,\"sha256\":\"5aa1fb97c3c70833ef67d3ab5d218467c66dac53549b2cfadb0d8061b9154676\",\"git_blob\":\"ef2866284598a6ba8f16a3fd1e6d0c7b92365990\"},\"efb0ee7a33be60c902152b36398171d48e8d4446\":{\"bytes\":2633,\"sha256\":\"ffa870f25308b8da06f43c25692482965c71508c9bccc3ea8a2da8e166a6a078\",\"git_blob\":\"77cfa91cd4be3a23e7c2e86bb2d872ef1919a543\"},\"616471601970709ea41ad150232e2e7e8e4e10d2\":{\"bytes\":3187,\"sha256\":\"d7a56936f21ff13c8f89b83f6c7adee1f21e6e064fd6f72473294c7d19d6abbc\",\"git_blob\":\"5bcbbca64eea1ead5809d225f637057c84b25134\"},\"472a8d2c07eea4dc4791c392f01751abfae19d5b\":{\"bytes\":3140,\"sha256\":\"b9515568629421f07edd4e629e40ed472a628380a440b512c67104d2f9e6fad6\",\"git_blob\":\"422cd2a7afa390ddb7fde20a9b90dca64bcf59a5\"}}")
NONAUTOMATIC = json.loads("[{\"identity\":{\"bytes\":18702,\"sha256\":\"101098a273430e280948ea5961149e268f001fa48ba7089df930e20489c5190f\",\"git_blob\":\"1933d5b3ac441c3096863e27fb6a936e28b7d8d6\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-frozen-source-selection--1933d5b3ac44.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp304/Native153FrozenSourceSelection.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":10919,\"sha256\":\"d4262a8c15641130c0e5bf58b018774b005cafbcc8baecc28781566f939005af\",\"git_blob\":\"f30930ad88121fa890b010c365c3f0711bffdcec\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-source-selection--f30930ad8812.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp309/Native154SourceSelection.json\",\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp310/Native154SourceSelection.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":18280,\"sha256\":\"6fbe37efbb1ace4344f6d7d3cbf278181c9f30117f10d9b6be77bb1e158a7cae\",\"git_blob\":\"616471601970709ea41ad150232e2e7e8e4e10d2\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--616471601970.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-history-bridge-four-source-artifact-only/SOURCE_SELECTION.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":19803,\"sha256\":\"aa0c1aa2dfdbd2cd4459bf4a4db89bf34341c03b28f9e6d9613e6492f6ac1de9\",\"git_blob\":\"472a8d2c07eea4dc4791c392f01751abfae19d5b\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--472a8d2c07ee.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-following-five-source-artifact-only/SOURCE_SELECTION.json\"],\"automatic_manifest_admission\":false}]")
SELECTION = json.loads("{\"actual_commit\":\"5d2210c9586aa6bead21558d7f12c925a3b9da86\",\"actual_tree\":\"259091c9c7af9f0e6e05dfe792e425bb6374f8a1\",\"automatic_bodies\":16,\"automatic_original_roles\":20,\"new_automatic_bodies\":15,\"existing_alias_new_roles\":1,\"nonautomatic_selection_bodies\":4,\"nonautomatic_selection_roles\":5,\"new_selection_dependencies\":2,\"total_original_bodies\":20,\"total_original_roles\":25,\"aggregate_origin_profile_selected\":false}")
MAX_TABLE = 540582
MAX_BODY = 1425446
MAX_NODES = 200000
MAX_DEPTH = 64
CLOCK_BLOB = "a017fd6c4b5ad7d9c5f09387ea50ba852986feca"
LEGACY_CLOCK_ROLE = "research/checkpoints/direct196-5c8c/root224/clock9187/MANIFEST.json"
EARLIER_FINITE196 = json.loads("{\"git_blob\":\"38512140fdaa1b08c2f3ff219b7d7c82e17c7204\",\"bytes\":73122,\"sha256\":\"cd0e1071d3bf7ab7ebf08ffaacc3ad590c607bc6c8abb880425a4ddabe47b3a3\"}")
ROLE_BODIES = {role: blob for blob, row in EXPECTED.items() for role in row["original_roles"]}
EXCLUSIVE_SCHEMAS = {row["schema"] for row in EXPECTED.values()
                     if row["schema"] is not None and row["kind"] not in
                     ("clock2-original-publication", "ffba-control")}
_BINDINGS = None
exact_pin = G.exact_pin
scalar_fields = G.scalar_fields


def typed_census(value, binding):
    if binding["identity"]["git_blob"] == CLOCK_BLOB:
        complete, incomplete = I.nested_identities(value)
        B.need(type(complete) is int and complete == 355 and type(incomplete) is list
               and len(incomplete) == 1
               and incomplete[0]["pointer"] == "/original_links/object_sha256_authority/known_anchor"
               and F.equal(incomplete[0]["identity"], binding["constraints"]["original_partial_anchor"]),
               "Only the unchanged Clock2 partial anchor remains incomplete")
        return {**G.encoding_census(value), "complete_identities": complete}
    return F.scan(value)


def compare_record(value, binding):
    B.need(type(value) is dict and sorted(value) == binding["top_level_fields"]
           and value.get("schema") == binding["schema"]
           and F.equal(value.get("status"), binding["recorded_status"]),
           "Exact original schema, status and complete top-level domain")
    B.need(F.equal(scalar_fields(value), binding["scalars"]),
           "Every original typed scalar qualification is literal")
    B.need(set(binding["field_identities"]) == set(value),
           "Complete canonical field identity domain")
    for key in value:
        expected = exact_pin(binding["field_identities"][key])
        B.need(F.equal(B.identity(F.canonical(value[key])), expected),
               "Complete original nested field changed: " + key)
    B.need(F.equal(G.encoding_census(value), binding["encoding_census"])
           and F.equal(typed_census(value, binding), binding["metadata_census"]),
           "Complete finite JSON and identity census")
    return value


def load_object(root, path, expected):
    pin = exact_pin(expected)
    B.need(B.safe_path(path) and 0 < pin["bytes"] <= MAX_BODY,
           "Exact finite original payload path and size")
    raw = B.read_regular(root, path, MAX_BODY)
    B.need(F.equal(B.identity(raw), pin), "Whole exact original payload identity")
    value = F.strict(raw)
    B.need(type(value) is dict, "Original control is a complete JSON object")
    return value, raw


def validate_table(document):
    B.need(type(document) is dict and set(document) ==
           {"schema", "selection", "manifests", "dependencies", "nonautomatic", "qualification"}
           and document["schema"] == "p196.fixed127.historical-manifest-bindings.v1"
           and F.equal(document["selection"], SELECTION),
           "Exact fixed127 selected table domain")
    B.need(type(document["manifests"]) is list and len(document["manifests"]) == 16
           and type(document["dependencies"]) is list and len(document["dependencies"]) == 2
           and F.equal(document["nonautomatic"], NONAUTOMATIC),
           "Sixteen automatic bodies, two local dependencies and four nonautomatic selections")
    table, roles, paths = {}, [], []
    for rows, expected in ((document["manifests"], EXPECTED), (document["dependencies"], LOCAL)):
        selected = set()
        for row in rows:
            B.need(type(row) is dict, "Complete table record")
            pin = exact_pin(row["identity"])
            blob = pin["git_blob"]
            B.need(blob in expected and blob not in table and 0 < pin["bytes"] <= MAX_BODY,
                   "One finite selected body per table row")
            selected.add(blob)
            for key, value in expected[blob].items():
                B.need(F.equal(row.get(key), value), "Exact selected field: " + key)
            B.need(F.equal(B.identity(F.canonical(row)), ROW_PINS[blob]),
                   "Complete table row identity, including constraints and links")
            B.need(B.safe_path(row["canonical_path"])
                   and type(row["original_roles"]) is list and row["original_roles"]
                   and len(set(row["original_roles"])) == len(row["original_roles"])
                   and all(B.safe_path(p) for p in row["original_roles"]),
                   "Exact current destination and original-role domain")
            B.need(type(row["top_level_fields"]) is list
                   and row["top_level_fields"] == sorted(set(row["top_level_fields"]))
                   and set(row["field_identities"]) == set(row["top_level_fields"]),
                   "Every original field has one canonical identity")
            for field_pin in row["field_identities"].values():
                exact_pin(field_pin)
            table[blob] = row
            if blob in EXPECTED:
                roles.extend(row["original_roles"])
                paths.append(row["canonical_path"])
        B.need(selected == set(expected), "No omitted or extra selected table body")
    B.need(len(roles) == len(set(roles)) == 20 and len(paths) == len(set(paths)) == 16
           and set(ROLE_BODIES) == set(roles), "Exact automatic body and role cardinalities")
    for row in document["manifests"]:
        labels = set()
        for link in row["links"]:
            B.need(type(link) is dict and set(link) ==
                   {"label", "identity", "canonical_path", "original_paths", "json_path"}
                   and link["label"] not in labels, "Complete distinct local-link contract")
            labels.add(link["label"])
            target = table[exact_pin(link["identity"])["git_blob"]]
            B.need(F.equal(link["identity"], target["identity"])
                   and link["canonical_path"] == target["canonical_path"]
                   and set(link["original_paths"]) == set(row["original_roles"])
                   and set(link["original_paths"].values()) <= set(target["original_roles"])
                   and B.strings(link["json_path"]), "Exact selected dependency identity and role joins")
    B.need(document["selection"]["aggregate_origin_profile_selected"] is False,
           "This adapter cannot select an aggregate origin profile")
    return table


def bindings():
    global _BINDINGS
    if _BINDINGS is None:
        here = Path(__file__).resolve().parent
        for path, pin in DEPENDENCIES.items():
            B.need(F.equal(B.identity(B.read_regular(here, path, MAX_TABLE)), pin),
                   "Literal selected validator dependency: " + path)
        raw = B.read_regular(here, DATA_FILE, MAX_TABLE)
        B.need(F.equal(B.identity(raw), DATA_PIN), "Whole fixed127 table identity")
        _BINDINGS = validate_table(F.strict(raw))
    return _BINDINGS


def local_dependencies(root, name, role, binding, table, value):
    current = name == binding["canonical_path"]
    B.need(current or name == role, "Exact current or original source-view path")
    values, receipts = {}, []
    for link in binding["links"]:
        path = link["canonical_path"] if current else link["original_paths"][role]
        parsed, raw = load_object(root, path, link["identity"])
        compare_record(parsed, table[link["identity"]["git_blob"]])
        linked = value
        for key in link["json_path"]:
            B.need(type(linked) is dict and key in linked, "Complete local-link field route")
            linked = linked[key]
        B.need(F.equal(B.content_pin(linked), link["identity"]), "Exact linked local payload identity")
        values[link["label"]] = parsed
        receipts.append({"path": path, "identity": B.identity(raw),
                         "local_historical_dependency_only": True,
                         "automatic_admission_granted": False})
    return values, receipts


def verify_literal_parts(value, binding):
    constraint = binding["constraints"]
    B.need(value["schema"] == "p196.exact-large-json-literal-parts.v1"
           and value["status"] == "ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED"
           and value["full_blob_create_sha_confirmed"] is True
           and value["full_blob_http_readback"] is False
           and ("readback_error" in value) is constraint["readback_error_present"]
           and F.equal(value["whole"], constraint["whole"]), "Exact original multipart status")
    whole = B.content_pin(value["whole"])
    parts = value["parts"]
    B.need(type(parts) is list and len(parts) == constraint["part_count"] == 12,
           "Every original literal part remains present")
    end_bytes, end_utf16 = 0, 0
    for index, part in enumerate(parts):
        B.need(type(part) is dict and set(part) ==
               {"index", "start_utf16", "end_utf16", "start_bytes", "end_bytes", "pin"}
               and all(type(part[k]) is int for k in
                       ("index", "start_utf16", "end_utf16", "start_bytes", "end_bytes"))
               and part["index"] == index
               and part["start_bytes"] == end_bytes and part["start_utf16"] == end_utf16
               and part["end_bytes"] > end_bytes and part["end_utf16"] > end_utf16,
               "Strict contiguous ordered byte and UTF16 metadata")
        pin = B.content_pin(part["pin"])
        B.need(pin["bytes"] == part["end_bytes"] - part["start_bytes"],
               "Part byte length agrees with its original interval")
        end_bytes, end_utf16 = part["end_bytes"], part["end_utf16"]
    B.need(end_bytes == whole["bytes"] and end_utf16 == constraint["last_utf16"],
           "Complete original multipart coverage")
    return {"historical_literal_parts": len(parts), "historical_whole_identity": whole,
            "whole_create_acknowledged_in_original": True,
            "whole_direct_http_readback_claimed": False,
            "part_payloads_read_or_reassembled_here": False}


def verify_finite196(value, binding):
    constraint, counts, rows = binding["constraints"], value["counts"], value["build_order"]
    B.need(F.equal(counts, constraint["counts"])
           and all(type(x) is int and x >= 0 for x in counts.values())
           and type(rows) is list and len(rows) == counts["new_sources"]
           and counts["drivers"] == len(rows), "Exact finite196 source, driver and count domain")
    B.need(value["runtime"]["version"] == constraint["runtime_version"]
           and value["runtime"]["official_asset_id"] == 250981932
           and F.equal(value["limits"], {"timeout_seconds": 1200, "address_space_bytes": 6442450944, "jobs": 1}),
           "Unchanged original official runtime and per-process limits")
    policy = value["preservation"]
    B.need(policy["fresh_evidence_only"] is True
           and policy["prior_sources_and_objects_copied_not_reexecuted"] is True
           and policy["automatic_native_reexecution"] is False
           and all(type(policy[k]) is int and policy[k] == 0 for k in
                   ("git_ref_mutations_by_runner", "old_endpoint_requests", "archive_downloads_except_official_runtime")),
           "Original copied providers and future source plans confer no reexecution")
    names, source_bytes, driver_bytes, public_types, ordered_audits = set(), 0, 0, 0, 0
    for index, row in enumerate(rows):
        B.need(type(row) is dict and type(row["index"]) is int and row["index"] == index
               and B.module(row["module"]) and row["module"] not in names
               and row["relative_source"] == row["module"].replace(".", "/") + ".lean"
               and B.strings(row["imports"]) and B.strings(row["audits"])
               and len(set(row["audits"])) == len(row["audits"])
               and row["evidence_kind"] == constraint["evidence_kind"],
               "Every exact original source and ordered audit")
        names.add(row["module"])
        source_bytes += B.content_pin(row["source"])["bytes"]
        for key in ("api", "peer"):
            B.content_pin(row[key])
        driver = row["public_type_audit"]
        B.need(type(driver) is dict and B.module(driver["module"])
               and driver["relative_source"] == driver["module"].replace(".", "/") + ".lean"
               and type(driver["public_type_count"]) is int and driver["public_type_count"] >= 0
               and F.equal(driver["audits"], row["audits"])
               and F.equal(value["public_type_audits_by_module"][row["module"]], driver)
               and ("structure_field_count" in driver) is constraint["public_driver_has_structure_field_count"],
               "Complete original imported type-driver correspondence")
        if constraint["public_driver_has_structure_field_count"]:
            B.need(type(driver["structure_field_count"]) is int and driver["structure_field_count"] == 0,
                   "Literal zero structure-field count")
        driver_bytes += B.content_pin(driver["source"])["bytes"]
        public_types += driver["public_type_count"]
        ordered_audits += len(driver["audits"])
    B.need(set(value["public_type_audits_by_module"]) == names
           and source_bytes == counts["source_bytes"] and driver_bytes == counts["driver_bytes"]
           and public_types == counts["public_types"] and ordered_audits == counts["ordered_audits"],
           "Every original source/type/audit total closes independently")
    return {"historical_planned_sources": len(rows), "historical_planned_public_types": public_types,
            "historical_planned_ordered_axioms": ordered_audits,
            "historical_copied_providers": counts["copied_providers"],
            "planned_sources_entered_here": 0, "copied_provider_execution_credit": 0}


def verify_finite_peer(value, binding, dependencies):
    B.need(F.equal(B.content_pin(value["manifest"]), EARLIER_FINITE196)
           and F.equal(binding["constraints"]["earlier_manifest"], EARLIER_FINITE196)
           and EARLIER_FINITE196["git_blob"] != binding["constraints"]["selected_later_manifest"]["git_blob"],
           "The earlier 73122-byte peer target is not the later 73824-byte manifest")
    if binding["kind"] == "finite196-peer-checks":
        linked = dependencies["peer-inputs"]
        B.need(F.equal(B.content_pin(value["inputs"]), B.content_pin(binding["links"][0]["identity"]))
               and F.equal(B.content_pin(linked["manifest"]), EARLIER_FINITE196)
               and type(value["comparisons"]) is int and value["comparisons"] == 2701
               and value["findings"] == [] and type(value["proof_gate_execution"]) is int
               and value["proof_gate_execution"] == 0
               and value["status"] == "MANIFEST_COMPATIBLE_WHOLE_EXECUTABLE_PEER_PENDING",
               "Exact peer inputs and source-only pending checks")
    else:
        B.need(binding["kind"] == "finite196-peer-inputs"
               and all(type(value[k]) is list and len(value[k]) == 6 for k in ("apis", "peers", "closures"))
               and B.digest(value["hash_helper"], 40)
               and value["execution"] ==
               "Pure JavaScript text/data comparisons only. No controller, provider, Lean, imported-type process, activation, ref mutation, or original endpoint request.",
               "Finite peer input lists grant no runtime activity")
    return {"historical_peer_target": EARLIER_FINITE196,
            "later_installed_manifest_substituted": False,
            "earlier_manifest_payload_rehashed_here": False,
            "whole_executable_peer_or_native_success_inferred": False}


def verify_archive_recovery(value, binding):
    rows = value["items"]
    B.need(type(rows) is list and len(rows) == 3
           and [r["name"] for r in rows] == binding["constraints"]["item_names"]
           and value["prior_gate_reexecution_authorized"] is False
           and type(value["lean_invocations_authorized"]) is int and value["lean_invocations_authorized"] == 0
           and type(value["ref_updates_from_runner_authorized"]) is int and value["ref_updates_from_runner_authorized"] == 0,
           "Only the exact three original byte-recovery metadata rows")
    for index, row in enumerate(rows):
        partial = row["compressed"]
        B.need(type(partial) is dict and set(partial) == {"git_blob", "bytes"}
               and B.digest(partial["git_blob"], 40) and type(partial["bytes"]) is int and partial["bytes"] > 0
               and F.equal(partial, binding["constraints"]["compressed"][index])
               and B.module(row["module"]) and B.digest(row["expected_raw_sha256"], 64),
               "Original compressed Git-only identities remain explicitly partial")
        B.content_pin(row["source"])
        receipts = row["archived_receipts"]
        B.need(type(receipts) is dict and set(receipts) ==
               {"hashes_json", "compile_json", "replay_json", "audit_json", "audit_log", "audit_lean_txt"},
               "All six original receipt identities")
        for pin in receipts.values():
            B.content_pin(pin)
    B.content_pin(value["foundation"]["object"])
    B.content_pin(value["current98"])
    return {"historical_recovery_objects": 3, "compressed_identities_lack_sha256": True,
            "external_archive_decode_performed": False, "prior_gate_reexecuted": False}


def selected_projection(row):
    B.need(type(row) is dict and type(row["index"]) is int and row["index"] > 0
           and B.module(row["module"]) and B.strings(row["imports"])
           and B.strings(row["audits"]) and row["audits"]
           and len(row["audits"]) == len(set(row["audits"])),
           "Exact selected-source index/module/import/axiom metadata")
    return {"target_index": row["index"], "module": row["module"],
            "source": B.content_pin(row["source"]), "imports": row["imports"],
            "ordered_audits": row["audits"], "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION"}


def verify_ffba(value, binding, dependencies):
    c, selection, provider = binding["constraints"], value["source_selection"], value["provider_policy"]
    count = selection["source_count"]
    B.need(type(count) is int and count == c["source_count"] and count in (4, 5)
           and type(selection["native_entries_at_preparation"]) is int
           and selection["native_entries_at_preparation"] == 0,
           "Only the exact four or five fresh original source proposals")
    source_only = dependencies["source-selection"]
    B.need(type(source_only["selection"]) is list and len(source_only["selection"]) == count
           and type(source_only["native_entries"]) is int and source_only["native_entries"] == 0
           and F.equal(source_only["context"], c["selection_context"])
           and F.equal(B.content_pin(selection["authoritative_source_only_selection"]),
                       LOCAL[c["selection_blob"]]["identity"])
           and F.equal(B.content_pin(value["review_evidence"]["source_selection"]),
                       LOCAL[c["selection_blob"]]["identity"]),
           "Whole local original source-selection and exact four/five context")
    selected = source_only["selection"]
    B.need([r["index"] for r in selected] == list(range(1, count + 1))
           and len({r["module"] for r in selected}) == count
           and F.equal([selected_projection(r) for r in selected], selection["source_order"]),
           "Every original selected source is joined to the planned source order")
    vector = [len(r["audits"]) for r in selected]
    B.need(F.equal(vector, c["audit_vector"])
           and F.equal(selection["inline_audit_vector"], vector)
           and F.equal(selection["imported_audit_vector"], vector)
           and F.equal(source_only["ordered_audit_counts"], vector)
           and F.equal(source_only["ordered_audits"], [a for r in selected for a in r["audits"]]),
           "Complete inline, imported and flattened original audit order")
    edges = selection["selected_target_dependencies"]
    B.need(type(edges) is list and len(edges) == 1
           and F.equal(edges, source_only["selected_target_dependencies"]), "One exact selected-parent edge")
    edge = edges[0]
    B.need(type(edge) is dict and set(edge) ==
           {"target_index", "module", "dependency_index", "required_status", "source"}
           and type(edge["target_index"]) is int and type(edge["dependency_index"]) is int
           and edge["target_index"] == 2 and edge["dependency_index"] == 1
           and edge["module"] == selected[0]["module"]
           and edge["module"] in selected[1]["imports"]
           and F.equal(B.content_pin(edge["source"]), B.content_pin(selected[0]["source"]))
           and edge["required_status"] == "REQUIRE_FULL_PASS",
           "A planned parent PASS is not an observed PASS")
    B.need(F.equal(scalar_fields(provider), c["provider_scalar_scope"])
           and provider["accepted_pairs"] == 334 and provider["total_initial_providers"] == 350
           and type(provider["full_union_after_all_selected_PASS"]) is int
           and provider["full_union_after_all_selected_PASS"] == 350 + count
           and provider["source_object_bytes_unchanged"] is True
           and type(provider["accepted_source_compiles"]) is int and provider["accepted_source_compiles"] == 0
           and type(provider["accepted_source_replays"]) is int and provider["accepted_source_replays"] == 0,
           "Copied original provider metadata and conditional future union remain distinct")
    B.need(type(provider["compiled_provider_order"]) is list and len(provider["compiled_provider_order"]) == 16
           and type(provider["exact_additions"]) is list and len(provider["exact_additions"]) == 4
           and B.strings(provider["retained_context_only_providers"])
           and len(provider["retained_context_only_providers"]) == 12,
           "Literal historical provider lists, without replacing their distinct count fields")
    review = value["review_evidence"]
    B.need(type(review["source_reviews"]) is list and len(review["source_reviews"]) == count
           and [r["status"] for r in review["source_reviews"]] == c["source_peer_statuses"],
           "Complete source-only peer qualifications")
    for row, source_review in zip(selected, review["source_reviews"]):
        B.content_pin(row["source_peer_INDEX"])
        B.need(F.equal(B.content_pin(row["source_peer_INDEX"]),
                       B.content_pin(row["source_authority"]["peer_INDEX"]))
               and row["source_peer_status"] == source_review["status"],
               "Each selected source retains its exact distinct peer")
        expected_review = row["source_authority"] if count == 4 else {
            **row["source_authority"], "status": row["source_peer_status"]}
        B.need(F.equal(source_review, expected_review), "Exact four/five source authority field correspondence")
    prepared = c["prepared"]
    B.need(type(prepared) is bool and (value["status"] ==
           "PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE") is prepared,
           "Prepared original versions remain distinct from frozen versions")
    if prepared:
        B.need(F.equal(review["Root_freeze_review"], {"status": "PENDING_ROOT_FINAL_BINDING_FREEZE"})
               and F.equal(review["current_distinct_control_review"],
                           {"status": "PENDING_ROOT_DISTINCT_EXACT_PACKET_REVIEW"}),
               "Pending original authority fields stay pending")
    else:
        B.need(value["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
               and review["current_distinct_control_review"]["status"] == "CLOSED_DISTINCT_CONTROL",
               "Frozen historical control status")
        B.content_pin(review["Root_freeze_review"])
        for field in ("CONTROL", "complete_API", "INDEX"):
            B.content_pin(review["current_distinct_control_review"][field])
    prep, root_policy, budget, route = (value["preparation"], value["root_binding_details"],
                                       value["execution_budget"], value["read_only_route"])
    B.need(all(type(prep[k]) is int and prep[k] == 0 for k in
               ("artifact_payload_acquisitions", "controller_native_executions",
                "original_job_log_endpoint_calls", "repository_ref_mutations", "source_entries"))
           and prep["all_source_peers_closed"] is True
           and prep["selected_source_bytes_unchanged_from_closed_distinct_reviews"] is True
           and type(prep["source_peer_count"]) is int and prep["source_peer_count"] == count,
           "The original preparation itself entered no source or archive")
    B.need(type(root_policy["source_binding_count"]) is int and root_policy["source_binding_count"] == count
           and type(root_policy["source_binding_exact_field_count"]) is int
           and root_policy["source_binding_exact_field_count"] == 31
           and type(root_policy["maximum_original_compiler_entries_per_source"]) is int
           and root_policy["maximum_original_compiler_entries_per_source"] == 1,
           "Exact historical source-binding domain, not a current grant")
    B.need(type(budget["target_native_process_maximum"]) is int
           and budget["target_native_process_maximum"] == 3 * count
           and type(budget["verification_stages_per_entered_target"]) is int
           and budget["verification_stages_per_entered_target"] == 3
           and budget["job_and_wall_deadlines_unchanged"] is True
           and budget["per_process_limits_unchanged"] is True,
           "Every original per-source three-stage and wall limit")
    B.need(F.equal(value["limits"], {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
           and value["runtime"]["version"] == "4.19.0"
           and F.equal(value["checker"], {"commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
                    "repository": "https://github.com/leanprover/lean4checker", "tag": "v4.19.0"})
           and B.strings(value["allowed_axioms"]) and len(value["allowed_axioms"]) == 3
           and set(value["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
           "Original compiler, official checker, axiom and process constraints")
    B.need(route["API_methods"] == "GET_ONLY" and type(route["request_hard_cap"]) is int
           and route["request_hard_cap"] == 750 and type(route["entry_request_reserve"]) is int
           and route["entry_request_reserve"] == 150
           and type(route["runner_repository_mutations"]) is int and route["runner_repository_mutations"] == 0
           and route["standard_token_only"] is True,
           "Historical GET-only budget and mutation refusals remain metadata")
    return {"historical_planned_sources": count, "historical_planned_ordered_axioms": sum(vector),
            "historical_prepared_version": prepared, "historical_manifest_status": value["status"],
            "historical_source_identities": [B.content_pin(r["source"]) for r in selected],
            "required_parent_pass_observed_here": False,
            "current_source_binding_authority": False, "copied_provider_execution_credit": 0}


def verify_partial_metadata(value, binding):
    c = binding["constraints"]["unresolved_external_dependency"]
    B.need(F.equal(c, {"original_path": "research/checkpoints/multiwall-variable-recharge/manifest.json",
               "reported_git_blob": "4e2b105e811e57c33045aab134438c7e4e7bd1d0",
               "identity_status": "ORIGINAL_GIT_ID_ONLY_NO_SELECTED_COMPLETE_PIN_OR_ROUTE",
               "canonical_path": None, "complete_identity": None, "rehash_performed": False,
               "required_current_presence_not_inferred": True}), "Partial original dependency cannot become an invented complete route")
    if binding["kind"] == "scalar-alias-metadata":
        B.need(value["lean"] == "4.19.0" and type(value["providers"]) is list and len(value["providers"]) == 2
               and value["providers"][1] == {"path": c["original_path"], "sha": c["reported_git_blob"]}
               and type(value["modules"]) is list and len(value["modules"]) == 2,
               "Exact partial scalar source/provider metadata")
        for row in value["providers"]:
            B.need(set(row) == {"path", "sha"} and B.safe_path(row["path"]) and B.digest(row["sha"], 40),
                   "Original Git-only provider identity")
        for row, endpoints in zip(value["modules"], (3, 6)):
            B.need(B.safe_path(row["file"]) and B.digest(row["sha"], 40)
                   and type(row["strictEndpoints"]) is int and row["strictEndpoints"] == endpoints
                   and row["independentRootStrict"] == "PASS"
                   and type(row["officialKernelExit"]) is int and row["officialKernelExit"] == 0
                   and B.strings(row["axioms"]) and set(row["axioms"]) <= {"propext", "Quot.sound"},
                   "Exact original source-version result, without current replay credit")
    else:
        B.need(binding["kind"] == "neutral-relay-metadata"
               and value["lean"] == "4.19.0" and value["officialLean4checker"] == "v4.19.0"
               and value["dependencyManifest"] == c["original_path"]
               and B.strings(value["compileAfter"]) and len(value["compileAfter"]) == 3
               and type(value["exactDependencies"]) is list and len(value["exactDependencies"]) == 4,
               "Exact neutral-relay original dependency context")
        for row, module_name in zip(value["exactDependencies"],
                                    ("MultiwallRecharge", "MultiwallCutMacro", "SingletonRelay", "NeutralSingletonRelay")):
            B.need(type(row) is dict and row["module"] == module_name and B.digest(row["gitBlob"], 40)
                   and ("path" not in row or B.safe_path(row["path"])), "Exact original unqualified Git-only import identity")
        for key in ("source", "generator"):
            B.need(set(value[key]) == {"path", "gitBlob"} and B.safe_path(value[key]["path"])
                   and B.digest(value[key]["gitBlob"], 40), "Original source/generator metadata")
        v = value["verification"]
        B.need(v["strictLean"] == "PASS" and v["officialKernelReplay"] == "PASS"
               and type(v["endpoints"]) is int and v["endpoints"] == 14
               and F.equal(v["axioms"], ["propext", "Quot.sound"]),
               "Exact historical result has no current source or replay authority")
    return {"unresolved_external_dependency": dict(c), "original_partial_identity_scope": True,
            "external_dependency_payload_validated": False, "current_dependency_route_inferred": False}


def verify_metadata(value, binding, dependencies):
    compare_record(value, binding)
    kind = binding["kind"]
    if kind == "clock2-original-publication":
        metadata = I.verify_metadata(value, I.bindings()[CLOCK_BLOB])
        metadata["legacy_original_role_preserved"] = LEGACY_CLOCK_ROLE
        metadata["new_copied_role_only"] = True
    elif kind == "native-provider-metadata":
        metadata = G.verify_native_provider(value, binding)
    elif kind == "literal-parts-metadata":
        metadata = verify_literal_parts(value, binding)
    elif kind == "finite196-control":
        metadata = verify_finite196(value, binding)
    elif kind in ("finite196-peer-checks", "finite196-peer-inputs"):
        metadata = verify_finite_peer(value, binding, dependencies)
    elif kind == "archive-recovery-metadata":
        metadata = verify_archive_recovery(value, binding)
    elif kind == "ffba-control":
        metadata = verify_ffba(value, binding, dependencies)
    else:
        B.need(kind in ("scalar-alias-metadata", "neutral-relay-metadata"), "No unknown fixed127 record kind")
        metadata = verify_partial_metadata(value, binding)
    return {**metadata, "complete_nested_identity_fields": binding["metadata_census"]["complete_identities"],
            "historical_status_fields": B.status_fields(value), "historical_fields_only": True,
            "current_compilation_claimed": False, "current_official_replay_credit": 0,
            "native_invocations": 0, "native_acceptance": False, "proof_promotion": False,
            "runtime_authority_granted": False, "source_or_object_execution": False,
            "external_payloads_rehashed": False, "current_origin_profile_admitted": False}


def inspect(name, value, rows, *, root, validator_role=None):
    role = name if validator_role is None else validator_role
    # The earlier interval inspector retains its exact original Clock2 role.
    if role == LEGACY_CLOCK_ROLE:
        return None
    selected_role = type(role) is str and role in ROLE_BODIES
    selected_path = type(name) is str and name in {r["canonical_path"] for r in EXPECTED.values()}
    exclusive = (type(value) is dict and type(value.get("schema")) is str
                 and value["schema"] in EXCLUSIVE_SCHEMAS)
    if not selected_role and not selected_path and not exclusive:
        return None
    scope = "exact fixed127 original bytes, roles, local links and source-only historical constraints; no current authority"
    try:
        B.need(B.safe_path(role) and role in ROLE_BODIES, "An exact selected original manifest role is mandatory")
        table = bindings()
        binding = table[ROLE_BODIES[role]]
        B.need(name in (role, binding["canonical_path"]), "Exact original or selected current path")
        parsed, raw = load_object(root, name, binding["identity"])
        B.need(F.equal(parsed, value), "Typed parsed value differs from whole original bytes")
        dependencies, receipts = local_dependencies(root, name, role, binding, table, parsed)
        metadata = verify_metadata(parsed, binding, dependencies)
        current, observed = name == binding["canonical_path"], B.identity(raw)
        rows.append({"manifest": name, "declared_path": role, "resolved_path": name,
                     "role": "fixed127-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_payload_authenticated": current, "historical_source_view": not current,
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": role, "schema": scope, "status": "inspected",
                "original_schema": binding["schema"], "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"],
                "current_payload_authenticated": current, "historical_source_view": not current,
                "local_dependency_receipts": receipts, **metadata,
                "note": "Only exact historical metadata and selected local links are authenticated. "
                        "Copied original success, partial transport identities and planned source gates are not "
                        "current compilation, official replay, origin admission or external-payload custody."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False, "native_acceptance": False,
                "current_official_replay_credit": 0, "runtime_authority_granted": False,
                "current_origin_profile_admitted": False}
