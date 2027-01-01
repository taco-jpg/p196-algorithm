"""Exact fixed210 original manifest roles and complete local data inverses.

No source or object is executed. Historical source, copied-object and planned
scopes remain original claims; this inspector grants no current replay or origin.
"""
import copy
import json
from pathlib import Path
import audit_fixed_original_manifests as B
import audit_fixed99_ffba_manifests as F
import audit_fixed177_manifests as P
import audit_fixed176_manifests as A

DATA_FILE = "fixed210_manifest_bindings.json"
DATA_PIN = json.loads("{\"bytes\":400900,\"sha256\":\"e581346abf8848136abc37299a2e12afebc1da69a6d461817f23b78b8afb97aa\",\"git_blob\":\"eb504d07df01eeb83da90cc7ae3feddcc9f3b8dc\"}")
DEPENDENCIES = json.loads("{\"audit_fixed_original_manifests.py\":{\"bytes\":31784,\"sha256\":\"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1\",\"git_blob\":\"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7\"},\"audit_fixed99_ffba_manifests.py\":{\"bytes\":42137,\"sha256\":\"121f42d66f284091c404b30982cfcf1a1733fa4bcb683a21069d0513675134bd\",\"git_blob\":\"00d6420b6fc98e18432d55119f73ce764c6273c9\"},\"audit_fixed177_manifests.py\":{\"bytes\":41697,\"sha256\":\"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20\",\"git_blob\":\"61a1ffbab46a347ff6e045416a5759c15de1e17e\"},\"audit_fixed176_manifests.py\":{\"bytes\":72129,\"sha256\":\"b86bbb2b44740e4e1ca0f06a6f420997ff6f528bd97ea5d03358c377ea3aa24a\",\"git_blob\":\"9fb2b80c39ca015240b746fb02e3ce70eade1b7e\"}}")
EXPECTED = json.loads("{\"04de498fcb5ff6206d72ab2f1b2b53d3955892a1\":{\"identity\":{\"bytes\":174114,\"sha256\":\"bda05c881b8b3e9f4e479868dc1a4d146f62396021418abb2cb1feea0552b38f\",\"git_blob\":\"04de498fcb5ff6206d72ab2f1b2b53d3955892a1\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/prepared-manifest--04de498fcb5f.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-preimage-right-joint-mixed-first-entry-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"06a830ee596ef0a25ab610d914a5e0ce230eef3c\":{\"identity\":{\"bytes\":110144,\"sha256\":\"b99a0b5c484988f34cbfe3d58d88174e9d5be17579044e3bd3e987cac98da77a\",\"git_blob\":\"06a830ee596ef0a25ab610d914a5e0ce230eef3c\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/prepared-manifest--06a830ee596e.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-x588-c14-five-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_SOURCE_PEERS_CLOSED_PENDING_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"09910da66938002c6d5b352e2cf503198bd71434\":{\"identity\":{\"bytes\":1311216,\"sha256\":\"1f04fe0093078cd16f9d45207dfca84bdd2ae4fb3f1c105b5e3ad8582159a88d\",\"git_blob\":\"09910da66938002c6d5b352e2cf503198bd71434\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--09910da66938.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp284/following-orbit-double15/manifest.json\"],\"schema\":\"p196.orbit.qone-double-fifteen.accepted147-provider-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"0cb97ffba9c1753972dd79bda525f87e9c103ee2\":{\"identity\":{\"bytes\":1162533,\"sha256\":\"337d524f14d367002379465645ca26e626104a62959f6b34bb84e5577be603bf\",\"git_blob\":\"0cb97ffba9c1753972dd79bda525f87e9c103ee2\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--0cb97ffba9c1.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp288/future150/orbit/manifest.json\"],\"schema\":\"p196-orbit-mixed-sixth-provider-manifest-v1\",\"recorded_status\":\"AUTHOR_STATIC_BINDING_COMPLETE_NATIVE0\",\"kind\":\"native-provider-metadata\"},\"127e669d4ee6a280294e040f8435fa9eef2aee73\":{\"identity\":{\"bytes\":163086,\"sha256\":\"5b2de7006c92f6b55c4629db16a51afdb2cd910ac6591c209118a917c426b4fd\",\"git_blob\":\"127e669d4ee6a280294e040f8435fa9eef2aee73\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/manifest--127e669d4ee6.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-preimage-right-joint-raw-six-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"1c588a1b0daafd043e37d1a91aab4e86419c6234\":{\"identity\":{\"bytes\":819434,\"sha256\":\"3c71196ef81eb7f49a85b19faaf08bdb576d13ffa17f29c2f333546e97af3e91\",\"git_blob\":\"1c588a1b0daafd043e37d1a91aab4e86419c6234\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/construction-manifest--1c588a1b0daa.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp280/future148/construction-manifest.json\"],\"schema\":\"p196.construction-one-eight-nine-twelve.accepted-provider-manifest.v1\",\"recorded_status\":\"EXACT_ACCEPTED146_CLOSURE_NO_PENDING_PROVIDERS\",\"kind\":\"native-provider-metadata\"},\"1ccc60fc136c38ff22c92b9270e04570040e1bd5\":{\"identity\":{\"bytes\":109328,\"sha256\":\"2426c857223522c4fc8bc035d58978096f5b8f5a1bfa38086713bfdd533ba568\",\"git_blob\":\"1ccc60fc136c38ff22c92b9270e04570040e1bd5\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--1ccc60fc136c.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard34/inverses/data/MANIFEST.json\"],\"schema\":\"P196_GUARD34_COMPLETE_STRUCTURED_DATA_INVERSE_V1\",\"recorded_status\":\"COMPLETE_FORWARD_REVERSE_BYTE_IDENTITY\",\"kind\":\"guard-inverse\"},\"215376b876756c1cf71f40dff6601c1e6ddd7d1f\":{\"identity\":{\"bytes\":1301933,\"sha256\":\"f315562a8867fc2892c23574fa578110200e4f6df74fbaf7e4df601ac51fdc5e\",\"git_blob\":\"215376b876756c1cf71f40dff6601c1e6ddd7d1f\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-construction-high-fourth-current-manifest--215376b87675.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp278/Native147ConstructionHighFourthCurrentManifest.json\"],\"schema\":\"p196.root.high-fourth.current146-manifest.v1\",\"recorded_status\":\"EXACT_ACCEPTED146_AND_FROZEN_PENDING_BINDINGS\",\"kind\":\"native-provider-metadata\"},\"2d40919d295f762ffa3dda4f5d0b37cfad4a93cf\":{\"identity\":{\"bytes\":262045,\"sha256\":\"f53e70964ead00ce33e6377cce9acf98d97c6089024c5ddb509131ca10288e37\",\"git_blob\":\"2d40919d295f762ffa3dda4f5d0b37cfad4a93cf\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--2d40919d295f.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard36/completed/raw/control_evidence/MANIFEST.json\",\"research/checkpoints/494839-original-guard36/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD36_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"30f128cc949fb3f99520166b46b65e125ba1327f\":{\"identity\":{\"bytes\":1425446,\"sha256\":\"84ffff317adc3b41704ef2fcbd50a05a5c30df7289954666571f36aae15e05c9\",\"git_blob\":\"30f128cc949fb3f99520166b46b65e125ba1327f\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--30f128cc949f.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp282/future148/orbit-fourth15/manifest.json\"],\"schema\":\"p196.orbit.qone-fourth-fifteen.current-provider-manifest.v2\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"3a89c5abd01a83ce2ef7197e35f982b5560899b1\":{\"identity\":{\"bytes\":174423,\"sha256\":\"1faa731fa467db28e77905b7b87592778077db084c1fa01f3250c5215ee6d3d8\",\"git_blob\":\"3a89c5abd01a83ce2ef7197e35f982b5560899b1\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/manifest--3a89c5abd01a.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-preimage-right-joint-mixed-first-entry-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"40b8b9f473faccfdf3b092611f6b18f91ce52ea2\":{\"identity\":{\"bytes\":510711,\"sha256\":\"78e9f5dfd79657d688fed64c6985f1fa155587b48433b127b619585e3e59f14f\",\"git_blob\":\"40b8b9f473faccfdf3b092611f6b18f91ce52ea2\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/fresh-cache-manifest--40b8b9f473fa.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard34/original/control_evidence/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD34_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-cache\"},\"42be25ac1eb9a03fcb83e6f4cc200e7106b9bd11\":{\"identity\":{\"bytes\":978200,\"sha256\":\"f481ac10788576a83de5410fb8b79deabcbd533e9936f07a8cd50a447ff7f2e0\",\"git_blob\":\"42be25ac1eb9a03fcb83e6f4cc200e7106b9bd11\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--42be25ac1eb9.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp287/cap-measured-repair/manifest.json\"],\"schema\":\"p196.cap-upper-source-measured148-repair.accepted147b-manifest.v1\",\"recorded_status\":\"CURRENT_SOURCE_NATIVE0_PENDING_INDEPENDENT_PEER\",\"kind\":\"native-provider-metadata\"},\"45a7d3986621255d1475004ec9353ee40bbda07c\":{\"identity\":{\"bytes\":968008,\"sha256\":\"8ecba849724e899454a6675882f2c7b95f89800f493c79403085af2afbd18318\",\"git_blob\":\"45a7d3986621255d1475004ec9353ee40bbda07c\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--45a7d3986621.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp282/future148/cap-t/manifest.json\"],\"schema\":\"p196.cap-t-upper-source.accepted-provider-manifest.v1\",\"recorded_status\":\"EXACT_ACCEPTED146_CLOSURE_NO_PENDING_PROVIDERS\",\"kind\":\"native-provider-metadata\"},\"491c48690d9302d036c866acbaf273b5a3546ed4\":{\"identity\":{\"bytes\":219518,\"sha256\":\"6f8b2fc85b30582b0b1e56e683e8e2678d9ca20bd9ed5fce51ebe72102af759d\",\"git_blob\":\"491c48690d9302d036c866acbaf273b5a3546ed4\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--491c48690d93.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard34/MANIFEST.json\",\"research/checkpoints/494839-original-guard34/original/control_evidence/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD34_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"4ebd6d14d8ec215e11c7423c39342516275714a8\":{\"identity\":{\"bytes\":1356767,\"sha256\":\"dba042ff4415f60f0782a5436f6bebb4d1b1c8443c9ab99fa80baff7ba4423ae\",\"git_blob\":\"4ebd6d14d8ec215e11c7423c39342516275714a8\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--4ebd6d14d8ec.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp285/future149/construction/manifest.json\"],\"schema\":\"p196.high-fourth-upper-fifth-actual-ancestry.current147-manifest.v1\",\"recorded_status\":\"AUTHOR_STATIC_EXACT_BINDINGS_NATIVE0\",\"kind\":\"native-provider-metadata\"},\"540ac57e98853cb0475e3cf50201f71355b6f6f4\":{\"identity\":{\"bytes\":1014408,\"sha256\":\"b18ff20a92fcf55b5dbdd116006e0ffd69012ec3657a7576aa6e4d90576ec030\",\"git_blob\":\"540ac57e98853cb0475e3cf50201f71355b6f6f4\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--540ac57e9885.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp288/future150/cap/manifest.json\"],\"schema\":\"p196.cap-eight-nine-source-fourteen.accepted148-manifest.v1\",\"recorded_status\":\"AUTHOR_STATIC_COMPLETE_INDEPENDENT_SOURCE_API_PEER_PENDING\",\"kind\":\"native-provider-metadata\"},\"5ccf9cdc88138e4b49c85534bd6f11e6e257ba33\":{\"identity\":{\"bytes\":162918,\"sha256\":\"9f23bca0241870b06b2293c01a2ad016e27e7a331c27040be7c5377eaa2dfdb6\",\"git_blob\":\"5ccf9cdc88138e4b49c85534bd6f11e6e257ba33\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/prepared-manifest--5ccf9cdc8813.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-preimage-right-joint-raw-six-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_ALL_SIX_SOURCE_PEERS_CLOSED_PENDING_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"61489fe7b4145355c91eef96ed9cebed2ff6d3a4\":{\"identity\":{\"bytes\":557912,\"sha256\":\"1f309dba01310a91842fe06970c338089e0534c947af4a319cb4272d3698558e\",\"git_blob\":\"61489fe7b4145355c91eef96ed9cebed2ff6d3a4\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/fresh-cache-manifest--61489fe7b414.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard36/completed/raw/control_evidence/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD36_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-cache\"},\"628fbe598a14d84f8a45713a9971fb2529785bac\":{\"identity\":{\"bytes\":2297,\"sha256\":\"8a999abb26b542c8bf2a42f7011fa80cef2d08b69b6fad3a8b3cc41471a7d0cc\",\"git_blob\":\"628fbe598a14d84f8a45713a9971fb2529785bac\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest-bindings--628fbe598a14.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard37/saved59-copy/MANIFEST_BINDINGS.json\"],\"schema\":null,\"recorded_status\":null,\"kind\":\"guard36-binding\"},\"659c6e90f5440cf4e519a5e6f17a573728a4434a\":{\"identity\":{\"bytes\":844664,\"sha256\":\"2c4f04947929612ed05081fa2ab7ab1bbf87cf27c63224c338f506a296621ca5\",\"git_blob\":\"659c6e90f5440cf4e519a5e6f17a573728a4434a\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--659c6e90f544.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp288/future150/root/manifest.json\"],\"schema\":\"cap-root-eleven-finite-current-accepted148-manifest-v1\",\"recorded_status\":\"EXACT_ACCEPTED148_BINDINGS_WITH_PENDING_NATIVE0\",\"kind\":\"native-provider-metadata\"},\"7f8edb918c6b4a60326bb31ab3d4025953885223\":{\"identity\":{\"bytes\":968803,\"sha256\":\"5893679a42b890b77159856b9b134accb4c07d37bcf8fd688ee9de6bd8260b2c\",\"git_blob\":\"7f8edb918c6b4a60326bb31ab3d4025953885223\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--7f8edb918c6b.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp283/cap-current/manifest.json\"],\"schema\":\"p196.cap-t-upper-source-independent-current147-manifest.v1\",\"recorded_status\":\"EXACT_ACCEPTED147_BINDINGS_CURRENT_D495_SOURCE_NATIVE0\",\"kind\":\"native-provider-metadata\"},\"87c4b94585135f23dbbede2ef8458ce0bc58a21c\":{\"identity\":{\"bytes\":507165,\"sha256\":\"864f27356abe423660c37f4bbf9265a11128843bb6a62ebeff32cd61a0c054a3\",\"git_blob\":\"87c4b94585135f23dbbede2ef8458ce0bc58a21c\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/verification-records/cache--87c4b9458513.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard33/original/control_evidence/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD33_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-cache\"},\"8a7679775291f151bfc1d5efffbf195f82fb0ad3\":{\"identity\":{\"bytes\":162630,\"sha256\":\"e1f4ec4da74a39ae1e98c3520efbaee954b64ecc645d9abe718846970ac98bdc\",\"git_blob\":\"8a7679775291f151bfc1d5efffbf195f82fb0ad3\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/manifest--8a7679775291.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-phase48-c9-c14-raw-five-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"8d873a1d4ab74c22cb74e881b71491615a140fad\":{\"identity\":{\"bytes\":1300127,\"sha256\":\"90d86a7b5a605c85bd51a4a8b290471a7b5c1a8394408985f3f5bfdcc8af14c4\",\"git_blob\":\"8d873a1d4ab74c22cb74e881b71491615a140fad\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/accepted-pending-manifest--8d873a1d4ab7.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp276/construction_high_fourth/accepted-pending-manifest.json\"],\"schema\":\"p196.construction.high-fourth-sixth.accepted145-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"93ade28c9cd52811ae8be99743a955e40045a5b8\":{\"identity\":{\"bytes\":182603,\"sha256\":\"7b25467bc682cd2302553445187ba0b0a82ccb6e9ce59583ae777365df5a5543\",\"git_blob\":\"93ade28c9cd52811ae8be99743a955e40045a5b8\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--93ade28c9cd5.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard33/MANIFEST.json\",\"research/checkpoints/494839-original-guard33/original/control_evidence/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD33_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"a83e67e2b69b8b35d5777cd7c7ec3a702d5ceda8\":{\"identity\":{\"bytes\":811197,\"sha256\":\"9789c30c4e3f2cc8224920d5798c9785defce47a23f60ba5a4974265ced4b8de\",\"git_blob\":\"a83e67e2b69b8b35d5777cd7c7ec3a702d5ceda8\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/c-zero-three-flat-manifest--a83e67e2b69b.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp281/RootCZeroThreeFlatManifest.json\"],\"schema\":\"p196.root-czero-three-flat.accepted-provider-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"a99ca043cf461143600ee0159a3bc1eccce8f761\":{\"identity\":{\"bytes\":161830,\"sha256\":\"993a57b54a89953781b4d95e79cb1ce7fbd6a866f2d29600c643e162a8b72ada\",\"git_blob\":\"a99ca043cf461143600ee0159a3bc1eccce8f761\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/prepared-manifest--a99ca043cf46.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-phase48-c9-c14-raw-five-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_SOURCE_PEERS_CLOSED_PENDING_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"aeb5576f63e670e82cf0b646f1ced9f34ef50e1f\":{\"identity\":{\"bytes\":110943,\"sha256\":\"34724d9e09a65d336ece542087f35beccb5ba0a371602d218ed1357983d9294c\",\"git_blob\":\"aeb5576f63e670e82cf0b646f1ced9f34ef50e1f\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/manifest--aeb5576f63e6.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-x588-c14-five-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"b048d8a9930bd8b7d1bee4c313ee446e8d93d171\":{\"identity\":{\"bytes\":261395,\"sha256\":\"c6cac32f911ae4d14b90e0c292876a4a7491b019781b02e2173ceec449bdb81e\",\"git_blob\":\"b048d8a9930bd8b7d1bee4c313ee446e8d93d171\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--b048d8a9930b.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard35/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD35_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"b5492148119f5a50d882e6af1fbcd228c857ad87\":{\"identity\":{\"bytes\":9986,\"sha256\":\"765225a1d256113a727ebeac2c0bee046b4f894f735e5fbaabc442102a78654a\",\"git_blob\":\"b5492148119f5a50d882e6af1fbcd228c857ad87\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest-data--b5492148119f.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard36/inverse/MANIFEST_DATA.json\"],\"schema\":\"P196_GUARD36_COMPLETE_STRUCTURED_DATA_INVERSE_V1\",\"recorded_status\":\"COMPLETE_FORWARD_REVERSE_BYTE_EXACT_NO_EXECUTION\",\"kind\":\"guard-inverse\"},\"bb03b065a14ebf44cf18dabc68114313ad2eb262\":{\"identity\":{\"bytes\":1325857,\"sha256\":\"e21c58195b5405222d49620cdfebdea135fec3306cf961bc1c3e1d2d24554a77\",\"git_blob\":\"bb03b065a14ebf44cf18dabc68114313ad2eb262\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/manifest--bb03b065a14e.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp288/future150/construction/manifest.json\"],\"schema\":\"p196.construction-high-fourth-tail3.accepted148-manifest.v1\",\"recorded_status\":\"AUTHOR_PREPARED_UNENTERED\",\"kind\":\"native-provider-metadata\"},\"c3d58e5c36a46c721c8a61b18d9c03a27699f00e\":{\"identity\":{\"bytes\":135293,\"sha256\":\"bd0953300b71c319be9b90c5998d88bb2fb6b8ad3951f288d18b93ed42dfe243\",\"git_blob\":\"c3d58e5c36a46c721c8a61b18d9c03a27699f00e\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/prepared-manifest--c3d58e5c36a4.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-actual-fc758-phase49-two-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_SOURCE_PEERS_CLOSED_PENDING_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"dfbba1aa6acac74ebeb5ac7e131ea1de6fda64e5\":{\"identity\":{\"bytes\":135478,\"sha256\":\"af4b9a5fbba47beba476f0b916fcbaa114ec28b3dec1514ce375ffa32d790313\",\"git_blob\":\"dfbba1aa6acac74ebeb5ac7e131ea1de6fda64e5\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/manifest--dfbba1aa6aca.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-actual-fc758-phase49-two-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"e64ecc2b49988e8a83a1548c8ffa66013bc9b766\":{\"identity\":{\"bytes\":986,\"sha256\":\"aaa2b8b8033ee0d53ae9e4420d06cceb2bedde1ad439ccde83d496066a335c24\",\"git_blob\":\"e64ecc2b49988e8a83a1548c8ffa66013bc9b766\"},\"canonical_path\":\"research/digit-carry/pulses/odd-pulse-growth-bounds/control-records/manifest--e64ecc2b4998.json\",\"original_roles\":[\"research/checkpoints/odd-pulse-five-growth/manifest.json\"],\"schema\":null,\"recorded_status\":null,\"kind\":\"odd-pulse-receipt\"},\"fea83d893b2d9f1f1a7d7cb432038fc68c40da9b\":{\"identity\":{\"bytes\":340271,\"sha256\":\"5d96b868ceb9bccd356e25cfd2e7503012a8760c0e97483755ae244b2dc14704\",\"git_blob\":\"fea83d893b2d9f1f1a7d7cb432038fc68c40da9b\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--fea83d893b2d.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard35/data-inverses/MANIFEST.json\"],\"schema\":\"P196_GUARD35_COMPLETE_STRUCTURED_DATA_INVERSE_V1\",\"recorded_status\":\"COMPLETE_FORWARD_REVERSE_BYTE_EXACT_NO_EXECUTION\",\"kind\":\"guard-inverse\"},\"ff17343dcbd67b2aa5899ddf60b816335d0b1eb4\":{\"identity\":{\"bytes\":144117,\"sha256\":\"60b396b20060953b3256f7f4a5d368b81a4be5da9b552684225dde55d8cce169\",\"git_blob\":\"ff17343dcbd67b2aa5899ddf60b816335d0b1eb4\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest-data--ff17343dcbd6.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard33/inverses/MANIFEST_DATA.json\"],\"schema\":\"P196_GUARD33_STRUCTURED_WHOLE_DATA_INVERSE_V1\",\"recorded_status\":\"FULL_FORWARD_REVERSE_BYTE_EXACT\",\"kind\":\"guard-inverse\"}}")
LOCAL = json.loads("{\"2ab08c75839268b1304d5432f0c317d510c1d2f0\":{\"identity\":{\"bytes\":19588,\"sha256\":\"507b09209d9aad1bf758bade69a134e15a226ab9492a4dbfc9a8ae40a3ddd89d\",\"git_blob\":\"2ab08c75839268b1304d5432f0c317d510c1d2f0\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/source-selection--2ab08c758392.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-preimage-right-joint-mixed-first-entry-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_RAW6_FOUR_ORIGINAL_CONTINUATIONS_AND_FRESH_JOINT_SELECTION_V1\",\"recorded_status\":\"INACTIVE_ALL_DISTINCT_SOURCE_PEERS_CLOSED_NATIVE_PENDING\"},\"36ebca6cfa08de8fa4a99ad2537f0d096b67cc3a\":{\"identity\":{\"bytes\":23069,\"sha256\":\"f2f306514428fc11ee54178d9d6926dfafff859ba4ec37a0a4d04fb24a42df2e\",\"git_blob\":\"36ebca6cfa08de8fa4a99ad2537f0d096b67cc3a\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/source-selection--36ebca6cfa08.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-x588-c14-five-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_EXACT_FIVE_FRESH_SOURCE_SELECTION_V1\",\"recorded_status\":\"PREPARED_INACTIVE_ALL_DISTINCT_SOURCE_PEERS_CLOSED\"},\"385b90f2f1a7e5ec60d91c4bc374a0f424cb7241\":{\"identity\":{\"bytes\":25329,\"sha256\":\"9926cbdb2d1fe3956a71e9cbac55f5367e74bf58cf6ea05d23099a415ecc0133\",\"git_blob\":\"385b90f2f1a7e5ec60d91c4bc374a0f424cb7241\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/source-selection--385b90f2f1a7.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-preimage-right-joint-raw-six-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_C9_PREIMAGE_RIGHT_JOINT_RAW_SIX_SOURCE_SELECTION_V1\",\"recorded_status\":\"ALL_SIX_DISTINCT_SOURCE_PEERS_CLOSED_NATIVE_PENDING_INACTIVE\"},\"9b1d2da9eed269648ddded3af7aa378fbed9246d\":{\"identity\":{\"bytes\":261929,\"sha256\":\"d985ac37abb21ef0c19afd0095c556a9c38eaa83422021e6840581ed2bc4d096\",\"git_blob\":\"9b1d2da9eed269648ddded3af7aa378fbed9246d\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--9b1d2da9eed2.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard36/completed/raw/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard36/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD36_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_NINETEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"161a7a0581722670638b302ee2100197a046425f\":{\"identity\":{\"bytes\":219402,\"sha256\":\"93719a559aa426b23b728f8e16dcc1d125903aa8a47c1ecf7228e1166d59cab8\",\"git_blob\":\"161a7a0581722670638b302ee2100197a046425f\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--161a7a058172.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard34/original/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard34/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD34_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_NINETEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"129298d61782c39511676461c68609271e294468\":{\"identity\":{\"bytes\":22929,\"sha256\":\"2fcfc8ffe4f41746a36224f94dca67629a50c5f5bd5184403a18f94dd3133ce5\",\"git_blob\":\"129298d61782c39511676461c68609271e294468\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/source-selection--129298d61782.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-phase48-c9-c14-raw-five-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"P196_PHASE48_C9_C14_FIVE_RAW_SOURCE_SELECTION_V1\",\"recorded_status\":\"INACTIVE_ALL_FIVE_SOURCE_GATES_CLOSED\"},\"7b072dc05a77d55215482ac8ce3c03c3fcfc2d06\":{\"identity\":{\"bytes\":182487,\"sha256\":\"88321a6707841fa9f8cfbe1a7690ea68bb49d2c4734eee3d4814e00376af6377\",\"git_blob\":\"7b072dc05a77d55215482ac8ce3c03c3fcfc2d06\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--7b072dc05a77.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard33/original/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard33/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD33_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_FOURTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"b0387ae34f9951a3e86d363573f3da8bd27fcecc\":{\"identity\":{\"bytes\":261279,\"sha256\":\"100c3fae38ae77964ef4aadcdb6b1791dfd2e41a14a0b29611e56f9d5e3bdb41\",\"git_blob\":\"b0387ae34f9951a3e86d363573f3da8bd27fcecc\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--b0387ae34f99.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard35/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD35_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_NINETEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"07f8c8b69e4e331c81b5d40a5195efaa78725c35\":{\"identity\":{\"bytes\":52574,\"sha256\":\"e22f2e3856ea95c5ff74463f3fb344cbf7fcc2a05773a2bc49489e41e1cedf21\",\"git_blob\":\"07f8c8b69e4e331c81b5d40a5195efaa78725c35\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/nine-carry-transfer/control-records/source-selection--07f8c8b69e4e.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c9-actual-fc758-phase49-two-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_C9_ACTUAL_FC758_PHASE49_TWO_SOURCE_SELECTION_V1\",\"recorded_status\":\"INACTIVE_SOURCE_PEERS_CLOSED_PENDING_DISTINCT_CONTROL_AND_ROOT_FREEZE\"},\"0e1741c32a770d82578ee8306daa698c18bb3b05\":{\"identity\":{\"bytes\":205541,\"sha256\":\"25049e95ebe2797dfd1bce0417b0a73dca1945df6aceab0f33d61807464a82af\",\"git_blob\":\"0e1741c32a770d82578ee8306daa698c18bb3b05\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--0e1741c32a77.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard32/MANIFEST.json\",\"research/checkpoints/494839-original-guard32/original/control_evidence/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD32_NATIVE_MANIFEST_V1\",\"recorded_status\":null}}")
MAX_BODY = 1425446
MAX_TABLE = 540582
MAX_NODES = 200000
MAX_DEPTH = 64
_TABLE = None
ROLE_BODIES = {role: blob for blob, row in EXPECTED.items() for role in row["original_roles"]}
EXCLUSIVE_SCHEMAS = {row["schema"] for row in EXPECTED.values() if row["schema"] is not None
                     and row["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"}
INVERSE_SCHEMAS = {row["schema"] for row in EXPECTED.values() if row["kind"] == "guard-inverse"}


def exact_pin(value):
    B.need(type(value) is dict and set(value) == {"git_blob", "bytes", "sha256"},
           "Exact complete identity domain")
    return B.content_pin(value)


def scalar_fields(value):
    return {key: child for key, child in value.items()
            if child is None or type(child) in (str, bool, int, float)}


def typed_census(value):
    # Only the four exact structured inverse schemas encode field operations.
    # Their full grammar and both decoded endpoint bodies are checked below.
    if type(value) is dict and value.get("schema") in INVERSE_SCHEMAS:
        return F.scan({key: child for key, child in value.items() if key not in ("patch", "delta")})
    return F.scan(value)


def encoding_census(value):
    result = A.encoding_census(value)
    return {**result, "complete_identities": 0}


def load_object(root, name, identity):
    exact_pin(identity)
    B.need(identity["bytes"] <= MAX_BODY, "Finite fixed210 body bound")
    raw = B.read_regular(root, name, identity["bytes"])
    B.need(F.equal(B.identity(raw), identity), "Complete selected historical bytes changed: " + name)
    value = F.strict(raw)
    B.need(type(value) is dict, "Exact original JSON object required")
    encoding_census(value)
    typed_census(value)
    return value, raw


def compare_record(value, binding):
    B.need(type(value) is dict and value.get("schema") == binding["schema"]
           and value.get("status") == binding["recorded_status"]
           and sorted(value) == binding["top_level_fields"]
           and F.equal(scalar_fields(value), binding["scalars"])
           and F.equal(typed_census(value), binding["metadata_census"])
           and F.equal(encoding_census(value), binding["encoding_census"]),
           "Whole original schema, status, scalar types and complete field domain")


def validate_table(value):
    B.need(type(value) is dict and set(value) ==
           {"schema", "selection", "manifests", "dependencies", "nonautomatic", "qualification"}
           and value["schema"] == "p196.fixed210.historical-manifest-bindings.v1",
           "Exact fixed210 sidecar schema")
    s = value["selection"]
    B.need(s["actual_commit"] == "972c7708ed2bb81002f7ea91b19166b539227359"
           and s["actual_tree"] == "d49a4b8bebd77479eb040d9c4e303fa7b0316267",
           "Exact installed historical payload target")
    for key, count in (("automatic_bodies", 37), ("automatic_original_roles", 40),
                       ("nonautomatic_selection_bodies", 18), ("nonautomatic_selection_roles", 21),
                       ("new_selection_dependencies", 9), ("prior_control_dependencies", 1)):
        B.need(type(s[key]) is int and s[key] == count, "Finite exact domain: " + key)
    result = {}
    base_keys = {"identity", "canonical_path", "original_roles", "schema", "recorded_status",
                 "top_level_fields", "metadata_census", "encoding_census", "scalars"}
    for key, domain in (("manifests", EXPECTED), ("dependencies", LOCAL)):
        B.need(type(value[key]) is list and len(value[key]) == len(domain), "Complete finite record list")
        for row in value[key]:
            blob = exact_pin(row["identity"])["git_blob"]
            B.need(blob in domain and blob not in result, "No duplicate or unselected body")
            extra = {"kind", "constraints", "links"} if key == "manifests" else (
                {"prior_admission"} if blob == "0e1741c32a770d82578ee8306daa698c18bb3b05" else set())
            B.need(set(row) == base_keys | extra
                   and F.equal({k: row[k] for k in domain[blob]}, domain[blob])
                   and B.safe_path(row["canonical_path"])
                   and type(row["original_roles"]) is list and row["original_roles"]
                   and len(row["original_roles"]) == len(set(row["original_roles"]))
                   and all(B.safe_path(role) for role in row["original_roles"]),
                   "Exact whole payload, current destination and original roles")
            B.need(type(row["top_level_fields"]) is list
                   and row["top_level_fields"] == sorted(set(row["top_level_fields"]))
                   and type(row["scalars"]) is dict, "Exact complete field and scalar domains")
            for name in ("metadata_census", "encoding_census"):
                c = row[name]
                B.need(type(c) is dict and set(c) == {"nodes", "maximum_depth", "complete_identities"}
                       and all(F.integer(n) for n in c.values())
                       and 1 <= c["nodes"] <= MAX_NODES and c["maximum_depth"] <= MAX_DEPTH,
                       "Unchanged bounded complete metadata traversal")
            result[blob] = row
    B.need(set(result) == set(EXPECTED) | set(LOCAL), "Exact37 automatic plus10 local dependency bodies")
    for row in value["manifests"]:
        labels = set()
        for dep in row["links"]:
            B.need(type(dep) is dict and set(dep) ==
                   {"label", "identity", "canonical_path", "original_paths", "json_path"},
                   "Complete exact local link domain")
            target = result[exact_pin(dep["identity"])["git_blob"]]
            B.need(F.equal(dep["identity"], target["identity"])
                   and dep["canonical_path"] == target["canonical_path"]
                   and type(dep["label"]) is str and dep["label"] not in labels
                   and set(dep["original_paths"]) == set(row["original_roles"])
                   and all(path in target["original_roles"] for path in dep["original_paths"].values())
                   and (dep["json_path"] is None or
                        (type(dep["json_path"]) is list and all(type(k) is str for k in dep["json_path"]))),
                   "Exact selected original/current dependency membership")
            labels.add(dep["label"])
    nonauto = value["nonautomatic"]
    B.need(type(nonauto) is list and len(nonauto) == 18
           and sum(len(r["original_roles"]) for r in nonauto) == 21
           and len({r["identity"]["git_blob"] for r in nonauto}) == 18,
           "All18 selection bodies remain outside automatic admission")
    for r in nonauto:
        B.need(set(r) == {"identity", "canonical_path", "original_roles", "automatic_manifest_admission"}
               and r["automatic_manifest_admission"] is False
               and B.safe_path(r["canonical_path"]) and all(B.safe_path(p) for p in r["original_roles"])
               and type(r["identity"]["bytes"]) is int and r["identity"]["bytes"] >= 0
               and B.digest(r["identity"]["git_blob"], 40)
               and r["identity"]["git_blob"] not in EXPECTED, "No selection acquires automatic authority")
    return result


def bindings():
    global _TABLE
    if _TABLE is None:
        base = Path(__file__).resolve().parent
        for name, identity in DEPENDENCIES.items():
            raw = B.read_regular(base, name, identity["bytes"])
            B.need(F.equal(B.identity(raw), identity), "Whole strict dependency changed: " + name)
        raw = B.read_regular(base, DATA_FILE, MAX_TABLE)
        B.need(F.equal(B.identity(raw), DATA_PIN), "Complete fixed210 table changed")
        _TABLE = validate_table(F.strict(raw))
    return _TABLE


def local_dependencies(root, name, role, binding, table, value):
    current = name == binding["canonical_path"]
    B.need(current or name == role, "Exact current or original source-view path")
    values, raws, receipts = {}, {}, []
    for dep in binding["links"]:
        path = dep["canonical_path"] if current else dep["original_paths"][role]
        parsed, raw = load_object(root, path, dep["identity"])
        compare_record(parsed, table[dep["identity"]["git_blob"]])
        if dep["json_path"] is not None:
            linked = value
            for key in dep["json_path"]:
                B.need(type(linked) is dict and key in linked, "Complete local-link field route")
                linked = linked[key]
            B.need(F.equal(B.content_pin(linked), dep["identity"]), "Exact local link payload identity")
        values[dep["label"]], raws[dep["label"]] = parsed, raw
        receipts.append({"path": path, "identity": B.identity(raw),
                         "local_historical_dependency_only": True, "automatic_admission_granted": False})
    return values, raws, receipts



def verify_guard_control(value, binding, dependencies):
    expected = binding["constraints"]
    guard, counts = expected["guard"], value["counts"]
    B.need(type(guard) is int and guard in (33, 34, 35, 36)
           and value["schema"] == f"P196_ORIGINAL_GUARD{guard}_NATIVE_MANIFEST_V1"
           and value["task"] == f"root494839-original-guard{guard}"
           and value["checkpoint_root"] == f"research/checkpoints/494839-original-guard{guard}"
           and value["activation_path"] == value["checkpoint_root"] + "/ACTIVATE.json"
           and value["workflow_path"] == f".github/workflows/research-494839-original-guard{guard}-once.yml"
           and value["separate_official_object_checker"] is False
           and value["automatic_retry_allowed"] is False, "Exact inert original Guard control")
    B.need(F.equal(value["limits"], {"timeout_seconds": 1200,
                                    "address_space_bytes": 6442450944, "jobs": 1}),
           "Literal original Guard resource policy")
    for key in ("counts", "limits", "runtime", "owner_freeze"):
        B.need(F.equal(value[key], expected[key]), "Every exact original control field: " + key)
    selection = dependencies["selection"]
    B.need(selection["schema"] == f"P196_ORIGINAL_GUARD{guard}_EXACT_SELECTION_V1"
           and selection["status"] == expected["selection_status"], "Exact disabled original selection")
    rebuilt = dict(selection)
    del rebuilt["status"]
    rebuilt["schema"] = value["schema"]
    rebuilt["selection"] = binding["links"][0]["identity"]
    B.need(F.equal(rebuilt, value), "Whole control/selection decoded equality")
    sources = value["build_order"]
    n = expected["counts"]["new_guard_sources"]
    B.need(type(sources) is list and len(sources) == n and n == (14 if guard == 33 else 19)
           and all(type(row["index"]) is int and type(row["new_subject_index"]) is int for row in sources)
           and [row["index"] for row in sources] == list(range(n))
           and [row["new_subject_index"] for row in sources] == list(range(n))
           and len({row["module"] for row in sources}) == n, "Complete ordered original source domain")
    actual_order = []
    for row in sources:
        B.need(B.module(row["module"]) and row["relative_source"] == row["module"].replace(".", "/") + ".lean"
               and row["role"] == "new_guard_source" and row["partition"] == "CURRENT_REVIEWED_FRESH_SOURCE"
               and row["status"] == "FRESH_NEW_SOURCE_UNCOMPILED"
               and row["evidence_kind"] == "LEAN_THEOREM_AND_DEFINITION_SOURCE"
               and B.strings(row["imports"]) and B.strings(row["options"])
               and B.strings(row["audits"]) and B.strings(row["literal_ordered_audits"]),
               "Original plans do not become original or current success")
        B.content_pin(row["source"])
        driver = row["public_type_audit"]
        B.content_pin(driver["source"])
        B.need(B.module(driver["module"])
               and driver["relative_source"] == driver["module"].replace(".", "/") + ".lean"
               and F.integer(row["public_type_count"]) and F.integer(driver["public_type_count"])
               and row["public_type_count"] == driver["public_type_count"]
               and F.equal(driver["audits"], row["audits"])
               and F.equal(driver["literal_ordered_audits"], row["audits"]),
               "Exact source/imported-type ordered audit linkage")
        actual_order.append({"module": row["module"], "source": row["source"],
                             "public_type_driver": driver["source"], "audits": row["audits"],
                             "public_types": row["public_type_count"]})
    B.need(F.equal(actual_order, expected["source_order"]), "Every selected original source and driver")
    B.need(all(F.integer(number) for number in counts.values())
           and counts["new_guard_sources"] == counts["source_processes_max"]
           == counts["imported_type_audits_max"] == n
           and counts["source_bytes"] == sum(row["source"]["bytes"] for row in sources)
           and counts["driver_bytes"] == sum(row["public_type_audit"]["source"]["bytes"] for row in sources)
           and counts["new_public_types"] == sum(row["public_type_count"] for row in sources)
           and counts["total_source_ordered_axioms"] == sum(len(row["audits"]) for row in sources)
           and counts["native_qualified_objects"] + counts["external_original_objects"]
           == counts["restored_qualified_objects"] == counts["saved_git_objects"]
           and counts["native_object_bytes"] + counts["external_object_bytes"]
           == counts["restored_object_bytes"] == counts["saved_git_object_bytes"],
           "Complete original count and byte arithmetic")
    P.required_zero(counts, ("first_carrier_objects", "first_carrier_object_bytes",
        "new_external_archive_acquisitions", "external_new_full_public_type_credit",
        "dependency_cache_sources", "bounded_computational_sources", "quarantined_objects",
        "quarantined_type_audits", "old_source_or_type_replays"), "No copied-provider or old-source replay")
    B.need(F.equal(value["public_type_audits_by_module"],
                   {row["module"]: row["public_type_audit"] for row in sources}),
           "Complete keyed original type-driver domain")
    subjects = value["source_reviews"]["subjects"]
    B.need(type(subjects) is list and len(subjects) == n, "Complete original peer-source domain")
    for row, subject in zip(sources, subjects):
        B.need(all(F.equal(row[key], subject[key]) for key in
                   ("module", "source", "author_api", "independent_peer",
                    "source_authority_binding", "driver_authority")), "Original peer/API/driver correspondence")
    B.need(value["owner_freeze"]["root_rechecks_first_native_ownership_before_activation"] is True
           and value["owner_freeze"]["activation_and_endpoints_owner"] == "Root only",
           "Original conditional ownership is not present authority")
    return {"historical_planned_sources": n,
            "historical_planned_public_types": counts["new_public_types"],
            "historical_planned_ordered_axioms": counts["total_source_ordered_axioms"],
            "recorded_separate_official_checker": False,
            "historical_source_identities": [B.content_pin(row["source"]) for row in sources]}



def verify_guard_cache(value, binding, dependencies):
    expected = binding["constraints"]
    guard = expected["guard"]
    B.need(type(guard) is int and guard in (33, 34, 36)
           and value["schema"] == f"P196_ORIGINAL_GUARD{guard}_FRESH_CACHE_V1"
           and F.equal({key: child for key, child in value.items()
                        if child is None or type(child) in (str, bool, int, float)},
                       expected["scalars"]), "Every literal copied-cache scalar and type")
    P.required_zero(value, ("affine_new_mathematical_or_full_type_credit",
        "dependency_compiler_invocations", "first_carrier_objects_copied",
        "historical_registry_or_ledger_writes", "new_external_archive_acquisitions",
        "old_archive_downloads", "old_original_endpoint_requests", "prior_passed_type_audit_reexecutions",
        "quarantined_original_objects_copied", "quarantined_original_proof_recompilations",
        "restored_provider_compiler_invocations", "root361_new_full_public_type_audits"),
        "Copied original objects confer no new execution or theorem credit")
    B.need(value["rows"] == [] and value["first_carrier_import_rows"] == []
           and value["global_prior_qualification_scope_unchanged"] is True,
           "The copied-provider partitions retain their original scope")
    restored, native, external = (value[key] for key in
                                 ("restored_rows", "native_restored_rows", "root361_restored_rows"))
    B.need(all(type(rows) is list for rows in (restored, native, external))
           and [row["module"] for row in restored] == expected["restored_order"]
           and [row["module"] for row in native] == expected["native_order"]
           and [row["module"] for row in external] == expected["external_order"],
           "Complete original provider orders")
    by_module = {row["module"]: row for row in native + external}
    B.need(len(native) == value["native_objects_copied"]
           and len(external) == value["root361_objects_copied"] == value["root361_saved_objects_copied"] == 25
           and len(restored) == len(by_module) == value["copied_dependency_count"]
           == value["prior_ready_object_count"] == value["saved_git_objects_copied"]
           and F.equal({row["module"]: row for row in restored}, by_module)
           and F.equal(value["saved_git_restored_rows"], restored)
           and sum(row["object"]["bytes"] for row in restored) == value["required_prior_object_bytes"],
           "Every copied partition, source/object pair and byte count")
    for row in restored:
        B.need(B.module(row["module"]) and B.strings(row["imports"])
               and row["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"
               and row["original_qualification_scope_unchanged"] is True, "Literal original provider scope")
        for key in ("source", "object", "original_qualification_digest"):
            B.content_pin(row[key])
        P.required_zero(row, ("historical_registry_or_ledger_writes", "imported_type_audit_invocations",
            "new_external_archive_acquisitions", "new_full_public_type_credit", "old_archive_downloads",
            "original_endpoint_requests", "provider_compiler_invocations", "source_compiler_invocations"),
            "Copied providers do not gain new calls")
        if "new_mathematical_credit" in row:
            P.required_zero(row, ("new_mathematical_credit",), "No affine proof promotion")
        locator = row["original_qualification_locator"]
        B.content_pin(locator["document"])
        B.need(type(locator["path"]) is list and locator["path"]
               and all((type(part) is str and part) or (type(part) is int and part >= 0)
                       for part in locator["path"]), "Typed original qualification location")
        if "retained_carrier" in row:
            carrier = row["retained_carrier"]
            B.need(carrier["module"] == row["module"]
                   and F.equal(B.content_pin(carrier["object"]), B.content_pin(row["object"]))
                   and F.equal(B.content_pin(carrier["source"]), B.content_pin(row["source"]))
                   and B.safe_path(carrier["retained_path"]), "Complete carrier/source/object linkage")
            B.content_pin(carrier["payload"])
            if carrier["route"] == "RAW_GIT":
                B.need(F.equal(B.content_pin(carrier["payload"]), B.content_pin(row["object"])),
                       "Raw copied carrier identity")
            else:
                B.need(carrier["route"] == "BOUNDED_ZLIB_GIT", "Exact original compressed data route")
                B.content_pin(carrier["carrier_descriptor"])
        else:
            retained = row["retained_and_fully_emitted"]
            B.need(B.safe_path(retained["path"])
                   and F.equal(B.content_pin(retained["pin"]), B.content_pin(row["object"])),
                   "Complete retained original object identity")
    manifest = dependencies["manifest"]
    B.need(manifest["schema"] == f"P196_ORIGINAL_GUARD{guard}_NATIVE_MANIFEST_V1"
           and manifest["counts"]["restored_qualified_objects"] == len(restored)
           and manifest["counts"]["restored_object_bytes"] == value["required_prior_object_bytes"],
           "Exact control/cache linkage without inferred success")
    for key in set(manifest).intersection(value) - {"schema"}:
        B.need(F.equal(manifest[key], value[key]), "Every shared original control/cache field")
    fresh = value["verified_new_guard_objects"]
    B.need(type(fresh) is list and len(fresh) == {33: 0, 34: 4, 36: 1}[guard]
           and F.equal(fresh, expected["recorded_fresh_objects"]),
           "Every recorded original fresh-object row remains literal")
    seen = set()
    for row in fresh:
        B.need(type(row) is dict and set(row) == {"module", "fresh"}
               and type(row["fresh"]) is dict
               and set(row["fresh"]) == {"index", "object", "origin", "source"},
               "Exact original fresh-object record fields")
        item = row["fresh"]
        index = item["index"]
        B.need(type(index) is int and 0 <= index < len(manifest["build_order"]) and index not in seen,
               "Unique original selected-source index")
        seen.add(index)
        source = manifest["build_order"][index]
        B.need(row["module"] == source["module"]
               and F.equal(B.content_pin(item["source"]), B.content_pin(source["source"]))
               and item["origin"] == f"ORIGINAL_GUARD{guard}_SOURCE_BUILD",
               "Recorded object joins its exact original source selection")
        B.content_pin(item["object"])
    return {"historical_copied_objects": len(restored), "historical_native_copies": len(native),
            "historical_external_copies": len(external),
            "historical_recorded_new_guard_objects": len(fresh),
            "historical_fresh_object_records": fresh,
            "fresh_object_records_are_original_claims_only": True,
            "original_outcomes_require_separate_adoption_records": True,
            "historical_provider_source_identities": [B.content_pin(row["source"]) for row in restored],
            "original_failed_or_unentered_sources_not_admitted": True}




def verify_inverse(value, binding, dependencies, raws):
    expected = binding["constraints"]
    guard = expected["guard"]
    field = expected["delta_field"]
    B.need(type(guard) is int and guard in (33, 34, 35, 36)
           and value["name"] == "manifest"
           and F.equal(value["before"], expected["before"])
           and F.equal(value["after"], expected["after"])
           and F.equal(value["codec"], expected["codec"])
           and F.equal(value["serialization"], expected["serialization"])
           and field == ("delta" if guard == 36 else "patch"),
           "Exact original structured inverse endpoints, codec and serialization")
    common = {"schema", "status", "name", "before", "after", "codec", "serialization", field}
    if guard == 36:
        B.need(set(value) == common | {"forward_exact", "inverse_exact"}
               and value["forward_exact"] is True and value["inverse_exact"] is True,
               "Both original Guard36 byte directions are required")
    else:
        B.need(set(value) == common | {"forward_reverse_byte_exact"}
               and value["forward_reverse_byte_exact"] is True,
               "The original complete forward/reverse claim is literal")
    before, after = dependencies["before"], dependencies["after"]
    B.need(F.equal(B.identity(raws["before"]), exact_pin(value["before"]))
           and F.equal(B.identity(raws["after"]), exact_pin(value["after"]))
           and before["schema"] == f"P196_ORIGINAL_GUARD{guard - 1}_NATIVE_MANIFEST_V1"
           and after["schema"] == f"P196_ORIGINAL_GUARD{guard}_NATIVE_MANIFEST_V1",
           "Both complete local original manifest versions are mandatory")
    forward = A.apply_guard32(before, value[field])
    backward = A.apply_guard32(forward, value[field], True)
    F.scan(forward)
    F.scan(backward)
    B.need(F.equal(forward, after) and F.equal(backward, before)
           and A.json_bytes(forward) == raws["after"]
           and A.json_bytes(backward) == raws["before"],
           "Full decoded and byte-exact forward/inverse with complete original key order")
    return {"complete_original_data_inverse": True,
            "inverse_before": value["before"], "inverse_after": value["after"],
            "data_codec_executed": False, "structured_data_only": True,
            "historical_only_no_source_outcome": True}



def embedded_text_bindings(value):
    count = 0
    stack = [value]
    while stack:
        node = stack.pop()
        if type(node) is dict:
            for text_key, pin_key in (("complete_source", "source"),
                                      ("complete_descriptor_text", "descriptor_pin"),
                                      ("original_binding_full_utf8", "original_binding_identity")):
                if text_key in node:
                    B.need(type(node[text_key]) is str and pin_key in node,
                           "Complete embedded original text and its identity")
                    raw = node[text_key].encode("utf-8")
                    B.need(len(raw) <= MAX_BODY
                           and F.equal(B.identity(raw), B.content_pin(node[pin_key])),
                           "Whole embedded original UTF8 identity")
                    count += 1
            stack.extend(node.values())
        elif type(node) is list:
            stack.extend(node)
    return count


def verify_provider_locator(locator, provider, side):
    B.need(type(locator) is dict and side in ("source", "object"), "Typed original provider locator")
    expected = B.content_pin(provider[side])
    kind = locator["kind"]
    if kind == "existing_archive_descriptor":
        text = locator["complete_descriptor_text"]
        B.need(type(text) is str
               and F.equal(B.identity(text.encode("utf-8")), B.content_pin(locator["descriptor_pin"])),
               "Complete original descriptor byte inverse")
        descriptor = F.strict(text.encode("utf-8"))
        B.need(descriptor["module"] == provider["module"] and descriptor["kind"] == side
               and F.equal(B.content_pin(descriptor["observed_raw"]), expected)
               and descriptor["original_bytes_preserved"] is True
               and descriptor["raw_source_or_object_executed"] is False
               and descriptor["new_proof_or_admission"] is False,
               "Original descriptor observation, not new object acceptance")
        B.need(B.safe_path(locator["report_path"]) and B.safe_path(locator["descriptor_path"]),
               "Exact original descriptor paths")
    elif kind == "public_git_utf8_source_blob":
        B.need(side == "source" and locator.get("repository", "taco-jpg/p196-algorithm") == "taco-jpg/p196-algorithm"
               and F.equal(B.content_pin(locator["pin"]), expected),
               "Original public source pin")
    elif kind == "existing_exporter04_record_segments":
        record = locator["complete_record_locator"]
        B.need(record["module"] == provider["module"] and record["kind"] == side
               and F.equal(B.content_pin(record["raw"]), expected)
               and B.safe_path(record["path"]) and record["encoding"] == locator["codec"] == "zlib+base64",
               "Exact original exporter record metadata")
        text_pin = B.content_pin(record["record_text"])
        total, previous = 0, None
        B.need(type(record["segments"]) is list and record["segments"], "Complete original segment list")
        for segment in record["segments"]:
            part = B.content_pin(segment["part"])
            keys = ("part_index", "part_start", "part_end_exclusive", "packet_start", "packet_end_exclusive")
            B.need(all(type(segment[k]) is int and segment[k] >= 0 for k in keys),
                   "Strict original segment coordinates")
            start, end = segment["part_start"], segment["part_end_exclusive"]
            ps, pe = segment["packet_start"], segment["packet_end_exclusive"]
            B.need(start < end <= part["bytes"] and end - start == pe - ps
                   and (previous is None or ps == previous), "Whole ordered record segment coverage")
            previous, total = pe, total + end - start
        B.need(total == text_pin["bytes"], "Complete original encoded record length")
    elif kind == "existing_original_encoded_record":
        record = locator["complete_binding"]
        B.need(F.equal(B.content_pin(record["raw"]), expected)
               and record["encoding"] == locator["codec"] == "zlib+base64"
               and B.safe_path(record["destination"]) and B.safe_path(record["original_path"])
               and type(record["raw_decodes_by_preparer"]) is int and record["raw_decodes_by_preparer"] == 0,
               "Original encoded-record metadata preserves zero new decoding")
        if "original_character_slice" in record:
            B.need(set(record) == {"canonical_record_sha256", "compressed_base64_text_sha256",
                   "destination", "encoded_data_characters", "encoding", "original_character_slice",
                   "original_path", "raw", "raw_decodes_by_preparer", "raw_seal_record", "record_text"},
                   "Exact original slice-and-seal locator shape")
            bounds = record["original_character_slice"]
            text_pin = B.content_pin(record["record_text"])
            B.need(type(bounds["start"]) is int and type(bounds["end_exclusive"]) is int
                   and 0 <= bounds["start"] < bounds["end_exclusive"]
                   and bounds["end_exclusive"] - bounds["start"] == text_pin["bytes"],
                   "Complete original encoded record slice")
            seal = record["raw_seal_record"]
            B.need(seal["module"] == provider["module"] and seal["kind"] == side
                   and F.equal(B.content_pin(seal), expected), "Exact recorded original raw seal")
        else:
            core = {"compact_record", "destination", "encoded_characters", "encoded_data_identity",
                    "encoding", "original_path", "raw", "raw_decodes_by_preparer"}
            extras = set(record) - core
            B.need(set(record) >= core and extras in (
                {"original_raw_manifest_member", "raw_seal_result"},
                {"exact_original_record", "exact_original_data_json_lexeme"},
                {"exact_original_record"},
                {"complete_original_locator", "copy_record_end_utf16", "copy_record_start_utf16",
                 "exact_original_record", "original_record_end_utf16", "original_record_start_utf16",
                 "raw_manifest_index"}), "Only the four exact compact original locator shapes")
            compact, encoded = B.content_pin(record["compact_record"]), B.content_pin(record["encoded_data_identity"])
            B.need(type(record["encoded_characters"]) is int
                   and record["encoded_characters"] == encoded["bytes"] < compact["bytes"],
                   "Complete original encoded text length")
            if "original_raw_manifest_member" in record:
                member = record["original_raw_manifest_member"]
                B.need(member["module"] == provider["module"] and member.get("role", member.get("kind")) == side
                       and F.equal(B.content_pin(member["raw"]), expected)
                       and F.equal(B.content_pin(member["original_encoded_record"]), compact),
                       "Original manifest member and encoded record correspondence")
            if "exact_original_data_json_lexeme" in record:
                B.need(B.content_pin(record["exact_original_data_json_lexeme"])["bytes"] == encoded["bytes"] + 2,
                       "Original quoted encoded lexeme length")
            if "complete_original_locator" in record:
                origin = record["complete_original_locator"]
                original = B.content_pin(record["exact_original_record"])
                if origin["kind"] == "ELIGIBLE_ORIGINAL_MEMBER_PENDING_ROOT_RAW_VERIFICATION":
                    B.need(origin["module"] == provider["module"] and origin["member_kind"] == side
                           and F.equal(B.content_pin(origin["declared_clear_identity"]), expected)
                           and origin["independently_fetched_clear_role"] is None
                           and origin["object_bytes_read"] is False
                           and origin["raw_verification_pending"] is True
                           and type(origin["raw_member_decodes"]) is int and origin["raw_member_decodes"] == 0
                           and type(origin["raw_verification_invocations_by_reviewer"]) is int
                           and origin["raw_verification_invocations_by_reviewer"] == 0,
                           "The pending original raw-verification locator remains unverified")
                else:
                    B.need(origin["module"] == provider["module"] and origin["kind"] == side
                           and F.equal(B.content_pin(origin["raw"]), expected)
                           and origin["opaque_record"]["decoded"] is False,
                           "Original raw locator preserves its undecoded scope")
                for prefix in ("copy", "original"):
                    first, last = record[prefix + "_record_start_utf16"], record[prefix + "_record_end_utf16"]
                    B.need(type(first) is int and type(last) is int and 0 <= first < last
                           and last - first == original["bytes"], "Whole original record coordinate length")
    elif kind in ("existing_gzip_base64_literal_parts", "existing_raw_base64_literal_parts"):
        whole = B.content_pin(locator["opaque"])
        B.need(type(locator["literal_parts"]) is list and locator["literal_parts"],
               "Original literal transport part list")
        offset = 0
        for part in locator["literal_parts"]:
            pin = B.content_pin(part["pin"])
            B.need(type(part["start"]) is int and type(part["end_exclusive"]) is int
                   and part["start"] == offset and part["end_exclusive"] - offset == pin["bytes"]
                   and pin["bytes"] > 0, "Complete contiguous original transport coordinates")
            offset = part["end_exclusive"]
        B.need(offset == whole["bytes"], "Full original opaque length")
        if kind == "existing_gzip_base64_literal_parts":
            B.need(locator.get("codec", "gzip+base64") == "gzip+base64", "Exact original gzip transport metadata")
            if locator.get("compressed_identity") is not None:
                B.content_pin(locator["compressed_identity"])
            # An original null compressed identity stays absent; no digest is invented.
    else:
        B.need(kind == "existing_native_zlib_json_packet", "Only seven exact original locator kinds")
        record = locator["required_packet_fields"]
        B.need(side == "object" and record["module"] == provider["module"]
               and record["compression"] == "zlib" and record["encoding"] == "base64"
               and locator["codec"] == "zlib+base64" and locator["payload_field"] == "payload"
               and F.equal(B.content_pin(record["raw"]), expected)
               and F.equal(B.content_pin(record["source"]), B.content_pin(provider["source"])),
               "Exact source/object packet metadata without current decoding")
        for key in ("packet", "compressed_identity", "encoded_identity"):
            B.content_pin(locator[key])
        # Some exact original packets omit this metadata; absence is not a pin.
        # Whole-byte and table joins still bind the original presence or absence.
        if "decoder_field_authority" in locator:
            B.content_pin(locator["decoder_field_authority"])
    return kind


def verify_native_provider(value, binding):
    c = binding["constraints"]
    B.need(F.equal(scalar_fields(value), c["scalar_scope"])
           and F.equal(value.get("operations"), c["operations"]),
           "All original native0, pending, partial and historical scalar qualifications")
    providers, pending = value[c["providers_key"]], value[c["pending_key"]]
    B.need(type(providers) is list and len(providers) == c["provider_count"]
           and type(pending) is list and len(pending) == c["pending_count"],
           "Complete exact original provider and pending domains")
    names = set()
    locator_counts = {}
    for row in providers:
        B.need(type(row) is dict and B.module(row["module"]) and row["module"] not in names
               and B.strings(row["imports"]) and type(row["locators"]) is dict
               and set(row["locators"]) == {"source", "object"},
               "Unique typed original source/object provider")
        names.add(row["module"])
        for side in ("source", "object"):
            B.content_pin(row[side])
            locators = row["locators"][side]
            if type(locators) is dict:
                locators = [locators]
            B.need(type(locators) is list and locators, "Complete original source/object locator list")
            for locator in locators:
                kind = verify_provider_locator(locator, row, side)
                locator_counts[kind] = locator_counts.get(kind, 0) + 1
    if "accepted_provider_count" in value:
        B.need(type(value["accepted_provider_count"]) is int
               and value["accepted_provider_count"] == len(providers), "Strict original provider count")
    pending_names = set()
    for row in pending:
        B.need(type(row) is dict and B.module(row["module"]) and B.strings(row["imports"])
               and row["module"] not in names and row["module"] not in pending_names,
               "Pending original suppliers are distinct from accepted metadata")
        pending_names.add(row["module"])
        B.content_pin(row["source"])
        if "object" in row:
            B.need(row["object"] is None, "No pending supplier object is inferred")
        for key in ("native_acceptance", "source_native_acceptance"):
            if key in row:
                B.need(row[key] is False, "Original pending status grants no new admission")
    closures = value[c["closures_key"]] if c["closures_key"] is not None else []
    B.need(type(closures) is list and len(closures) == c["closure_count"],
           "Complete original per-source closure list")
    earlier = set()
    for closure in closures:
        B.need(B.module(closure["module"]) and closure["module"] not in earlier,
               "Unique ordered original target")
        accepted = closure.get("accepted_modules", closure.get("accepted_parent_modules"))
        unentered = closure.get("pending_modules", closure.get("pending_external_modules", []))
        prior = closure.get("earlier_new_modules", [])
        B.need(B.strings(accepted) and len(accepted) == len(set(accepted)) and set(accepted) <= names
               and B.strings(unentered) and len(unentered) == len(set(unentered))
               and set(unentered) <= pending_names | earlier
               and B.strings(prior) and len(prior) == len(set(prior)) and set(prior) <= earlier,
               "Exact original accepted, pending and earlier-new closure membership")
        for key in ("accepted_count", "accepted_parent_count"):
            if key in closure:
                B.need(type(closure[key]) is int and closure[key] == len(accepted),
                       "Strict original closure count")
        if "source" in closure:
            B.content_pin(closure["source"])
        if "complete_dependency_order" in closure:
            order = closure["complete_dependency_order"]
            B.need(B.strings(order) and len(order) == len(set(order))
                   and set(order) == set(accepted) | set(unentered) | set(prior),
                   "Complete original dependency order domain")
        earlier.add(closure["module"])
    if "source_order" in value:
        B.need(value["source_order"] == [r["module"] for r in closures],
               "Every original current target remains in its recorded order")
    ledger = value["accepted_ledger"]
    partial_ledger = "sha256" not in ledger
    expected_partial = binding["identity"]["git_blob"] in (
        "540ac57e98853cb0475e3cf50201f71355b6f6f4", "659c6e90f5440cf4e519a5e6f17a573728a4434a")
    B.need(partial_ledger is expected_partial, "Historical partial identities must remain explicitly partial")
    if partial_ledger:
        B.need(set(ledger) == {"blob", "bytes"} and B.digest(ledger["blob"], 40)
               and type(ledger["bytes"]) is int and ledger["bytes"] > 0
               and binding["identity"]["git_blob"] in
               ("540ac57e98853cb0475e3cf50201f71355b6f6f4", "659c6e90f5440cf4e519a5e6f17a573728a4434a"),
               "Only the two exact historical partial ledger identities remain partial")
    else:
        B.content_pin(ledger)
    embedded = embedded_text_bindings(value)
    return {"historical_provider_records": len(providers), "historical_pending_records": len(pending),
            "historical_target_closures": len(closures), "original_locator_kinds": locator_counts,
            "complete_embedded_text_inverses": embedded,
            "historical_ledger_lacks_sha256": partial_ledger,
            "external_payloads_rehashed": False, "original_status_claims_only": True,
            "pending_or_failed_versions_not_promoted": True, "provider_execution_credit": 0}



def source_projection(row):
    B.need(type(row) is dict, "Typed original source row")
    index = row["target_index"] if "target_index" in row else row["index"]
    audits = row["ordered_audits"] if "ordered_audits" in row else row["audits"]
    return {"module": row["module"], "source": row["source"], "imports": row["imports"],
            "ordered_audits": audits, "target_index": index}


def verify_ffba_dependency(value, dependency, binding):
    c, selection = binding["constraints"], value["source_selection"]
    B.need(dependency["schema"] == c["dependency_schema"]
           and dependency["status"] == c["dependency_status"]
           and F.equal(scalar_fields(dependency), c["dependency_scalar_fields"])
           and F.equal(B.content_pin(selection["authoritative_source_only_selection"]),
                       binding["links"][0]["identity"]), "Exact inactive original selection")
    raw_rows = dependency[c["dependency_rows_key"]]
    B.need(type(raw_rows) is list and len(raw_rows) == c["source_count"]
           and len(c["source_rows"]) == len(raw_rows), "Complete named original source-only domain")
    rows = []
    for row, expected in zip(raw_rows, c["source_rows"]):
        B.need(F.equal({key: row[key] for key in expected}, expected),
               "Every selected original source, import, entry kind and audit order")
        projected = source_projection(row)
        review = row["source_review"] if "source_review" in row else row["review"]
        B.need(review["status"] in ("CLOSED_DISTINCT_SOURCE_API_NATIVE_PENDING",
                                    "CLOSED_DISTINCT_SOURCE_PEER_NATIVE_PENDING",
                                    "CLOSED_SOURCE_API_ONLY_NATIVE_PENDING"),
               "Source review is not original native success")
        for container in (row, review):
            for key in ("native_entries_at_preparation", "original_native_entries"):
                if key in container:
                    P.required_zero(container, (key,), "No preparation source entry")
        if "selected_source" in review:
            B.need(F.equal(B.content_pin(review["selected_source"]), B.content_pin(row["source"])),
                   "Source peer selects the exact original version")
        rows.append(projected)
    provider = value["provider_policy"]
    schema = dependency["schema"]
    if schema == "FFBA_RAW6_FOUR_ORIGINAL_CONTINUATIONS_AND_FRESH_JOINT_SELECTION_V1":
        retained, required, unused = (dependency[k] for k in
            ("copied_providers", "required_copied_providers", "retained_unused"))
        P.required_zero(dependency, ("native_actions", "source_entries_in_this_preparation"),
                        "Original source-only preparation")
        catalog = dependency["provider_catalog"]
    elif schema == "FFBA_EXACT_FIVE_FRESH_SOURCE_SELECTION_V1":
        retained, required, unused = (dependency[k] for k in
            ("copied_provider_count", "required_copied_provider_count", "retained_unused_provider_count"))
        P.required_zero(dependency, ("native_actions", "refs"), "Original inactive source preparation")
        catalog = dependency["provider_catalog"]
    elif schema == "FFBA_C9_PREIMAGE_RIGHT_JOINT_RAW_SIX_SOURCE_SELECTION_V1":
        context = dependency["copy_only_context"]
        retained, required, unused = (context[k] for k in ("copied", "required_copied_union", "retained_unused"))
        P.required_zero(dependency["actions"], ("activation", "binary_acquisitions", "native",
                        "original_endpoint_calls", "refs", "source_entries"), "No original execution")
        B.need(context["source_object_tuples_unchanged"] is True, "Original copied tuple scope")
        catalog = dependency["provider_catalog"]
    elif schema == "P196_PHASE48_C9_C14_FIVE_RAW_SOURCE_SELECTION_V1":
        retained, required, unused = (provider["total_initial_providers"],
                                     dependency["required_provider_union_count"],
                                     dependency["retained_unused_provider_count"])
        P.required_zero(dependency["execution"], ("accepted_replays", "native_entries", "ref_mutations"),
                        "Inactive original phase48 source selection")
        catalog = dependency["copied_providers"]
    else:
        B.need(schema == "FFBA_C9_ACTUAL_FC758_PHASE49_TWO_SOURCE_SELECTION_V1",
               "Only the five exact local FFBA selection schemas")
        retained, required, unused = (dependency[k] for k in
            ("copied_provider_count", "required_copied_provider_union", "retained_unused"))
        P.required_zero(dependency, ("accepted_source_replays", "binary_payload_acquisitions",
                        "native_entries_by_preparation", "original_log_endpoint_calls", "ref_actions"),
                        "No preparation replay, source entry or artifact request")
        catalog = dependency["provider_catalog"]
    B.need(all(type(n) is int and n >= 0 for n in (retained, required, unused))
           and retained == required + unused == provider["total_initial_providers"]
           and required == provider["required_provider_count"]
           and unused == provider["retained_context_only_count"]
           and F.equal(B.content_pin(catalog), B.content_pin(value["provider_catalog"]))
           and F.equal(dependency[c["dependency_edges_key"]], selection["selected_target_dependencies"])
           and F.equal(dependency["audit_vector"], selection["inline_audit_vector"]),
           "Whole original source graph, copied-provider domain and audit vector")
    declared = selection["source_order"]
    B.need(type(declared) is list and len(declared) == len(rows), "Complete manifest source order")
    if all(type(row) is dict and set(row) == {"bytes", "git_blob", "sha256"} for row in declared):
        B.need(F.equal(declared, [row["source"] for row in rows]), "Every original source pin has its named local row")
    else:
        B.need(F.equal([source_projection(row) for row in declared], rows),
               "Complete original named-source correspondence")
    return rows



def verify_continuation(value, selected):
    policy = value["zero_entry_continuation_policy"]
    schema = policy["schema"]
    mixed = schema == "FFBA_RAW6_FOUR_ZERO_ENTRY_AND_FRESH_JOINT_FIRST_COMPILATION_POLICY_V1"
    B.need(mixed or schema == "FFBA_ORIGINAL_FC758_AND_FRESH_PHASE49_ACTUAL_FIRST_ENTRY_POLICY_V1",
           "Only the two exact historical first-entry proposals")
    continued, fresh = ([1, 2, 3, 4], [5]) if mixed else ([1], [2])
    B.need(policy["recursive_continuation"] is False and policy["old_run_retry"] is False
           and type(policy["maximum_continuation_claims_per_source"]) is int
           and policy["maximum_continuation_claims_per_source"] == 1
           and policy["continued_target_indices"] == continued
           and policy["fresh_target_indices"] == fresh
           and policy["copied_providers"] == value["provider_policy"]["total_initial_providers"],
           "Exact finite historical continuation and fresh-source partition")
    P.required_zero(policy, ("accepted_provider_compiles", "accepted_provider_replays",
                            "old_global_file_overwrites"), "No accepted replay or original authority overwrite")
    contracts = policy["source_contracts"]
    B.need(type(contracts) is list and len(contracts) == len(continued),
           "Complete exact historical continuation contracts")
    for contract, index in zip(contracts, continued):
        source = selected[index - 1]
        B.need(type(contract["current_target_index"]) is int and contract["current_target_index"] == index
               and contract["module"] == source["module"]
               and F.equal(contract["source"], source["source"])
               and F.equal(contract["imports"], source["imports"])
               and F.equal(contract["ordered_audits"], source["ordered_audits"])
               and type(contract["maximum_total_source_native_entries"]) is int
               and contract["maximum_total_source_native_entries"] == 1
               and contract["recursive_continuation"] is False,
               "Exact original source contract does not grant another compiler entry")
        P.required_zero(contract, ("original_native_entries",), "Recorded original zero-entry scope")
        original = contract["original_summary_row"]
        B.need(original["module"] == source["module"]
               and F.equal(original["source"], source["source"])
               and original["status"] == ("UNENTERED_INFRASTRUCTURE_STOP" if mixed else "UNENTERED_BLOCKED")
               and original["original_entry"] is None and original["verification_status"] is None
               and type(original["invocations"]) is int and original["invocations"] == 0
               and original["expected_imported_axiom_reports"] == len(source["ordered_audits"])
               and original["expected_public_theorem_audits"] == len(source["ordered_audits"]),
               "Pre-entry infrastructure or dependency stop is not a mathematical rejection or PASS")
        for key in ("original_binding_commit", "original_binding_parent"):
            B.need(type(contract[key]) is str and B.digest(contract[key], 40), "Typed original authority commit")
        pin = B.content_pin(contract["original_binding_identity"])
        source_pin = B.content_pin(source["source"])
        B.need(B.safe_path(contract["original_global_path"])
               and contract["original_global_path"].endswith("/" + source_pin["git_blob"] + ".json")
               and B.safe_path(contract["proposed_once_only_continuation_path"])
               and contract["proposed_once_only_continuation_path"].endswith("/" + source_pin["git_blob"] + ".json")
               and contract["proposed_once_only_continuation_path"] != contract["original_global_path"],
               "Historical proposed path is separate from immutable original authority")
        request = contract["original_admission_entry"]["request"]
        B.need(F.equal(B.content_pin(request["content_identity"]), pin)
               and request["path"] == contract["original_global_path"]
               and request["sha_argument_supplied"] is False
               and request["repository_full_name"] == "taco-jpg/p196-algorithm"
               and contract["original_admission_entry"]["source_git_blob"] == source_pin["git_blob"],
               "Exact original create-only binding metadata")
        current_plan = contract["current_dependency_plan"]
        B.need(type(current_plan) is list
               and [row["module"] for row in current_plan] == source["imports"],
               "Complete current-plan import domain in the original proposal")
        for parent in current_plan:
            B.need(parent["kind"] == "COPIED_EXACT_PROVIDER", "Only exact copied original parents")
            B.content_pin(parent["source"])
            B.content_pin(parent["object"])
        if mixed:
            B.need(F.equal(current_plan, contract["original_dependency_plan"]),
                   "The four original zero-entry source dependencies remain literal")
        else:
            raw = contract["original_binding_full_utf8"].encode("utf-8")
            B.need(F.equal(B.identity(raw), pin), "Whole original authority byte inverse")
            original_binding = F.strict(raw)
            B.need(original_binding["schema"] == policy["original_binding_schema"]
                   and original_binding["module"] == source["module"]
                   and F.equal(original_binding["source"], source["source"])
                   and F.equal(original_binding["ordered_audits"], source["ordered_audits"])
                   and F.equal(original_binding["direct_project_dependency_plan"], contract["original_dependency_plan"])
                   and original_binding["global_entry_path"] == contract["original_global_path"],
                   "Original authority stays literal beneath the later parent overlay")
            outcome = contract["Root_adoption_outcome"]
            B.need(outcome["status"] == "UNENTERED_BLOCKED" and outcome["original_entry_present"] is False
                   and type(outcome["invocations"]) is int and outcome["invocations"] == 0
                   and outcome["module"] == source["module"] and F.equal(outcome["source"], source["source"]),
                   "The original blocked status is not new authority")
            overlays = policy["copied_parent_overlays"]
            B.need(type(overlays) is list and len(overlays) == len(current_plan)
                   and [x["module"] for x in overlays] == source["imports"],
                   "Exact three copied historical parent replacements")
            for parent, overlay in zip(current_plan, overlays):
                B.need(F.equal(parent["source"], overlay["repaired_source"])
                       and F.equal(parent["object"], overlay["original_object"])
                       and overlay["exact_public_contracts_unchanged"] is True,
                       "Named source/object parent overlay without current acceptance")
    if mixed:
        new = policy["fresh_source_contract"]
        source = selected[4]
        B.need(new["current_target_index"] == 5 and new["module"] == source["module"]
               and F.equal(new["source"], source["source"])
               and F.equal(new["imports"], source["imports"])
               and F.equal(new["ordered_audits"], source["ordered_audits"]),
               "The fresh fifth source remains separate from four historical continuations")



def verify_ffba(value, binding, dependencies):
    expected = binding["constraints"]
    B.need(value["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
           and value["repository"] == "taco-jpg/p196-algorithm"
           and value["status"] == binding["recorded_status"],
           "The exact original prepared or frozen status is not a success or present grant")
    B.need(F.equal(value["limits"], {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
           and F.equal(value["allowed_axioms"], ["propext", "Classical.choice", "Quot.sound"])
           and F.equal(value["checker"], {"commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
                                          "repository": "https://github.com/leanprover/lean4checker",
                                          "tag": "v4.19.0"})
           and value["runtime"]["version"] == "4.19.0", "Original compiler, checker, axiom and resource guards")
    P.required_zero(value, ("repository_api_mutations",), "No repository mutation")
    P.required_zero(value["preparation"], ("artifact_payload_acquisitions", "controller_native_executions",
        "original_job_log_endpoint_calls", "repository_ref_mutations", "source_entries"),
        "Original preparation is not execution or present authority")
    if "native_entries_at_current_preparation" in value["preparation"]:
        P.required_zero(value["preparation"], ("native_entries_at_current_preparation",),
                        "No additional preparation entry")
    provider = value["provider_policy"]
    P.required_zero(provider, ("accepted_source_compiles", "accepted_source_replays"),
                    "Copied providers gain no compile or replay")
    B.need(F.equal({key: child for key, child in provider.items()
                   if child is None or type(child) in (str, bool, int, float)},
                  expected["provider_scalars"]), "Every original copied-provider qualification")
    route = value["read_only_route"]
    B.need(route["API_methods"] == "GET_ONLY" and route["standard_token_only"] is True
           and type(route["request_hard_cap"]) is int and route["request_hard_cap"] == 750
           and type(route["entry_request_reserve"]) is int and route["entry_request_reserve"] == 150
           and F.equal(route["permissions"], {"actions": "read", "contents": "read", "issues": "read"}),
           "Historical request restrictions stay literal and are never invoked")
    P.required_zero(route, ("runner_repository_mutations",), "No historical runner mutation")
    selection = value["source_selection"]
    P.required_zero(selection, ("native_entries_at_preparation",), "No preparation compiler entry")
    count = selection["source_count"]
    B.need(type(count) is int and count == expected["source_count"] and count in (2, 5, 6),
           "Only the exact two, five or six selected original sources")
    selected = verify_ffba_dependency(value, dependencies["selection"], binding)
    B.need(type(selected) is list and len(selected) == count
           and all(type(row["target_index"]) is int for row in selected)
           and [row["target_index"] for row in selected] == list(range(1, count + 1))
           and len({row["module"] for row in selected}) == count
           and F.equal([source_projection(row) for row in selected], expected["source_order"]),
           "Complete exact original source, index, import and audit order")
    audits = [len(row["ordered_audits"]) for row in selected]
    B.need(F.equal(selection["inline_audit_vector"], audits)
           and F.equal(selection["imported_audit_vector"], audits), "Every named planned audit")
    for row in selected:
        B.need(B.module(row["module"]) and B.strings(row["imports"])
               and B.strings(row["ordered_audits"]) and row["ordered_audits"]
               and len(set(row["ordered_audits"])) == len(row["ordered_audits"]),
               "Original source/import/audit metadata")
        B.content_pin(row["source"])
        if row.get("predecessor") is not None:
            B.content_pin(row["predecessor"])
    edges = selection["selected_target_dependencies"]
    B.need(type(edges) is list, "Explicit planned source dependency list")
    for edge in edges:
        B.need(type(edge) is dict and set(edge) ==
               {"consumer_target", "module", "provider_target", "required_status", "source"}
               and type(edge["provider_target"]) is int and type(edge["consumer_target"]) is int
               and 1 <= edge["provider_target"] < edge["consumer_target"] <= count,
               "Strict forward selected-source dependency")
        parent, child = selected[edge["provider_target"] - 1], selected[edge["consumer_target"] - 1]
        B.need(edge["module"] == parent["module"] and edge["module"] in child["imports"]
               and F.equal(edge["source"], parent["source"])
               and edge["required_status"] == "REQUIRE_FULL_PASS",
               "A required parent PASS is not an observed PASS")
    B.need(type(provider["total_initial_providers"]) is int
           and type(provider["full_union_after_all_selected_PASS"]) is int
           and provider["full_union_after_all_selected_PASS"] == provider["total_initial_providers"] + count,
           "Conditional future union count remains conditional")
    has_policy = "zero_entry_continuation_policy" in value
    B.need(has_policy is expected["continuation"], "Exact historical continuation domain")
    if has_policy:
        verify_continuation(value, selected)
    embedded = embedded_text_bindings(value)
    return {"historical_planned_sources": count, "historical_planned_ordered_axioms": sum(audits),
            "historical_manifest_status": value["status"], "historical_continuation_proposal": has_policy,
            "historical_source_identities": [B.content_pin(row["source"]) for row in selected],
            "current_continuation_authority": False, "complete_embedded_text_inverses": embedded}



def verify_guard_binding(value, binding, dependencies):
    cache = dependencies["cache"]
    B.need(cache["schema"] == "P196_ORIGINAL_GUARD36_FRESH_CACHE_V1"
           and B.content_pin(value["guard36_consumption_snapshot"]["cache"])["git_blob"]
               == binding["constraints"]["cache"], "Exact retained original Guard36 cache")
    for key in ("adopted_guard36_helper", "adopted_guard36_descriptor"):
        B.content_pin(value[key])
    snapshot = value["guard36_consumption_snapshot"]
    B.need(set(snapshot) == {"adoption", "custody", "inventory", "batch", "cache",
                             "observation", "observer_peer", "runtime"}, "Complete original consumption metadata")
    for pin in snapshot.values():
        B.content_pin(pin)
    retained = value["adopted_guard36_retention"]
    fresh = cache["verified_new_guard_objects"]
    B.need(type(retained) is list and len(retained) == 1 and len(fresh) == 1
           and retained[0]["path"] == "saved_guard36/CarrySwitchOriginalFirstReserveLoss.olean"
           and fresh[0]["module"] == "P196.CarrySwitchOriginalFirstReserveLoss"
           and F.equal(B.content_pin(retained[0]["pin"]), B.content_pin(fresh[0]["fresh"]["object"])),
           "The retained original object joins its exact recorded fresh row")
    return {"original_retained_object_records": 1, "original_consumption_metadata_only": True,
            "original_object_bytes_read": False, "original_adoption_revalidated": False}


def verify_odd_pulse(value, binding):
    B.need(F.equal(value, binding["constraints"]["complete"]), "Exact small original scoped receipt")
    B.need(value["lean"] == value["officialLean4checker"] == "4.19.0"
           and value["compileOrder"] == [row["module"] for row in value["sources"]]
           and all(B.digest(row["gitBlob"], 40) for row in value["sources"])
           and B.digest(value["verification"]["receipt"], 40)
           and value["verification"]["axioms"] == ["propext", "Quot.sound"]
           and len(value["verification"]["endpoints"]) == 6, "Original six conditional endpoint claims")
    return {"original_recorded_verification_claims": value["verification"],
            "original_conditional_scope": value["scope"],
            "original_receipt_body_revalidated": False, "original_source_bodies_revalidated": False,
            "current_theorem_or_object_credit": 0}


def verify_metadata(value, binding, dependencies, raws):
    compare_record(value, binding)
    kind = binding["kind"]
    if kind == "guard-control":
        metadata = verify_guard_control(value, binding, dependencies)
    elif kind == "guard-cache":
        metadata = verify_guard_cache(value, binding, dependencies)
    elif kind == "guard-inverse":
        metadata = verify_inverse(value, binding, dependencies, raws)
    elif kind == "native-provider-metadata":
        metadata = verify_native_provider(value, binding)
    elif kind == "ffba-control":
        metadata = verify_ffba(value, binding, dependencies)
    elif kind == "guard36-binding":
        metadata = verify_guard_binding(value, binding, dependencies)
    else:
        B.need(kind == "odd-pulse-receipt", "No unknown selected historical kind")
        metadata = verify_odd_pulse(value, binding)
    return {**metadata, "complete_nested_identity_fields": binding["metadata_census"]["complete_identities"],
            "historical_status_fields": B.status_fields(value), "historical_fields_only": True,
            "current_compilation_claimed": False, "current_official_replay_credit": 0,
            "native_invocations": 0, "native_acceptance": False, "proof_promotion": False,
            "runtime_authority_granted": False, "source_or_object_execution": False,
            "external_payloads_rehashed": False, "current_origin_profile_admitted": False}



def inspect(name, value, rows, *, root, validator_role=None):
    role = name if validator_role is None else validator_role
    selected_role = type(role) is str and role in ROLE_BODIES
    selected_path = type(name) is str and name in {row["canonical_path"] for row in EXPECTED.values()}
    exclusive = (type(value) is dict and type(value.get("schema")) is str
                 and value["schema"] in EXCLUSIVE_SCHEMAS)
    if not selected_role and not selected_path and not exclusive:
        return None
    scope = "exact fixed210 historical bytes, original roles, local links and data inverses; no current native authority"
    try:
        B.need(B.safe_path(role) and role in ROLE_BODIES, "An exact original manifest role is mandatory")
        table = bindings()
        binding = table[ROLE_BODIES[role]]
        B.need(name in (role, binding["canonical_path"]), "Exact original or selected current path")
        parsed, raw = load_object(root, name, binding["identity"])
        B.need(F.equal(parsed, value), "Typed parsed value differs from whole original bytes")
        dependencies, dependency_raws, receipts = local_dependencies(root, name, role, binding, table, parsed)
        metadata = verify_metadata(parsed, binding, dependencies, dependency_raws)
        current = name == binding["canonical_path"]
        observed = B.identity(raw)
        rows.append({"manifest": name, "declared_path": role, "resolved_path": name,
                     "role": "fixed210-original-manifest-byte-custody", "status": "verified",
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
                "note": "Frozen source selections, original copied-provider scopes and complete data inverses are "
                        "historical records. Original source-view validation does not authenticate a current path. "
                        "No original success, current compiler result, official replay, continuation or origin-profile "
                        "authority follows from this inspection."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False, "native_acceptance": False,
                "current_official_replay_credit": 0, "runtime_authority_granted": False,
                "current_origin_profile_admitted": False}


# The complete fixed210 inspector above remains literal.
_fixed210_inspect = inspect


def inspect(name, value, rows, *, root, validator_role=None):
    result = _fixed210_inspect(name, value, rows, root=root, validator_role=validator_role)
    if result is not None:
        return result
    import audit_fixed132_manifests as extension
    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)
