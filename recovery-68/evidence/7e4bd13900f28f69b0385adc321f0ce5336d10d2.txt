"""Exact fixed179 original manifests, inverse envelopes and local selections.

Every admitted byte is selected explicitly. Original pending, partial, copied
and prepared scopes remain historical; this adapter grants no current authority.
"""
import copy
import json
from pathlib import Path
import audit_fixed_original_manifests as B
import audit_fixed99_ffba_manifests as F
import audit_fixed176_manifests as A
import audit_fixed210_manifests as G
import audit_fixed127_manifests as Q

DATA_FILE = "fixed179_manifest_bindings.json"
DATA_PIN = json.loads("{\"bytes\":486440,\"sha256\":\"8e495884724d3c1f411b0253f93b7f6b407677ab29583e67a47dbd47b052d2e5\",\"git_blob\":\"851e14017299e6ffacfd5a0ad8842f069bdb6699\"}")
DEPENDENCIES = json.loads("{\"audit_fixed_original_manifests.py\":{\"bytes\":31784,\"sha256\":\"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1\",\"git_blob\":\"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7\"},\"audit_fixed99_ffba_manifests.py\":{\"bytes\":42137,\"sha256\":\"121f42d66f284091c404b30982cfcf1a1733fa4bcb683a21069d0513675134bd\",\"git_blob\":\"00d6420b6fc98e18432d55119f73ce764c6273c9\"},\"audit_fixed177_manifests.py\":{\"bytes\":41697,\"sha256\":\"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20\",\"git_blob\":\"61a1ffbab46a347ff6e045416a5759c15de1e17e\"},\"audit_fixed176_manifests.py\":{\"bytes\":72129,\"sha256\":\"b86bbb2b44740e4e1ca0f06a6f420997ff6f528bd97ea5d03358c377ea3aa24a\",\"git_blob\":\"9fb2b80c39ca015240b746fb02e3ce70eade1b7e\"},\"audit_fixed210_manifests.py\":{\"bytes\":100067,\"sha256\":\"bd3d2c2cd810862824ed967c3b7307a3112313efa4b53aca420a59776c08a607\",\"git_blob\":\"89dc20c1d2fc2cef6fd75b6c5111730c4278b69a\"},\"audit_fixed_interval_manifests.py\":{\"bytes\":106205,\"sha256\":\"6dece2ded14a292f358de445c46c69d21028f7f846109a720c329c26c5fe20f3\",\"git_blob\":\"c3e41c58c57ec13cbf34a8979dd3a44bde50443d\"},\"fixed_interval_manifest_bindings.json\":{\"bytes\":540582,\"sha256\":\"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273\",\"git_blob\":\"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6\"},\"audit_fixed127_manifests.py\":{\"bytes\":55672,\"sha256\":\"05a3240b07e03506da84c182a98dd48854f8077858e48b24a78719a11e96063a\",\"git_blob\":\"94a2ee13cc1dcac8ca3dd997d50b4d185aa9e74d\"},\"fixed127_manifest_bindings.json\":{\"bytes\":139913,\"sha256\":\"886234480064ed5f5e700d942511705a38ea23f78bdbc2e529fff9043d6d7528\",\"git_blob\":\"66d4b5ba368f5dd04d869d1ff9d5ed1314e28e29\"}}")
EXPECTED = json.loads("{\"afdcca7d7b22dcbd806847b3d692d92b5e9e67ae\":{\"identity\":{\"bytes\":7545,\"sha256\":\"5e7ffb8d8c84a50f8aa9d37edfecac506a6e9e1f2cdfd50a3b66a4aa13b3e225\",\"git_blob\":\"afdcca7d7b22dcbd806847b3d692d92b5e9e67ae\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger154-literal-parts-manifest--afdcca7d7b22.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp314/ledger154LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"2bc075707ac46d84ec96437998721404928b330b\":{\"identity\":{\"bytes\":1009869,\"sha256\":\"ef61a7eab05c2676ef38c4e60f4c3d49e23aa37154c734ca73024765e59ef4eb\",\"git_blob\":\"2bc075707ac46d84ec96437998721404928b330b\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-eighteen-manifest--2bc075707ac4.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp315/Native156RootEighteenManifest.json\"],\"schema\":\"p196.native156.eighteen.current-accepted-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"0946c0916e9135e54cf6cc318cae213d31d8c040\":{\"identity\":{\"bytes\":8138,\"sha256\":\"dcfbf93c48990a2ae44b8afe9f8a200f94cd4225780207ba8ecc04016ef04e6b\",\"git_blob\":\"0946c0916e9135e54cf6cc318cae213d31d8c040\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger155-literal-parts-manifest--0946c0916e91.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp317/ledger155LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"83cb0dc4cf5065234695291550086fd06b58f208\":{\"identity\":{\"bytes\":1019831,\"sha256\":\"1337ce1d43c2ebf1873cd07bf8b110c29f5e3713dc2126d20b335d527ab2f435\",\"git_blob\":\"83cb0dc4cf5065234695291550086fd06b58f208\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-genuine-sixth-manifest--83cb0dc4cf50.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp318/Native157GenuineSixthManifest.json\"],\"schema\":\"p196.construction.h18-genuine-sixth-accepted154-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"b73f339585c30304c78be3756105f9d9c42b3663\":{\"identity\":{\"bytes\":8725,\"sha256\":\"fe696781996330a8a08139c2e5e218ccedacc4116cd9d6cf5d5eee618a1f252d\",\"git_blob\":\"b73f339585c30304c78be3756105f9d9c42b3663\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/custody-records/ledger156-literal-parts-manifest--b73f339585c3.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp320/ledger156LiteralPartsManifest.json\"],\"schema\":\"p196.exact-large-json-literal-parts.v1\",\"recorded_status\":\"ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED\",\"kind\":\"literal-parts-metadata\"},\"54439fbfdbc2fbadf3d4a02c343e53662f6bb24d\":{\"identity\":{\"bytes\":1004033,\"sha256\":\"9af9dcc59969a8912352a39737cf70fe4ee82ab5f4f5119f1809e3b81c1b8415\",\"git_blob\":\"54439fbfdbc2fbadf3d4a02c343e53662f6bb24d\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-orbit-high-current-manifest--54439fbfdbc2.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp321/Native157OrbitHighCurrentManifest.json\"],\"schema\":\"p196.native157.orbit-current-provider-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"4bf4b3433199ae6a99a3c7b6e44ea7ebf631e2b5\":{\"identity\":{\"bytes\":1019708,\"sha256\":\"070742293fec42ef518edb46dc0c7dfae0f2d7ba5d4a9e928f37f448d0f1d61c\",\"git_blob\":\"4bf4b3433199ae6a99a3c7b6e44ea7ebf631e2b5\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-nongrowing-manifest--4bf4b3433199.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp321/Native157RootNongrowingManifest.json\"],\"schema\":\"p196.native157.root-nongrowing-provider-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"79cafcbf67e2d1422287dbfd1610a7defe8a0de4\":{\"identity\":{\"bytes\":1039474,\"sha256\":\"808f923f8ea0907b478a351e8c7caf269e02539522341e7c13aa6d51e305483c\",\"git_blob\":\"79cafcbf67e2d1422287dbfd1610a7defe8a0de4\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-orbit-low-nine-manifest--79cafcbf67e2.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp322/Native158OrbitLowNineManifest.json\"],\"schema\":\"p196.orbit.lower-sixth-ng.accepted156-provider-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"56b8d16ec3635fa973a9d9a97a24a9e3bd0a533e\":{\"identity\":{\"bytes\":68367,\"sha256\":\"4b4b790e9d39974fc169974e24b0e2700d870db141851ecbff39b52abe417f68\",\"git_blob\":\"56b8d16ec3635fa973a9d9a97a24a9e3bd0a533e\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--56b8d16ec363.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native4/MANIFEST.json\",\"research/checkpoints/494839-finite196-native4/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE4_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"70fce959c5c6bbfce7320c9aea283cbf08a2f944\":{\"identity\":{\"bytes\":68664,\"sha256\":\"f53162906eea96abe68fdd1c0829667ab9920c7479d85dc4553a1527f7b79787\",\"git_blob\":\"70fce959c5c6bbfce7320c9aea283cbf08a2f944\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--70fce959c5c6.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native5/MANIFEST.json\",\"research/checkpoints/494839-finite196-native5/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE5_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"40c628078fab4f6c23e7fcc0299bb353fb91d59b\":{\"identity\":{\"bytes\":83892,\"sha256\":\"be22b908b7d1259a6dfbfa3208018f85e8b3b147b2147b3f87a983cf022290cd\",\"git_blob\":\"40c628078fab4f6c23e7fcc0299bb353fb91d59b\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--40c628078fab.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native6/MANIFEST.json\",\"research/checkpoints/494839-finite196-native6/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE6_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"e505f5bdaeb38823c27621541a9ef2acce6f70c3\":{\"identity\":{\"bytes\":334414,\"sha256\":\"e76c7c0fec1d6d07768cc062c3f7b4cdb153238bcb3b01a6d08f2dbfede48df2\",\"git_blob\":\"e505f5bdaeb38823c27621541a9ef2acce6f70c3\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--e505f5bdaeb3.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native7/MANIFEST_INVERSE.json\"],\"schema\":\"P196_FINITE196_NATIVE7_MANIFEST_COMPLETE_INVERSE_V1\",\"recorded_status\":\"WHOLE_FORWARD_AND_REVERSE_EXACT\",\"kind\":\"finite196-inverse\"},\"c23b66f15fa463352146d3037fba0bd6d3a8f339\":{\"identity\":{\"bytes\":73161,\"sha256\":\"a1398e06da96be62f94a3d73150b5e38ceb4fa9e0249f2cfac94447b5124611f\",\"git_blob\":\"c23b66f15fa463352146d3037fba0bd6d3a8f339\"},\"canonical_path\":\"research/orbit196/certificates/finite-profile-certificates/control-records/manifest--c23b66f15fa4.json\",\"original_roles\":[\"research/checkpoints/494839-finite196-native7/MANIFEST.json\",\"research/checkpoints/494839-finite196-native7/original/raw/MANIFEST.json\"],\"schema\":\"P196_FINITE196_NATIVE7_MANIFEST_V1\",\"recorded_status\":\"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW\",\"kind\":\"finite196-control\"},\"24f12a6378c10579844c4dfcb3ad70fa32647773\":{\"identity\":{\"bytes\":163580,\"sha256\":\"0c1a6716678fdc2e55e21f6554c956ce722f9a56d11164eb2f3faef0a7a345d6\",\"git_blob\":\"24f12a6378c10579844c4dfcb3ad70fa32647773\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--24f12a6378c1.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair01/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"a936ba699c36115ed59b2ab08dccf5c6f08b63de\":{\"identity\":{\"bytes\":162786,\"sha256\":\"e0f07b31d930a8353e4ef9d78beacd3fa25cbba7c78409d20505c38b18dcfd5b\",\"git_blob\":\"a936ba699c36115ed59b2ab08dccf5c6f08b63de\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--a936ba699c36.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair01/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL_AND_FREEZE\",\"kind\":\"ffba-control\"},\"d751dc28be69df2bc094bf357cd0594343aee1ae\":{\"identity\":{\"bytes\":167630,\"sha256\":\"48255c05766170fb5f26d0436a660118563ab31171a2f64960173047866cf9e8\",\"git_blob\":\"d751dc28be69df2bc094bf357cd0594343aee1ae\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--d751dc28be69.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair02/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"87f5399ae18de24a806e98899cf9f6b9b09959ac\":{\"identity\":{\"bytes\":166836,\"sha256\":\"a3f1ecae05afcdb188379b7f4de334b7ba246ccb9f0af6472ceac55b451c3fdc\",\"git_blob\":\"87f5399ae18de24a806e98899cf9f6b9b09959ac\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--87f5399ae18d.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair02/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL_AND_FREEZE\",\"kind\":\"ffba-control\"},\"f193bf5cbe8eb3f9063ba5d7dd6667d2467e4331\":{\"identity\":{\"bytes\":160712,\"sha256\":\"327394603fbeba5569caf83e19f6638cbf58f1b62bb99bc9547bf86141b29063\",\"git_blob\":\"f193bf5cbe8eb3f9063ba5d7dd6667d2467e4331\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--f193bf5cbe8e.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"9e5eebdf507387db5b436730341456f894620b0d\":{\"identity\":{\"bytes\":159969,\"sha256\":\"21b7ca3bca4ee0df128e51e51d42bbe07d658225312b157846f0b5aa1f9f0b77\",\"git_blob\":\"9e5eebdf507387db5b436730341456f894620b0d\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--9e5eebdf5073.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL_AND_FREEZE\",\"kind\":\"ffba-control\"},\"6ee22605fa35c777dc150dcb2ce3a9fdc2cef82c\":{\"identity\":{\"bytes\":77756,\"sha256\":\"6f5e519d9dd1d5bc4a15f5dc2642169153841908c13bf30dc648b1e3beb48208\",\"git_blob\":\"6ee22605fa35c777dc150dcb2ce3a9fdc2cef82c\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--6ee22605fa35.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"29f2aeed5709a2cb8904c88bf1c9784d5c5c9e19\":{\"identity\":{\"bytes\":75755,\"sha256\":\"e3ce2b467384bfc70e254143adc05e28c5abda0f4e7e7a53f14183abd9c44934\",\"git_blob\":\"29f2aeed5709a2cb8904c88bf1c9784d5c5c9e19\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--29f2aeed5709.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"f93d2596d1b35de64a49806551cfb143de9ccbaf\":{\"identity\":{\"bytes\":90070,\"sha256\":\"91f4baec4d1abfa4233e2ada0d89d8a7f98e74ec17676ca6cbac333893d7b7f5\",\"git_blob\":\"f93d2596d1b35de64a49806551cfb143de9ccbaf\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--f93d2596d1b3.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-repair01-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"f9520391ae91c687dac8fe69e09e2cb255d42532\":{\"identity\":{\"bytes\":88813,\"sha256\":\"add0d9949bc9c2a5eb2ee731b7df3b22d659b1116c0b92e24289d822277dc2cf\",\"git_blob\":\"f9520391ae91c687dac8fe69e09e2cb255d42532\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--f9520391ae91.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-repair01-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"}}")
LOCAL = json.loads("{\"4772d6d000ab06aee9348118a097b652cc307b20\":{\"identity\":{\"bytes\":39526,\"sha256\":\"302eb0ded1c1daea43bb9f39d3760fc3273d273dee899363b8ed2533c743112a\",\"git_blob\":\"4772d6d000ab06aee9348118a097b652cc307b20\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--4772d6d000ab.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair01/SOURCE_SELECTION.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair02/SOURCE_SELECTION.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_C11_REPAIR_EC7B_ZERO_THREE_SOURCE_SELECTION_V1\",\"recorded_status\":\"SOURCE_ONLY_PREPARED_NO_ACTIVATION_OR_CURRENT_CLAIMS\"},\"0b8abac35729a4369e9672badaa9080ab88d82c4\":{\"identity\":{\"bytes\":27233,\"sha256\":\"eade769fce5ec84beeb5777285bc7ff4e0b291af885c1a41c284b43a823d18ae\",\"git_blob\":\"0b8abac35729a4369e9672badaa9080ab88d82c4\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--0b8abac35729.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-artifact-only/SOURCE_SELECTION.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-repair01-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_ORIGINAL_K7_C11_SIX357_SOURCE_SELECTION_V1\",\"recorded_status\":\"PREPARED_INACTIVE_ALL_SIX_DISTINCT_SOURCE_PEERS_CLOSED\"}}")
ROW_PINS = json.loads("{\"afdcca7d7b22dcbd806847b3d692d92b5e9e67ae\":{\"bytes\":4074,\"sha256\":\"b4104e745e44fab2558d38ede0d7aed92a4a852d2673098ff79e597150f29e1e\",\"git_blob\":\"0b6e7eb7fcfa50a3656f3d6b0195d75625312147\"},\"2bc075707ac46d84ec96437998721404928b330b\":{\"bytes\":4138,\"sha256\":\"733afd3f5e040be7af10804c4094bf88e3518fb58b40d7c94f1b8645ffa50498\",\"git_blob\":\"9decd8575b9c57cccb12d8edaa17ce73cd330c3b\"},\"0946c0916e9135e54cf6cc318cae213d31d8c040\":{\"bytes\":4266,\"sha256\":\"0ced7d082ac12c0d965933d870be231783b3b3e6ff4314610bd73a40f2927b71\",\"git_blob\":\"c49c51230978203ac17df45d4fd8d5fec9b4fc5a\"},\"83cb0dc4cf5065234695291550086fd06b58f208\":{\"bytes\":4423,\"sha256\":\"e11874714e5264d885c88d158377200a82d285a6104054b84650f401619aa27d\",\"git_blob\":\"3a7bc892a7f6331bccd8976d90713269e36310b4\"},\"b73f339585c30304c78be3756105f9d9c42b3663\":{\"bytes\":4458,\"sha256\":\"cdcfab4e0752fb8f190c8a9387bdf048df578c83cf0db472acaa6434e54ba00d\",\"git_blob\":\"b075a93800b38eb51ded7e42aff04673cb52d2f9\"},\"54439fbfdbc2fbadf3d4a02c343e53662f6bb24d\":{\"bytes\":3590,\"sha256\":\"eeb7f47c3189a9adb037cfed858631221a6c613274562a844d3fa49903de13fc\",\"git_blob\":\"91a129700e8e2fc5e94058d2fd4d52b7d9a04b7f\"},\"4bf4b3433199ae6a99a3c7b6e44ea7ebf631e2b5\":{\"bytes\":4406,\"sha256\":\"6988605c4cd8b43733fc6be57438dc61810ce2d8ed7e34183d47af184e13651b\",\"git_blob\":\"bcf359be12a8a9a11e338b234c0a7efb647f5402\"},\"79cafcbf67e2d1422287dbfd1610a7defe8a0de4\":{\"bytes\":5201,\"sha256\":\"9a35520499e775c74192f7812e03130068979118d32f461bf8577a6de2030594\",\"git_blob\":\"924eaee28c891aed57e7c4c0478f91fb12538804\"},\"56b8d16ec3635fa973a9d9a97a24a9e3bd0a533e\":{\"bytes\":5341,\"sha256\":\"cfd3be042d43504dc8f8cb0f34b9525bec4c903e92815f3957acb341842f958d\",\"git_blob\":\"467f32a6b93c2feb62caaca42140ba494850a572\"},\"70fce959c5c6bbfce7320c9aea283cbf08a2f944\":{\"bytes\":5147,\"sha256\":\"89d7a30fd802bd5db796c6f67012a322d2e615314ae4442b7b18cb07477eacf6\",\"git_blob\":\"241568ef687f3bf0ee3ee1c8697d427f7430ee28\"},\"40c628078fab4f6c23e7fcc0299bb353fb91d59b\":{\"bytes\":6060,\"sha256\":\"c82e265775337dd3ad08f120ee4fb6b0e0826191974b28cb202e65434d062885\",\"git_blob\":\"71bc8f8412b71594ff7827701479bd15ff78c1de\"},\"e505f5bdaeb38823c27621541a9ef2acce6f70c3\":{\"bytes\":172627,\"sha256\":\"df86a6257bbe99979cc3a4b39ce5c137b05f676efb41e804d8a331a54a8ffb1d\",\"git_blob\":\"e2a17df55a0ac20a5815f52986aacf4bc8dec898\"},\"c23b66f15fa463352146d3037fba0bd6d3a8f339\":{\"bytes\":5869,\"sha256\":\"9bc4b1d04e30574c8378f89e7e8559ac2d66423d906af869059d34ca07b7c643\",\"git_blob\":\"f9725fbb6f785f215f514eb9f8bbf0e33ce619e3\"},\"24f12a6378c10579844c4dfcb3ad70fa32647773\":{\"bytes\":17294,\"sha256\":\"05006edd5c2c1cd98a285d716efa1f01cb52eecf20168d679c02d78897d58f8a\",\"git_blob\":\"b94c8997f53b4e815e1e8ca81172122b29a54c5b\"},\"a936ba699c36115ed59b2ab08dccf5c6f08b63de\":{\"bytes\":17345,\"sha256\":\"81a049e3b0755480be3ed8a03d12b418ecf2d627f92b0b4cb0dc4c6cd3c6cf60\",\"git_blob\":\"e28e0a170b04760f3463c3ba05f30e17c3f33caa\"},\"d751dc28be69df2bc094bf357cd0594343aee1ae\":{\"bytes\":17295,\"sha256\":\"eb5622a56295b0e5d289d99c426cc55e02bbd309e0bb1be8ae3ecbdb5bd6f8e1\",\"git_blob\":\"f03253d41b82260fb7314d2773481e97e760ca6e\"},\"87f5399ae18de24a806e98899cf9f6b9b09959ac\":{\"bytes\":17346,\"sha256\":\"552f52456f3028084e590089f37b95b74aae93deb033b948007bc27ac22ad446\",\"git_blob\":\"9aa02090fc06437716815fdc5e137b80bd2466bd\"},\"f193bf5cbe8eb3f9063ba5d7dd6667d2467e4331\":{\"bytes\":17231,\"sha256\":\"9c09ba9f2bf9fcde2142b8bb4e490f5795fd6524b6aab52ec0d24ff17ffa487e\",\"git_blob\":\"993ed14452db56dea7332b8218f611efa3417c9e\"},\"9e5eebdf507387db5b436730341456f894620b0d\":{\"bytes\":17282,\"sha256\":\"ef18f90934c69c9635753a8ee931e6b5798ce5a44d172e4019a97fbaee0a3b15\",\"git_blob\":\"b35fd719fdd28745797929d5d844372d345d1702\"},\"6ee22605fa35c777dc150dcb2ce3a9fdc2cef82c\":{\"bytes\":15770,\"sha256\":\"c88c16043029c979eb41d934860a3599c421703066f5f7ac1dd571abac35ac58\",\"git_blob\":\"6a10e8465b3ce1592e0137ee30e90b7fb7bc115f\"},\"29f2aeed5709a2cb8904c88bf1c9784d5c5c9e19\":{\"bytes\":15878,\"sha256\":\"0d76ac81c199df8f94228ee6f2a8a4b7f601cd0fff4ebc55cf94c2e0b3dfe323\",\"git_blob\":\"af22a3a024a7f781a06290167165cb1049defb31\"},\"f93d2596d1b35de64a49806551cfb143de9ccbaf\":{\"bytes\":15950,\"sha256\":\"b505d528a9576677bbb2974d2f7b22524c6c449ebb5126453e726916fab92a38\",\"git_blob\":\"5857bf8fe8571de8413f81ba44c898c3c7fd9319\"},\"f9520391ae91c687dac8fe69e09e2cb255d42532\":{\"bytes\":16073,\"sha256\":\"9f0a318325569b51e32e169c439da59f55e70ca8a62d2c0a01f98d36075f814f\",\"git_blob\":\"4fc47ffb05a8d5490d1aa6c98a552dfcd9fc217a\"},\"4772d6d000ab06aee9348118a097b652cc307b20\":{\"bytes\":3933,\"sha256\":\"f2beff15b1117f9e5fce58ec57f5c442e30a4556c933238d7c01f962f7a404f7\",\"git_blob\":\"480846ce6e4e073442d0dfe511017f822f4b2f72\"},\"0b8abac35729a4369e9672badaa9080ab88d82c4\":{\"bytes\":3157,\"sha256\":\"0559cf55f0718ee78e1f0a7f2bc5ff4cf7df1d548686da25078d3d23183ed54b\",\"git_blob\":\"4ba2dafd73e30b5fa6c83d2b0a99299c9d9fa6e2\"}}")
NONAUTOMATIC = json.loads("[{\"identity\":{\"bytes\":2127,\"sha256\":\"7272a2f57751528ad62fa73311f7d4c952dc68703ee02889a5795d6b1bdb8786\",\"git_blob\":\"e89729cb7260ebfd6bb1a19be65652f54f93654f\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-source-selection--e89729cb7260.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp315/Native155SourceSelection.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":3373,\"sha256\":\"0f34889dc3949a19af82e96f822f2370cec50fc1f8fd714f73047bb36d0036da\",\"git_blob\":\"8d16ac3ae69185b17bddae1993cfa28e907d72fd\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-source-selection--8d16ac3ae691.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp317/Native156SourceSelection.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":9072,\"sha256\":\"2fb628202dc4532fd34331a31d4c4906214c43ed2b47c4c342939bc598c7f66c\",\"git_blob\":\"c0cfc377cb258594790e0a4a5237db4bab3dbac6\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-source-selection--c0cfc377cb25.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp321/Native157SourceSelection.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":2660,\"sha256\":\"5ec4c8598ca80be0e6f663d6b8c4ea6da82debf83ec65abfee9042b96baa11fc\",\"git_blob\":\"d3c321d38df8639471aa587be06d1c121f4731d5\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-source-selection--d3c321d38df8.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp322/Native158SourceSelection.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":39526,\"sha256\":\"302eb0ded1c1daea43bb9f39d3760fc3273d273dee899363b8ed2533c743112a\",\"git_blob\":\"4772d6d000ab06aee9348118a097b652cc307b20\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--4772d6d000ab.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair01/SOURCE_SELECTION.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only-repair02/SOURCE_SELECTION.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-c11-repair-ec7b-zero-three-source-artifact-only/SOURCE_SELECTION.json\"],\"automatic_manifest_admission\":false},{\"identity\":{\"bytes\":27233,\"sha256\":\"eade769fce5ec84beeb5777285bc7ff4e0b291af885c1a41c284b43a823d18ae\",\"git_blob\":\"0b8abac35729a4369e9672badaa9080ab88d82c4\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--0b8abac35729.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-artifact-only/SOURCE_SELECTION.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-repair01-artifact-only/SOURCE_SELECTION.json\"],\"automatic_manifest_admission\":false}]")
SELECTION = json.loads("{\"actual_commit\":\"7de505f2026e2bce9d058ddf993b22a24c21036a\",\"actual_tree\":\"c4303a65a51cc2d5df0249ca101892fd14a2acb2\",\"automatic_bodies\":23,\"automatic_original_roles\":27,\"new_automatic_bodies\":23,\"nonautomatic_selection_bodies\":6,\"nonautomatic_selection_roles\":9,\"new_selection_dependencies\":2,\"total_original_bodies\":29,\"total_original_roles\":36,\"aggregate_origin_profile_selected\":false}")

MAX_TABLE = 540582
MAX_BODY = 1425446
MAX_NODES = 200000
MAX_DEPTH = 64
ROLE_BODIES = {role: blob for blob, row in EXPECTED.items() for role in row["original_roles"]}
EXCLUSIVE_SCHEMAS = {row["schema"] for row in EXPECTED.values()
                     if row["kind"] not in ("literal-parts-metadata", "ffba-control")}
_BINDINGS = None
exact_pin = G.exact_pin
scalar_fields = G.scalar_fields
compare_record = Q.compare_record
load_object = Q.load_object
local_dependencies = Q.local_dependencies

def validate_table(document):
    B.need(type(document) is dict and set(document) ==
           {"schema", "selection", "manifests", "dependencies", "nonautomatic", "qualification"}
           and document["schema"] == "p196.fixed179.historical-manifest-bindings.v1"
           and F.equal(document["selection"], SELECTION),
           "Exact fixed179 selected table domain")
    B.need(type(document["manifests"]) is list and len(document["manifests"]) == 23
           and type(document["dependencies"]) is list and len(document["dependencies"]) == 2
           and F.equal(document["nonautomatic"], NONAUTOMATIC),
           "Twenty-three automatic bodies, two local dependencies and six nonautomatic selections")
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
    B.need(len(roles) == len(set(roles)) == 27 and len(paths) == len(set(paths)) == 23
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
        B.need(F.equal(B.identity(raw), DATA_PIN), "Whole fixed179 table identity")
        _BINDINGS = validate_table(F.strict(raw))
    return _BINDINGS



def claims(name, value, validator_role=None):
    role = name if validator_role is None else validator_role
    return ((type(role) is str and role in ROLE_BODIES)
            or (type(name) is str and name in {r["canonical_path"] for r in EXPECTED.values()})
            or (type(value) is dict and type(value.get("schema")) is str
                and value["schema"] in EXCLUSIVE_SCHEMAS))


def verify_literal_parts(value, binding):
    c, parts = binding["constraints"], value["parts"]
    B.need(set(value) == {"schema", "status", "whole", "parts", "qualification"}
           and value["schema"] == "p196.exact-large-json-literal-parts.v1"
           and value["status"] == "ALL_PARTS_PUBLIC_READBACK_AND_WHOLE_IDENTITY_VERIFIED"
           and F.equal(value["whole"], c["whole"]),
           "Exact original multipart fields; no missing CREATE/readback flag is invented")
    whole = B.content_pin(value["whole"])
    B.need(type(parts) is list and len(parts) == c["part_count"]
           and c["part_count"] in (13, 14, 15), "Only the three exact original part domains")
    reused = {row["index"]: row["reused_from"] for row in c["reused_parts"]}
    B.need(len(reused) == len(c["reused_parts"]), "Exact distinct original reuse indices")
    end_bytes, end_utf16 = 0, 0
    for index, part in enumerate(parts):
        fields = {"index", "start_utf16", "end_utf16", "start_bytes", "end_bytes", "pin"}
        if index in reused:
            fields.add("reused_from")
        B.need(type(part) is dict and set(part) == fields
               and all(type(part[k]) is int for k in
                       ("index", "start_utf16", "end_utf16", "start_bytes", "end_bytes"))
               and part["index"] == index
               and part["start_bytes"] == end_bytes and part["start_utf16"] == end_utf16
               and part["end_bytes"] > end_bytes and part["end_utf16"] > end_utf16,
               "Strict contiguous ordered byte and UTF16 intervals")
        if index in reused:
            source = part["reused_from"]
            B.need(type(source) is dict and set(source) == {"manifest", "index"}
                   and type(source["index"]) is int and source["index"] >= 0
                   and F.equal(source, reused[index]), "Exact original reused-part metadata")
            B.content_pin(source["manifest"])
        pin = B.content_pin(part["pin"])
        B.need(pin["bytes"] == part["end_bytes"] - part["start_bytes"],
               "Each part identity has its exact original interval length")
        end_bytes, end_utf16 = part["end_bytes"], part["end_utf16"]
    B.need(end_bytes == whole["bytes"] and end_utf16 == c["last_utf16"],
           "Complete original literal-part metadata coverage")
    return {"historical_literal_parts": len(parts), "historical_reused_parts": len(reused),
            "historical_whole_identity": whole,
            "original_transport_status": value["status"],
            "whole_create_or_direct_readback_inferred": False,
            "part_payloads_read_or_reassembled_here": False}


def verify_native_provider(value, binding, dependencies):
    c = binding["constraints"]
    B.need(F.equal(scalar_fields(value), c["scalar_scope"]),
           "All original zero, pending and historical scalar qualifications")
    providers, pending = value[c["providers_key"]], value[c["pending_key"]]
    B.need(type(providers) is list and len(providers) == c["provider_count"]
           and type(pending) is list and len(pending) == c["pending_count"],
           "Complete original accepted and pending provider domains")
    names, locator_counts, supplemental = set(), {}, []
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
            B.need(type(locators) is list and locators, "Every original locator is present")
            for index, locator in enumerate(locators):
                kind = G.verify_provider_locator(locator, row, side)
                locator_counts[kind] = locator_counts.get(kind, 0) + 1
                if "supplemental_identity_authority" in locator:
                    authority = locator["supplemental_identity_authority"]
                    B.need(type(authority) is dict and set(authority) ==
                           {"packet", "encoded_identity_field", "compressed_identity_field", "qualification"}
                           and authority["encoded_identity_field"] == "encoded"
                           and authority["compressed_identity_field"] == "compressed"
                           and type(authority["qualification"]) is str,
                           "The exact original supplemental packet fields remain metadata")
                    B.content_pin(authority["packet"])
                    supplemental.append({"module": row["module"], "side": side, "index": index,
                                         "authority": authority})
    B.need(F.equal(supplemental, c["supplemental_authorities"]),
           "No supplemental locator authority is dropped or invented")
    for key in ("provider_count", "accepted_provider_count"):
        if key in value:
            B.need(type(value[key]) is int and value[key] == len(providers),
                   "Strict original accepted-provider count")
    pending_names = set()
    for row in pending:
        B.need(type(row) is dict and B.module(row["module"]) and B.strings(row["imports"])
               and row["module"] not in names and row["module"] not in pending_names
               and row["object"] is None, "Pending sources have no inferred accepted object")
        pending_names.add(row["module"])
        B.content_pin(row["source"])
        for key in ("current_source_native_entries", "source_entries_at_frozen_preparation"):
            if key in row:
                B.need(type(row[key]) is int and row[key] == 0, "Original pending source has zero entries")
        if "all_original_gates_required" in row:
            B.need(row["all_original_gates_required"] is True, "Original pending gates remain required")
    if "external_pending_count" in value:
        B.need(type(value["external_pending_count"]) is int
               and value["external_pending_count"] == len(pending), "Exact pending count")
    B.need(("ordered_closure" in value) is c["flat_closure_present"]
           and ("ordered_complete_dependency_order" in value) is c["complete_order_present"],
           "Exact original closure representation")
    if c["flat_closure_present"]:
        order = value["ordered_closure"]
        B.need(B.strings(order) and len(order) == len(set(order))
               and set(order) == names, "The flat closure contains every accepted provider exactly once")
    if c["complete_order_present"]:
        order, future = value["ordered_complete_dependency_order"], c["prospective_targets"]
        B.need(B.strings(future) and all(B.module(x) for x in future)
               and len(future) == len(set(future)) and not (set(future) & (names | pending_names))
               and B.strings(order) and len(order) == len(set(order))
               and set(order) == names | pending_names | set(future),
               "Future targets and pending suppliers remain distinct from accepted metadata")
    packet = value.get("current_packet_sources", [])
    B.need(type(packet) is list and len(packet) == c["packet_source_count"],
           "Exact nonaccepted current-packet source domain")
    packet_names = set()
    for row in packet:
        B.need(type(row) is dict and set(row) == {"module", "source", "imports"}
               and B.module(row["module"]) and B.strings(row["imports"])
               and row["module"] not in names | pending_names | packet_names,
               "Packet-only source does not acquire an accepted object")
        B.content_pin(row["source"])
        packet_names.add(row["module"])
    closures = value.get("ordered_closures", [])
    B.need(type(closures) is list and len(closures) == c["closures_count"],
           "Exact original per-target closure domain")
    targets = set()
    for closure in closures:
        B.need(type(closure) is dict and set(closure) ==
               {"module", "accepted_modules", "pending_external_sources", "ordered_complete_dependency_order"}
               and B.module(closure["module"]) and closure["module"] not in names | pending_names | targets,
               "Unique original future target")
        accepted, order = closure["accepted_modules"], closure["ordered_complete_dependency_order"]
        B.need(B.strings(accepted) and len(accepted) == len(set(accepted))
               and set(accepted) == names
               and F.equal(closure["pending_external_sources"], pending)
               and B.strings(order) and len(order) == len(set(order))
               and set(order) == names | pending_names,
               "Whole accepted/pending objects and complete dependency order agree")
        targets.add(closure["module"])
    if "internal_new_sources" in value:
        B.need(value["internal_new_sources"] == [], "No unrecorded internal source is introduced")
    for key in ("source_native_entries", "source_provider_executions", "provider_executions"):
        if key in value:
            B.need(type(value[key]) is int and value[key] == 0, "Original provider preparation executes nothing")
    ledger = B.content_pin(value[c["ledger_key"]])
    if "ledger-parts" in dependencies:
        B.need(F.equal(ledger, B.content_pin(dependencies["ledger-parts"]["whole"])),
               "The exact selected local parts manifest names this original ledger")
    embedded = G.embedded_text_bindings(value)
    return {"historical_provider_records": len(providers), "historical_pending_records": len(pending),
            "historical_packet_sources": len(packet), "historical_target_closures": len(closures),
            "original_locator_kinds": locator_counts, "complete_embedded_text_inverses": embedded,
            "original_supplemental_packet_qualifications": len(supplemental),
            "historical_ledger_identity": ledger, "provider_execution_credit": 0,
            "pending_or_failed_versions_not_promoted": True, "external_payloads_rehashed": False}

def verify_finite196(value, binding):
    constraint, counts, rows = binding["constraints"], value["counts"], value["build_order"]
    B.need(F.equal(counts, constraint["counts"])
           and all(type(x) is int and x >= 0 for x in counts.values())
           and type(rows) is list and len(rows) == counts["new_sources"]
           and counts["drivers"] == len(rows)
           and type(constraint["structure_field_counts"]) is list
           and len(constraint["structure_field_counts"]) == len(rows), "Exact finite196 source, driver and count domain")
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
               and driver["module"] == constraint["type_driver_modules"][index]
               and B.safe_path(driver["relative_source"]) and driver["relative_source"].endswith(".lean")
               and driver["relative_source"] == constraint["type_driver_paths"][index]
               and type(driver["public_type_count"]) is int and driver["public_type_count"] >= 0
               and F.equal(driver["audits"], row["audits"])
               and F.equal(value["public_type_audits_by_module"][row["module"]], driver)
               and "structure_field_count" in driver,
               "Complete original imported type-driver correspondence")
        B.need(type(driver["structure_field_count"]) is int
               and driver["structure_field_count"] >= 0
               and driver["structure_field_count"] == constraint["structure_field_counts"][index],
               "Each exact original structure-field count is retained")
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



def verify_finite_inverse(value, binding, dependencies):
    c = binding["constraints"]
    B.need(value["schema"] == "P196_FINITE196_NATIVE7_MANIFEST_COMPLETE_INVERSE_V1"
           and value["status"] == "WHOLE_FORWARD_AND_REVERSE_EXACT"
           and value["serialization"] == c["serialization"] == "JSON.stringify(value,null,2) + LF"
           and value["forward_exact"] is True and value["inverse_exact"] is True,
           "Only the exact original complete finite196 inverse envelope")
    bodies = {}
    for side, label in (("before", "before-manifest"), ("after", "after-manifest")):
        B.need(type(value[side + "_utf8"]) is str
               and F.equal(B.content_pin(value[side]), c[side]), "Complete original inverse-body identity")
        raw = value[side + "_utf8"].encode("utf-8")
        B.need(F.equal(B.identity(raw), c[side]), "Every embedded byte matches its original complete identity")
        bodies[side] = F.strict(raw)
        B.need(type(bodies[side]) is dict and A.json_bytes(bodies[side]) == raw
               and F.equal(bodies[side], dependencies[label]),
               "Exact original serialization and actual local manifest agree")
    edits = value["edits"]
    B.need(type(edits) is list and len(edits) == 11
           and F.equal([r["path"] for r in edits], c["edit_paths"])
           and F.equal([r["before_present"] for r in edits], c["edit_presence"]),
           "All eleven ordered original top-level edits remain explicit")
    forward = copy.deepcopy(bodies["before"])
    keys = set()
    for edit in edits:
        B.need(type(edit) is dict and set(edit) == {"path", "before_present", "before", "after"}
               and type(edit["path"]) is list and len(edit["path"]) == 1
               and type(edit["path"][0]) is str and edit["path"][0] not in keys
               and type(edit["before_present"]) is bool,
               "Only distinct exact top-level edit paths and typed presence flags")
        key = edit["path"][0]
        keys.add(key)
        if edit["before_present"]:
            B.need(key in forward and F.equal(forward[key], edit["before"]),
                   "Complete original edit beforeimage")
        else:
            B.need(key not in forward and edit["before"] is None,
                   "An absent original field is not an invented null field")
        forward[key] = copy.deepcopy(edit["after"])
    B.need(A.json_bytes(forward) == value["after_utf8"].encode("utf-8"),
           "Whole original forward byte equality")
    reverse = copy.deepcopy(bodies["after"])
    for edit in reversed(edits):
        key = edit["path"][0]
        B.need(key in reverse and F.equal(reverse[key], edit["after"]),
               "Whole inverse uses each exact afterimage")
        if edit["before_present"]:
            reverse[key] = copy.deepcopy(edit["before"])
        else:
            del reverse[key]
    B.need(A.json_bytes(reverse) == value["before_utf8"].encode("utf-8"),
           "Whole original reverse byte equality")
    B.need(type(value["execution"]) is dict
           and set(value["execution"]) == {"native_invocations", "provider_replays", "ref_mutations"}
           and all(type(x) is int and x == 0 for x in value["execution"].values()),
           "Original inverse preparation conveys no execution or ref authority")
    return {"historical_inverse_edits": len(edits), "whole_embedded_forward_inverse": True,
            "before_manifest": c["before"], "after_manifest": c["after"],
            "native_invocations": 0, "historical_control_versions_remain_distinct": True}


def ffba_source_projection(row, count):
    if count == 6:
        return Q.selected_projection(row)
    B.need(type(row) is dict and type(row["target_index"]) is int and row["target_index"] > 0
           and B.module(row["module"]) and B.strings(row["imports"])
           and B.strings(row["ordered_audits"]) and row["ordered_audits"]
           and len(row["ordered_audits"]) == len(set(row["ordered_audits"]))
           and row["entry_kind"] in ("FRESH_ORIGINAL_FIRST_COMPILATION",
                                     "EXACT_ORIGINAL_ZERO_ENTRY_FIRST_COMPILATION"),
           "Exact three-source original order, entry kind, imports and audits")
    return {"target_index": row["target_index"], "module": row["module"],
            "source": B.content_pin(row["source"]), "imports": row["imports"],
            "ordered_audits": row["ordered_audits"], "entry_kind": row["entry_kind"]}


def verify_ffba(value, binding, dependencies):
    c, selection, provider = binding["constraints"], value["source_selection"], value["provider_policy"]
    count = selection["source_count"]
    B.need(type(count) is int and count == c["source_count"] and count in (3, 6)
           and type(selection["native_entries_at_preparation"]) is int
           and selection["native_entries_at_preparation"] == 0,
           "Only the exact three or six original proposed sources")
    source_only = dependencies["source-selection"]
    source_key = "source_order" if count == 3 else "selection"
    selected = source_only[source_key]
    B.need(type(selected) is list and len(selected) == count
           and F.equal(source_only["context"], c["selection_context"])
           and F.equal(B.content_pin(selection["authoritative_source_only_selection"]),
                       LOCAL[c["selection_blob"]]["identity"])
           and F.equal(B.content_pin(value["review_evidence"]["source_selection"]),
                       LOCAL[c["selection_blob"]]["identity"]),
           "Complete local selection and exact original context")
    rows = [ffba_source_projection(row, count) for row in selected]
    B.need([r["target_index"] for r in rows] == list(range(1, count + 1))
           and len({r["module"] for r in rows}) == count
           and F.equal(rows, selection["source_order"]),
           "Every selected source, import and entry kind matches the planned order")
    vector = [len(r["ordered_audits"]) for r in rows]
    B.need(F.equal(vector, c["audit_vector"])
           and F.equal(selection["inline_audit_vector"], vector)
           and F.equal(selection["imported_audit_vector"], vector),
           "Complete original inline and imported audit vectors")
    if count == 3:
        B.need(type(source_only["source_count"]) is int and source_only["source_count"] == count
               and source_only["continued_target_indices"] == [2]
               and source_only["fresh_target_indices"] == [1, 3]
               and [r["entry_kind"] for r in rows] ==
               ["FRESH_ORIGINAL_FIRST_COMPILATION", "EXACT_ORIGINAL_ZERO_ENTRY_FIRST_COMPILATION",
                "FRESH_ORIGINAL_FIRST_COMPILATION"]
               and F.equal(source_only["audit_vector"], vector)
               and F.equal(source_only["ordered_public_audits"],
                           [a for r in rows for a in r["ordered_audits"]])
               and F.equal(B.content_pin(source_only["copied_provider_catalog"]),
                           B.content_pin(value["provider_catalog"])),
               "Exact unchanged zero-entry source and two fresh source proposals")
        preservation = source_only["preservation"]
        B.need(preservation["original_files_overwritten"] is False
               and preservation["current_source_entry_claims_created"] is False
               and preservation["c670_continuation_claim_spent"] is False
               and type(preservation["accepted_source_replays"]) is int
               and preservation["accepted_source_replays"] == 0,
               "Original preparation creates no current claim or accepted-source replay")
    else:
        B.need(type(source_only["native_entries"]) is int and source_only["native_entries"] == 0
               and F.equal(source_only["ordered_audit_counts"], vector)
               and F.equal(source_only["ordered_audits"], [a for r in rows for a in r["ordered_audits"]])
               and F.equal(B.content_pin(source_only["context"]["provider_catalog"]),
                           B.content_pin(value["provider_catalog"])),
               "Six fresh-source plans remain source-only")
    edges = selection["selected_target_dependencies"]
    B.need(type(edges) is list and len(edges) == (0 if count == 3 else 3)
           and F.equal(edges, source_only["selected_target_dependencies"]),
           "Exact selected-parent edge domain")
    seen = set()
    for edge in edges:
        B.need(type(edge) is dict and set(edge) ==
               {"target_index", "module", "dependency_index", "required_status", "source"}
               and type(edge["target_index"]) is int and type(edge["dependency_index"]) is int
               and 1 <= edge["dependency_index"] < edge["target_index"] <= count,
               "Typed planned earlier-source dependency")
        pair = (edge["target_index"], edge["dependency_index"])
        B.need(pair not in seen, "No duplicated selected-parent edge")
        seen.add(pair)
        parent, child = rows[edge["dependency_index"] - 1], rows[edge["target_index"] - 1]
        B.need(edge["module"] == parent["module"] and edge["module"] in child["imports"]
               and F.equal(B.content_pin(edge["source"]), parent["source"])
               and edge["required_status"] == "REQUIRE_FULL_PASS",
               "Every future parent PASS is required, not observed here")
    B.need(seen == (set() if count == 3 else {(4, 2), (4, 3), (6, 5)}),
           "Only the exact three original selected dependencies")
    B.need(F.equal(scalar_fields(provider), c["provider_scalar_scope"])
           and all(type(provider[k]) is int and provider[k] >= 0 for k in
               ("accepted_pairs", "qualified_original_FULL_PASS_pairs", "total_initial_providers",
                "original_donors", "required_provider_count", "retained_context_only_count",
                "actual_selected_dependency_union_count", "full_union_after_all_selected_PASS",
                "accepted_source_compiles", "accepted_source_replays"))
           and provider["accepted_pairs"] == 334
           and provider["total_initial_providers"] == provider["accepted_pairs"]
               + provider["qualified_original_FULL_PASS_pairs"]
           and provider["required_provider_count"] + provider["retained_context_only_count"]
               == provider["total_initial_providers"]
           and provider["actual_selected_dependency_union_count"] == provider["required_provider_count"] + count
           and provider["full_union_after_all_selected_PASS"] == provider["total_initial_providers"] + count
           and provider["source_object_bytes_unchanged"] is True
           and provider["accepted_source_compiles"] == provider["accepted_source_replays"] == 0,
           "Copied providers, required context and conditional future unions retain distinct exact totals")
    B.need(B.strings(provider["compiled_provider_order"])
           and len(provider["compiled_provider_order"]) == len(set(provider["compiled_provider_order"]))
           == c["compiled_provider_count"] == provider["qualified_original_FULL_PASS_pairs"]
           and B.strings(provider["retained_context_only_providers"])
           and len(provider["retained_context_only_providers"])
               == len(set(provider["retained_context_only_providers"]))
               == c["retained_context_count"] == provider["retained_context_only_count"],
           "Every original copied and retained-only provider remains listed")
    context = source_only["context"]
    B.need(all(type(context[k]) is int for k in ("copied", "donors", "required", "unused"))
           and context["copied"] == provider["total_initial_providers"]
           and context["donors"] == provider["original_donors"]
           and context["required"] == provider["required_provider_count"]
           and context["unused"] == provider["retained_context_only_count"],
           "Local source selection and original manifest context totals join")
    review = value["review_evidence"]
    B.need(type(review["source_reviews"]) is list and len(review["source_reviews"]) == count
           and [r["status"] for r in review["source_reviews"]] == c["source_peer_statuses"],
           "All source-only peer dispositions remain exact")
    for row, source_review in zip(selected, review["source_reviews"]):
        authority = row["source_review"] if count == 3 else row["source_authority"]
        B.need(F.equal(source_review, authority)
               and source_review["status"] in
               ("CLOSED_DISTINCT_SOURCE_API_NATIVE_PENDING", "CLOSED_SOURCE_API_NATIVE_PENDING"),
               "Exact original source review is not native acceptance")
        B.content_pin(source_review["peer_INDEX"])
        if count == 6:
            B.need(F.equal(B.content_pin(row["source_peer_INDEX"]), B.content_pin(source_review["peer_INDEX"]))
                   and row["source_peer_status"] == source_review["status"],
                   "Exact source-only distinct peer binding")
    prepared = c["prepared"]
    B.need(type(prepared) is bool
           and (value["status"] == c["prepared_status"]) is prepared
           and (prepared or value["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION")
           and review["Root_freeze_review"]["status"] == c["root_freeze_status"]
           and review["current_distinct_control_review"]["status"] == c["distinct_control_status"],
           "Prepared and frozen original review versions remain distinct")
    prep, root_policy, budget, route = (value["preparation"], value["root_binding_details"],
                                       value["execution_budget"], value["read_only_route"])
    B.need(all(type(prep[k]) is int and prep[k] == 0 for k in
               ("artifact_payload_acquisitions", "controller_native_executions",
                "original_job_log_endpoint_calls", "repository_ref_mutations", "source_entries"))
           and prep["all_source_peers_closed"] is True
           and prep["selected_source_bytes_unchanged_from_closed_distinct_reviews"] is True
           and type(prep["source_peer_count"]) is int and prep["source_peer_count"] == count,
           "The preparation entered no source, object or original endpoint")
    B.need(sorted(root_policy) == c["root_binding_fields"]
           and F.equal(scalar_fields(root_policy), c["root_binding_scalar_scope"])
           and type(root_policy["source_binding_count"]) is int
           and root_policy["source_binding_count"] == count
           and type(root_policy["maximum_original_compiler_entries_per_source"]) is int
           and root_policy["maximum_original_compiler_entries_per_source"] == 1
           and ("current_admission_maximum_entries" in root_policy) is c["maximum_entries_present"],
           "Exact historical binding fields preserve original optional presence")
    if c["maximum_entries_present"]:
        B.need(type(root_policy["current_admission_maximum_entries"]) is int
               and root_policy["current_admission_maximum_entries"] == count,
               "A recorded finite maximum is not widened")
    if count == 3:
        B.need(F.equal(root_policy["source_binding_exact_field_counts"], [31, 36, 31])
               and all(type(n) is int for n in root_policy["source_binding_exact_field_counts"])
               and type(root_policy["continued_binding_count"]) is int
               and root_policy["continued_binding_count"] == 1
               and type(root_policy["fresh_binding_count"]) is int and root_policy["fresh_binding_count"] == 2,
               "The original zero-entry continuation retains its distinct 36-field binding")
    else:
        B.need(type(root_policy["source_binding_exact_field_count"]) is int
               and root_policy["source_binding_exact_field_count"] == 31,
               "Six original fresh bindings retain the exact 31-field schema")
    unentered = value["unentered_original_admissions"]
    B.need(type(unentered) is list and len(unentered) == c["unentered_admission_count"]
           and len(unentered) == (1 if count == 3 else 0),
           "Only the exact original unentered source is a continuation candidate")
    if count == 3:
        original, current, policy = unentered[0], selected[1], value["zero_entry_continuation_policy"]
        B.need(original["module"] == current["module"]
               and F.equal(B.content_pin(original["source"]), B.content_pin(current["source"]))
               and type(original["original_target_index"]) is int and original["original_target_index"] == 2
               and type(original["current_target_index"]) is int and original["current_target_index"] == 2
               and type(original["original_native_entries"]) is int and original["original_native_entries"] == 0
               and type(original["maximum_total_source_native_entries"]) is int
               and original["maximum_total_source_native_entries"] == 1
               and original["recursive_continuation"] is False
               and F.equal(original["current_dependency_plan"], current["current_direct_project_dependency_plan"]),
               "Original zero-entry proof and current parent plan are not conflated")
        raw_binding = original["original_binding_full_utf8"]
        B.need(type(raw_binding) is str
               and F.equal(B.identity(raw_binding.encode("utf-8")), B.content_pin(original["original_binding_identity"])),
               "Complete held original binding remains byte-exact")
        B.need(policy["recursive_continuation"] is False and policy["old_run_retry"] is False
               and type(policy["old_global_file_overwrites"]) is int and policy["old_global_file_overwrites"] == 0
               and type(policy["maximum_continuation_claims_per_source"]) is int
               and policy["maximum_continuation_claims_per_source"] == 1
               and type(policy["maximum_total_compiler_entries_per_source"]) is int
               and policy["maximum_total_compiler_entries_per_source"] == 1,
               "No recursive continuation, old-run retry or overwritten original claim")
        for key, expected in (("current_context_count", provider["total_initial_providers"]),
                              ("current_donor_count", provider["original_donors"]),
                              ("current_required_count", provider["required_provider_count"]),
                              ("current_unused_count", provider["retained_context_only_count"])):
            B.need(type(policy[key]) is int and policy[key] == expected,
                   "Exact original continuation context: " + key)
    B.need(type(budget["target_native_process_maximum"]) is int
           and budget["target_native_process_maximum"] == 3 * count
           and type(budget["verification_stages_per_entered_target"]) is int
           and budget["verification_stages_per_entered_target"] == 3
           and budget["job_and_wall_deadlines_unchanged"] is True
           and budget["per_process_limits_unchanged"] is True,
           "All original per-source three-stage and wall limits remain required")
    B.need(F.equal(value["limits"], {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
           and value["runtime"]["version"] == "4.19.0"
           and F.equal(value["checker"], {"commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
                    "repository": "https://github.com/leanprover/lean4checker", "tag": "v4.19.0"})
           and B.strings(value["allowed_axioms"]) and len(value["allowed_axioms"]) == 3
           and set(value["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
           "Original compiler, checker, axiom and resource policy")
    B.need(route["API_methods"] == "GET_ONLY" and type(route["request_hard_cap"]) is int
           and route["request_hard_cap"] == 750 and type(route["entry_request_reserve"]) is int
           and route["entry_request_reserve"] == 150
           and type(route["runner_repository_mutations"]) is int and route["runner_repository_mutations"] == 0
           and route["standard_token_only"] is True,
           "Original GET-only request and mutation bounds")
    embedded = G.embedded_text_bindings(value)
    return {"historical_planned_sources": count, "historical_planned_ordered_axioms": sum(vector),
            "historical_prepared_version": prepared, "historical_manifest_status": value["status"],
            "historical_source_identities": [r["source"] for r in rows],
            "historical_unentered_continuation_candidates": len(unentered),
            "complete_embedded_text_inverses": embedded, "required_parent_pass_observed_here": False,
            "current_source_binding_authority": False, "copied_provider_execution_credit": 0}


def verify_metadata(value, binding, dependencies):
    compare_record(value, binding)
    kind = binding["kind"]
    if kind == "literal-parts-metadata":
        result = verify_literal_parts(value, binding)
    elif kind == "native-provider-metadata":
        result = verify_native_provider(value, binding, dependencies)
    elif kind == "finite196-control":
        result = verify_finite196(value, binding)
    elif kind == "finite196-inverse":
        result = verify_finite_inverse(value, binding, dependencies)
    else:
        B.need(kind == "ffba-control", "No unknown fixed179 historical record kind")
        result = verify_ffba(value, binding, dependencies)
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
    scope = "exact fixed179 original bytes, roles, local links and historical constraints; no current authority"
    try:
        B.need(B.safe_path(role) and role in ROLE_BODIES, "An exact selected original manifest role is mandatory")
        table = bindings()
        binding = table[ROLE_BODIES[role]]
        B.need(name in (role, binding["canonical_path"]), "Exact original or selected current path")
        parsed, raw = load_object(root, name, binding["identity"])
        B.need(F.equal(parsed, value), "Typed parsed value differs from complete original bytes")
        dependencies, receipts = local_dependencies(root, name, role, binding, table, parsed)
        metadata = verify_metadata(parsed, binding, dependencies)
        current, observed = name == binding["canonical_path"], B.identity(raw)
        rows.append({"manifest": name, "declared_path": role, "resolved_path": name,
                     "role": "fixed179-original-manifest-byte-custody", "status": "verified",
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
                        "Copied original success, original zero-entry claims and future source gates confer "
                        "no current compilation, official replay, origin admission or external-payload custody."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False, "native_acceptance": False,
                "current_official_replay_credit": 0, "runtime_authority_granted": False,
                "current_origin_profile_admitted": False}


# Exact fixed185 roles precede the literal fixed179 and earlier dispatch.
_FIXED185_ROLES = frozenset(["research/checkpoints/494839-finite196-native11/MANIFEST_INVERSE.json","research/checkpoints/494839-finite196-native11/MANIFEST.json","research/checkpoints/494839-held-base-safety-type1/MANIFEST.json","research/checkpoints/494839-held-base-safety-type1/original/raw/MANIFEST.json","research/checkpoints/494839-finite196-native13/MANIFEST_BUILDER_INVERSE.json","research/checkpoints/2fda-native-symbolic/checkpoint162_cp323/ledger157LiteralPartsManifest.json","research/checkpoints/494839-finite196-native10/MANIFEST_BUILDER_INVERSE.json","research/checkpoints/494839-finite196-native9/MANIFEST_BUILDER_INVERSE.json","research/checkpoints/original196-mod11-count-nine-two-source-minimal2-artifact-only/MANIFEST.json","research/checkpoints/original196-count-four-history-three-source-minimal2-artifact-only/MANIFEST.json","research/checkpoints/494839-finite196-native12/MANIFEST_INVERSE.json","research/checkpoints/494839-finite196-native10/MANIFEST.json","research/checkpoints/494839-finite196-native10/original/raw/MANIFEST.json","research/checkpoints/494839-finite196-native8/MANIFEST_INVERSE.json","research/checkpoints/original196-carry-parity-two-source-current10-artifact-only/MANIFEST.json","research/checkpoints/original196-count-four-measured-repair-two-source-minimal2-artifact-only/MANIFEST.json","research/checkpoints/2fda-native-symbolic/checkpoint162_cp324/ledger158LiteralPartsManifest.json","research/checkpoints/494839-finite196-native9/MANIFEST_INVERSE.json","research/checkpoints/original196-correlated-predecessors-equality-two-source-current12-artifact-only/MANIFEST_PREPARED.json","research/checkpoints/494839-finite196-native13/MANIFEST_INVERSE.json","research/checkpoints/494839-finite196-native11/MANIFEST_BUILDER_INVERSE.json","research/checkpoints/original196-count-four-measured-repair-two-source-minimal2-artifact-only/PREPARED_MANIFEST.json","research/checkpoints/494839-finite196-native10/MANIFEST_INVERSE.json","research/checkpoints/494839-finite196-native13/MANIFEST.json","research/checkpoints/494839-finite196-native13/original/raw/MANIFEST.json","research/checkpoints/original196-mod11-count-nine-two-source-minimal2-artifact-only/PREPARED_MANIFEST.json","research/checkpoints/494839-finite196-native8/MANIFEST.json","research/checkpoints/494839-finite196-native8/original/raw/MANIFEST.json","research/checkpoints/2fda-native-symbolic/checkpoint162_cp326/ledger159LiteralPartsManifest.json","research/checkpoints/2fda-native-symbolic/checkpoint162_cp330/ledger160LiteralPartsManifest.json","research/checkpoints/494839-finite196-native12/MANIFEST.json","research/checkpoints/494839-finite196-native12/original/raw/MANIFEST.json","research/checkpoints/original196-mod11-sample266-two-source-artifact-only/MANIFEST.json","research/checkpoints/original196-mod11-object-once-transport01/MANIFEST.json","research/checkpoints/original196-correlated-predecessors-equality-two-source-current12-artifact-only/MANIFEST.json","research/checkpoints/494839-finite196-native9/MANIFEST.json","research/checkpoints/494839-finite196-native9/original/raw/MANIFEST.json"])
_FIXED185_PATHS = frozenset(["research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--08d8231c461f.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest--0d40bfdbcd1d.json","research/automata/closed-safe-dfa/arithmetic-guard/periodic-safety/control-records/manifest--0d40cc79a6e7.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--12127d1286ae.json","research/orbit196/first-hit/terminal-carry/custody-records/ledger157-literal-parts-manifest--20cdf5118b02.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--2e49e9d9eeba.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--3692f20a90a2.json","research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/manifest--432125550fec.json","research/boundaries/uniform-caps/left-tail/fixed-depth-two-base/control-records/manifest--52b6adfd807a.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--53332c1e182f.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest--5457ee6f7342.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--55eec6c5fffa.json","research/boundaries/uniform-caps/left-tail/carry-parity/control-records/manifest--590998fd116b.json","research/boundaries/uniform-caps/left-tail/fixed-depth-two-base/control-records/manifest--704f4d14b303.json","research/orbit196/first-hit/terminal-carry/custody-records/ledger158-literal-parts-manifest--75768093c4ba.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--78ac6c78136f.json","research/boundaries/uniform-caps/left-tail/correlated-predecessors/control-records/manifest-prepared--880b1fe0a88d.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--8e7aef3c382e.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-builder-inverse--a492e09e1d73.json","research/boundaries/uniform-caps/left-tail/fixed-depth-two-base/control-records/prepared-manifest--b4247dfac321.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest-inverse--b8c8eee103d6.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest--baab02b89339.json","research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/prepared-manifest--bfa87fdf6a91.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest--c5847ec79990.json","research/orbit196/first-hit/terminal-carry/custody-records/ledger159-literal-parts-manifest--ce844d260611.json","research/orbit196/first-hit/terminal-carry/custody-records/ledger160-literal-parts-manifest--d78e4c2e7f05.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest--d8084538a0cf.json","research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/manifest--dda191840c12.json","research/boundaries/uniform-caps/left-tail/mod-eleven-counts/control-records/manifest--def0a87d2050.json","research/boundaries/uniform-caps/left-tail/correlated-predecessors/control-records/manifest--ef6ce31b03d7.json","research/orbit196/certificates/finite-profile-certificates/control-records/manifest--f34a71fe46cb.json"])
_FIXED185_SCHEMAS = frozenset(["P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_MANIFEST_V1","P196_FINITE196_NATIVE10_MANIFEST_BUILDER_INVERSE_V1","P196_FINITE196_NATIVE10_MANIFEST_V1","P196_FINITE196_NATIVE10_MANIFEST_WHOLE_INVERSE_V1","P196_FINITE196_NATIVE11_MANIFEST_BUILDER_WHOLE_INVERSE_V1","P196_FINITE196_NATIVE11_MANIFEST_V1","P196_FINITE196_NATIVE11_MANIFEST_WHOLE_INVERSE_V1","P196_FINITE196_NATIVE12_MANIFEST_V1","P196_FINITE196_NATIVE12_MANIFEST_WHOLE_INVERSE_V1","P196_FINITE196_NATIVE13_MANIFEST_V1","P196_FINITE196_NATIVE8_MANIFEST_V1","P196_FINITE196_NATIVE8_WHOLE_MANIFEST_DERIVATIVE_V1","P196_FINITE196_NATIVE9_MANIFEST_BUILDER_DERIVATIVE_V1","P196_FINITE196_NATIVE9_MANIFEST_V1","P196_FINITE196_NATIVE9_MANIFEST_WHOLE_INVERSE_V1","P196_HELD_BASE_SAFETY_TYPE1_MANIFEST_V1","P196_NATIVE13_COMPLETE_MANIFEST_INVERSE_V1","P196_NATIVE13_MANIFEST_BUILDER_COMPLETE_INVERSE_V1"])
_fixed179_claims = claims
_fixed179_inspect = inspect


def _fixed185_claims(name, value, validator_role=None):
    role = name if validator_role is None else validator_role
    return ((type(role) is str and role in _FIXED185_ROLES)
            or (type(name) is str and name in _FIXED185_PATHS)
            or (type(value) is dict and type(value.get("schema")) is str
                and value["schema"] in _FIXED185_SCHEMAS))


def claims(name, value, validator_role=None):
    return (_fixed185_claims(name, value, validator_role)
            or _fixed179_claims(name, value, validator_role))


def inspect(name, value, rows, *, root, validator_role=None):
    if _fixed185_claims(name, value, validator_role):
        import audit_fixed185_manifests as extension
        return extension.inspect(name, value, rows, root=root, validator_role=validator_role)
    return _fixed179_inspect(name, value, rows, root=root, validator_role=validator_role)
