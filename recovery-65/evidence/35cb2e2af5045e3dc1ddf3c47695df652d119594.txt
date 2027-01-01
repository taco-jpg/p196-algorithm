"""Exact fixed132 original roles, local dependencies and historical metadata.

No source or object is executed. This inspector grants no original entry,
current native result, official replay, origin profile or archive custody.
"""
import copy
import json
from pathlib import Path
import audit_fixed_original_manifests as B
import audit_fixed99_ffba_manifests as F
import audit_fixed177_manifests as P
import audit_fixed176_manifests as A
import audit_fixed210_manifests as G

DATA_FILE = "fixed132_manifest_bindings.json"
DATA_PIN = json.loads("{\"bytes\":316287,\"sha256\":\"e3432664e1a472fffc0ecefc9ca099507a288616a055c653c47a811e3ef0d54f\",\"git_blob\":\"647260771d79b9b444e7c01d023eed71ec566511\"}")
DEPENDENCIES = json.loads("{\"audit_fixed_original_manifests.py\":{\"bytes\":31784,\"sha256\":\"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1\",\"git_blob\":\"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7\"},\"audit_fixed99_ffba_manifests.py\":{\"bytes\":42137,\"sha256\":\"121f42d66f284091c404b30982cfcf1a1733fa4bcb683a21069d0513675134bd\",\"git_blob\":\"00d6420b6fc98e18432d55119f73ce764c6273c9\"},\"audit_fixed177_manifests.py\":{\"bytes\":41697,\"sha256\":\"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20\",\"git_blob\":\"61a1ffbab46a347ff6e045416a5759c15de1e17e\"},\"audit_fixed176_manifests.py\":{\"bytes\":72129,\"sha256\":\"b86bbb2b44740e4e1ca0f06a6f420997ff6f528bd97ea5d03358c377ea3aa24a\",\"git_blob\":\"9fb2b80c39ca015240b746fb02e3ce70eade1b7e\"},\"audit_fixed210_manifests.py\":{\"bytes\":100067,\"sha256\":\"bd3d2c2cd810862824ed967c3b7307a3112313efa4b53aca420a59776c08a607\",\"git_blob\":\"89dc20c1d2fc2cef6fd75b6c5111730c4278b69a\"}}")
EXPECTED = json.loads("{\"0465795bc0305661895ea386fb6061089318de45\":{\"identity\":{\"bytes\":802565,\"sha256\":\"4baeccbe2e424eed33491d94886134136e3bc2ea0ab403a11cc97532ec4e45c8\",\"git_blob\":\"0465795bc0305661895ea386fb6061089318de45\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-v-zero-seventh-manifest--0465795bc030.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp295/Native151RootVZeroSeventhManifest.json\"],\"schema\":\"p196.root-vzero-seventh-accepted150-closure.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"0a18cc1d872bee1c13e9f911ed0f96ef7bde19fc\":{\"identity\":{\"bytes\":68389,\"sha256\":\"fc89efae237a17ede15b3fe7d199f655fe8e29664b9f8c833c4d68b1bc26aba2\",\"git_blob\":\"0a18cc1d872bee1c13e9f911ed0f96ef7bde19fc\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--0a18cc1d872b.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k3-seventeen-two-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"0e1b2e4e86138bf9f05db67113f4b8e55dc62b64\":{\"identity\":{\"bytes\":824951,\"sha256\":\"cd795496d6c59bc6c2badaa30a1ca2c922af62a249075f41b1b275cbf9908bc4\",\"git_blob\":\"0e1b2e4e86138bf9f05db67113f4b8e55dc62b64\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-boundary-sixth-repair-manifest--0e1b2e4e8613.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp300/Native152RootBoundarySixthRepairManifest.json\"],\"schema\":\"p196.native152.boundary-repair.accepted-manifest.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"1446277a6bcd03550d51c3425e70635b9ed4c3da\":{\"identity\":{\"bytes\":146912,\"sha256\":\"6a259a7d0c54dc5256d5e065164f7a1ba0e38582f68c0e05cca5dbadb27035fa\",\"git_blob\":\"1446277a6bcd03550d51c3425e70635b9ed4c3da\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--1446277a6bcd.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c13-quartet-original-k7-five-source-repair01-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"},\"27e5525ce71c334a9cf569d099bda2d48fd264fd\":{\"identity\":{\"bytes\":1134766,\"sha256\":\"68ebaa453fc4162e3b615fa46f24dad9d20a97bfcec07e59d2f1abbcc5804a3a\",\"git_blob\":\"27e5525ce71c334a9cf569d099bda2d48fd264fd\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-seventh-accepted-manifest--27e5525ce71c.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp294/Native151RootSeventhAcceptedManifest.json\"],\"schema\":\"p196.native151.root-seventh-current-closure.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"3ab38ac00416c2a445652a8bfc90ced73fd8a858\":{\"identity\":{\"bytes\":793031,\"sha256\":\"7480f9bf516aea5a3d6b8133a56c89434acca5f726b73d45716657cee5eb7506\",\"git_blob\":\"3ab38ac00416c2a445652a8bfc90ced73fd8a858\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/control-records/fresh-cache-manifest--3ab38ac00416.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard38/original-result/raw/control_evidence/FRESH_CACHE_MANIFEST.json\",\"research/checkpoints/494839-original-guard38/original-result/raw/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD38_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-cache\"},\"42c5c22a97518de1a7d36338d8aeef59ea0940f1\":{\"identity\":{\"bytes\":1154621,\"sha256\":\"ddd3d6af0e52cc885cea908984a586c74e66e78f2e56f1edf9120d4ac8566d96\",\"git_blob\":\"42c5c22a97518de1a7d36338d8aeef59ea0940f1\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-nine-manifest--42c5c22a9751.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp298/Native152RootNineManifest.json\"],\"schema\":\"p196.native152.vzero.current-closure.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"4db320144091dbc1cf3b19f3322408cf3d7827db\":{\"identity\":{\"bytes\":146380,\"sha256\":\"10e676104175a52059f810be030a8e00d5302ff25bf06caafb48b5c260736fb3\",\"git_blob\":\"4db320144091dbc1cf3b19f3322408cf3d7827db\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--4db320144091.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c13-quartet-original-k7-five-source-repair01-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_SOURCE_PEERS_CLOSED_PENDING_ROOT_CONTROL_AND_FREEZE\",\"kind\":\"ffba-control\"},\"73325ad304589530f75f2514e33752d3d3691da4\":{\"identity\":{\"bytes\":1129327,\"sha256\":\"14662aeea6c4116bb78cf096fbeecb5ba05c1a6c55a44966c4eab86740d6858a\",\"git_blob\":\"73325ad304589530f75f2514e33752d3d3691da4\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-v-zero-manifest--73325ad30458.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp297/Native152RootVZeroManifest.json\"],\"schema\":\"p196.native152.vzero.current-closure.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"76a1461d4df0ada1495a404adf80fa5bd8b59b90\":{\"identity\":{\"bytes\":146426,\"sha256\":\"fd44f74708516242225c99d193d7d5ca4c2b58f6b19f5745efc6e5eb9892eb36\",\"git_blob\":\"76a1461d4df0ada1495a404adf80fa5bd8b59b90\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/custody-records/manifest--76a1461d4df0.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard38/archive-recovery/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL38_ARCHIVE_RECOVERY_MANIFEST_V1\",\"recorded_status\":\"EVIDENCE_ONLY_NO_NATIVE_REEXECUTION\",\"kind\":\"archive-recovery-metadata\"},\"a017765dd67f819f447221e10e052b3ba099949f\":{\"identity\":{\"bytes\":251365,\"sha256\":\"d896b23b520a20876664525380738f4353433b06b0a7731310fceb33835d49ac\",\"git_blob\":\"a017765dd67f819f447221e10e052b3ba099949f\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/control-records/manifest-data-inverse--a017765dd67f.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard37/inverses/MANIFEST_DATA_INVERSE.json\"],\"schema\":\"P196_GUARD37_COMPLETE_STRUCTURED_DATA_INVERSE_V1\",\"recorded_status\":null,\"kind\":\"guard-inverse\"},\"a5b8db236300eebf88b8bbdcf0f9c04e3eea412f\":{\"identity\":{\"bytes\":67370,\"sha256\":\"5f1e4e906641fc49692cb367270964a59d58788b1929a2696fcf84d451c04882\",\"git_blob\":\"a5b8db236300eebf88b8bbdcf0f9c04e3eea412f\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--a5b8db236300.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k3-seventeen-two-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-control\"},\"ad42d6bf3b1c003e37c71e0176291d4d5c0e08a8\":{\"identity\":{\"bytes\":80194,\"sha256\":\"ae06c1c5ab60d70d2524bca73acc0b1d2f52fa1e86f0cc668638cda22019888d\",\"git_blob\":\"ad42d6bf3b1c003e37c71e0176291d4d5c0e08a8\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/custody-records/manifest--ad42d6bf3b1c.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard37/archive-recovery/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL37_ARCHIVE_RECOVERY_MANIFEST_V1\",\"recorded_status\":\"EVIDENCE_ONLY_NO_NATIVE_REEXECUTION\",\"kind\":\"archive-recovery-metadata\"},\"b5c410aef1d329fda8f672f4f4cb211bcf3a91c8\":{\"identity\":{\"bytes\":294348,\"sha256\":\"5a334faab0edff7d8f45552d9db60d70dceb85088d076a516bf0274d3098d451\",\"git_blob\":\"b5c410aef1d329fda8f672f4f4cb211bcf3a91c8\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/control-records/manifest--b5c410aef1d3.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard37/MANIFEST.json\",\"research/checkpoints/494839-original-guard37/original-result/raw/control_evidence/MANIFEST.json\",\"research/checkpoints/494839-original-guard37/original-result/raw/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD37_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"d1bfc4057a5e38296a24df0d27de4e34926b3b48\":{\"identity\":{\"bytes\":583131,\"sha256\":\"dee7c2edbbd56a0af62ed3a28daa5964e7cb8c40d9e31ba35010119f7d683e09\",\"git_blob\":\"d1bfc4057a5e38296a24df0d27de4e34926b3b48\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/control-records/fresh-cache-manifest--d1bfc4057a5e.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard37/original-result/raw/control_evidence/FRESH_CACHE_MANIFEST.json\",\"research/checkpoints/494839-original-guard37/original-result/raw/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD37_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-cache\"},\"dbccef4ce6e8f1ddd15972561ff91eac99f32e4e\":{\"identity\":{\"bytes\":142483,\"sha256\":\"680e86435dd9af2d36c2114f52889059728cdd88bda5b10694406b6f40aacc49\",\"git_blob\":\"dbccef4ce6e8f1ddd15972561ff91eac99f32e4e\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/prepared-manifest--dbccef4ce6e8.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c13-quartet-original-k7-five-source-artifact-only/PREPARED_MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_SOURCE_PEERS_CLOSED_PENDING_ROOT_CONTROL_AND_FREEZE\",\"kind\":\"ffba-control\"},\"e49a2f47936f16ff39cb385009e6a4545d1137c1\":{\"identity\":{\"bytes\":1108962,\"sha256\":\"2400afbcac5dadc9fc3fa735e38918991a4b80be28d40db294948022c3e4e33d\",\"git_blob\":\"e49a2f47936f16ff39cb385009e6a4545d1137c1\"},\"canonical_path\":\"research/orbit196/first-hit/terminal-carry/control-records/original-root-incoming-repair-manifest--e49a2f47936f.json\",\"original_roles\":[\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp295/Native151RootIncomingRepairManifest.json\"],\"schema\":\"p196.native151.root-incoming-repair-current-closure.v1\",\"recorded_status\":null,\"kind\":\"native-provider-metadata\"},\"e93cdcc6c7427de58c4ed36266df9100a25635bf\":{\"identity\":{\"bytes\":113084,\"sha256\":\"c651f4cd28d49d945e27f298f4fbe22f1be191b1b081d0da71a8b4d901721c57\",\"git_blob\":\"e93cdcc6c7427de58c4ed36266df9100a25635bf\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/control-records/manifest--e93cdcc6c742.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard38/MANIFEST.json\",\"research/checkpoints/494839-original-guard38/original-result/raw/control_evidence/MANIFEST.json\",\"research/checkpoints/494839-original-guard38/original-result/raw/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD38_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"f893c22442071a4de80d040cbb039ca8b1f7be0d\":{\"identity\":{\"bytes\":143172,\"sha256\":\"fb0cff52421dd8c6885d329ff9713f78ecb886be5895e5acc6d5229af89cee9f\",\"git_blob\":\"f893c22442071a4de80d040cbb039ca8b1f7be0d\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/manifest--f893c2244207.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c13-quartet-original-k7-five-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-control\"}}")
LOCAL = json.loads("{\"2d40919d295f762ffa3dda4f5d0b37cfad4a93cf\":{\"identity\":{\"bytes\":262045,\"sha256\":\"f53e70964ead00ce33e6377cce9acf98d97c6089024c5ddb509131ca10288e37\",\"git_blob\":\"2d40919d295f762ffa3dda4f5d0b37cfad4a93cf\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--2d40919d295f.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard36/completed/raw/control_evidence/MANIFEST.json\",\"research/checkpoints/494839-original-guard36/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD36_NATIVE_MANIFEST_V1\",\"recorded_status\":null},\"970778c009f918069fbcd72f809c1a100e53a9a7\":{\"identity\":{\"bytes\":294232,\"sha256\":\"0c2ee499867971a5d4eb8ff9daa76b139a4693006e1dc2e623f36555b1039a3c\",\"git_blob\":\"970778c009f918069fbcd72f809c1a100e53a9a7\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/control-records/selection--970778c009f9.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard37/original-result/raw/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard37/original-result/raw/SELECTION.json\",\"research/checkpoints/494839-original-guard37/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD37_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_EIGHTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"aff5a697b756a23e1dfb0433983971d802a5c91d\":{\"identity\":{\"bytes\":112963,\"sha256\":\"21dc6b42a7a7c65bb19a88535541703894b75b11cbca5eb71fd7aeca8e35137d\",\"git_blob\":\"aff5a697b756a23e1dfb0433983971d802a5c91d\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/control-records/selection--aff5a697b756.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard38/original-result/raw/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard38/original-result/raw/SELECTION.json\",\"research/checkpoints/494839-original-guard38/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD38_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_TEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"c51ff121ab6c6d1a599fad7abafed9724d4296b8\":{\"identity\":{\"bytes\":7610,\"sha256\":\"c92e8e811afe3e9ca32ddd3e8b55cd56ebeec97863b2b426e6ec33ae68d1ac1c\",\"git_blob\":\"c51ff121ab6c6d1a599fad7abafed9724d4296b8\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--c51ff121ab6c.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-original-k3-seventeen-two-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_ORIGINAL_K3_FOCUSED_TWO_SOURCE_SELECTION_V1\",\"recorded_status\":\"INACTIVE_BOTH_DISTINCT_SOURCE_PEERS_CLOSED\"},\"db0b6ee8b9882c1b88de25ba884a76c69124220c\":{\"identity\":{\"bytes\":43325,\"sha256\":\"b7d671cdc6f016b75fb6bc6dcd3ec41ef9a51f90c930d71c6f477d9c6c0528e5\",\"git_blob\":\"db0b6ee8b9882c1b88de25ba884a76c69124220c\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/returning-cap-continuation/control-records/source-selection--db0b6ee8b988.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-c13-quartet-original-k7-five-source-artifact-only/SOURCE_SELECTION.json\",\"research/checkpoints/ffba-left-tail-verified52/root361-c13-quartet-original-k7-five-source-repair01-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_C13_QUARTET_ORIGINAL_K7_FIVE_SOURCE_SELECTION_V1\",\"recorded_status\":\"ALL_FIVE_DISTINCT_SOURCE_REVIEWS_CLOSED_INACTIVE_NATIVE_PENDING\"}}")
INVERSE_CODEC = json.loads("{\"bytes\":2576,\"sha256\":\"8d926dd3b10deeaa8066217a6dbdef8d74560ee415fe23b1b959cda94f995b6a\",\"git_blob\":\"69acfcec4a67d1afd2349c5bb1bc7ca9cda055da\"}")
MAX_BODY = 1425446
MAX_TABLE = 540582
MAX_NODES = 200000
MAX_DEPTH = 64
_TABLE = None
ROLE_BODIES = {role: blob for blob, row in EXPECTED.items() for role in row["original_roles"]}
EXCLUSIVE_SCHEMAS = {row["schema"] for row in EXPECTED.values()
                     if row["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"}
exact_pin = G.exact_pin
scalar_fields = G.scalar_fields
encoding_census = G.encoding_census
embedded_text_bindings = G.embedded_text_bindings


def typed_census(value):
    if type(value) is dict and value.get("schema") == "P196_GUARD37_COMPLETE_STRUCTURED_DATA_INVERSE_V1":
        return F.scan({key: child for key, child in value.items() if key != "changes"})
    return F.scan(value)




def load_object(root, name, identity):
    exact_pin(identity)
    B.need(identity["bytes"] <= MAX_BODY, "Finite fixed132 body bound")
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
           and value["schema"] == "p196.fixed132.historical-manifest-bindings.v1",
           "Exact fixed132 sidecar schema")
    s = value["selection"]
    B.need(s["actual_commit"] == "8ce42d5dd01625405aa7a0d6f75fd876789d3fcc"
           and s["actual_tree"] == "ba9bbf603c19573a72f37bc43175f3077eaf1706",
           "Exact installed historical payload target")
    for key, count in (("automatic_bodies", 19), ("automatic_original_roles", 25),
                       ("nonautomatic_selection_bodies", 7), ("nonautomatic_selection_roles", 12),
                       ("new_selection_dependencies", 4), ("prior_control_dependencies", 1)):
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
                {"prior_admission"} if blob == "2d40919d295f762ffa3dda4f5d0b37cfad4a93cf" else set())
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
    B.need(set(result) == set(EXPECTED) | set(LOCAL), "Exact19 automatic plus5 local dependency bodies")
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
    B.need(type(nonauto) is list and len(nonauto) == 7
           and sum(len(r["original_roles"]) for r in nonauto) == 12
           and len({r["identity"]["git_blob"] for r in nonauto}) == 7,
           "All7 selection bodies remain outside automatic admission")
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
        B.need(F.equal(B.identity(raw), DATA_PIN), "Complete fixed132 table changed")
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
    B.need(type(guard) is int and guard in (37, 38)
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
    B.need(type(sources) is list and len(sources) == n and n == {37: 18, 38: 10}[guard]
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
    B.need(type(guard) is int and guard in (37, 38)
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
    B.need(type(fresh) is list and len(fresh) == {37: 18, 38: 10}[guard]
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


def verify_native_provider(value, binding):
    c = binding["constraints"]
    B.need(F.equal(scalar_fields(value), c["scalar_scope"])
           and F.equal({k: value[k] for k in c["qualification_fields"]}, c["qualification_fields"])
           and F.equal(B.content_pin(value["accepted_ledger"]), c["accepted_ledger"]),
           "Exact original accepted basis, complete ledger and pending qualification")
    providers = value[c["providers_key"]]
    B.need(type(providers) is list and len(providers) == c["provider_count"],
           "Complete selected original provider domain")
    accepted, locator_counts = {}, {}
    for row in providers:
        B.need(type(row) is dict and B.module(row["module"]) and row["module"] not in accepted
               and B.strings(row["imports"]) and type(row["locators"]) is dict
               and set(row["locators"]) == {"source", "object"},
               "Unique typed original source/object provider")
        accepted[row["module"]] = row
        for side in ("source", "object"):
            B.content_pin(row[side])
            locations = row["locators"][side]
            if type(locations) is dict:
                locations = [locations]
            B.need(type(locations) is list and locations, "Complete original locator list")
            for locator in locations:
                kind = G.verify_provider_locator(locator, row, side)
                locator_counts[kind] = locator_counts.get(kind, 0) + 1
    closures = [value["target"]] if c["closures_key"] == "target" else value[c["closures_key"]]
    B.need(type(closures) is list and len(closures) == c["closure_count"]
           and [x["module"] for x in closures] == c["closure_order"],
           "Every selected original target and its exact order")
    earlier, union = {}, set()
    pending_records = 0
    pending_statuses = {"PENDING_ORIGINAL150_EVIDENCE_REQUIRES_PASS",
                        "PENDING_NATIVE151_REQUIRES_ALL_THREE_PASS",
                        "PENDING_SOURCE_API_AND_NATIVE152"}
    for index, closure in enumerate(closures):
        module = closure["module"]
        B.need(B.module(module) and module not in earlier and module not in accepted,
               "A proposed target is not an accepted provider")
        source = B.content_pin(closure["source"])
        names = closure["accepted_modules"]
        B.need(B.strings(names) and len(names) == len(set(names)) and set(names) <= set(accepted),
               "Complete exact accepted-provider closure")
        union.update(names)
        if "accepted_count" in closure:
            B.need(type(closure["accepted_count"]) is int and closure["accepted_count"] == len(names),
                   "Strict original accepted closure count")
        pending_rows = closure.get("pending_external_sources", closure.get("pending", []))
        prerequisites = closure.get("current_packet_prerequisites", [])
        imports = closure.get("current_import_bindings", [])
        B.need(F.equal(pending_rows, c["pending_domains"][index])
               and F.equal(prerequisites, c["prerequisite_domains"][index])
               and F.equal(imports, c["import_domains"][index]),
               "Every original pending, prerequisite and import binding stays literal")
        pending = {}
        for row in pending_rows:
            B.need(type(row) is dict and B.module(row["module"])
                   and row["module"] not in accepted and row["module"] not in earlier
                   and row["module"] not in pending and B.strings(row["imports"])
                   and row["status"] in pending_statuses and row["object"] is None,
                   "Pending original sources carry no accepted object or replay")
            B.content_pin(row["source"])
            if "independent_source_peer" in row:
                B.content_pin(row["independent_source_peer"])
            pending[row["module"]] = row
        pending_records += len(pending)
        prior_names = closure.get("earlier_new_modules", [])
        B.need(B.strings(prior_names) and len(prior_names) == len(set(prior_names))
               and set(prior_names) <= set(earlier), "Only already listed proposed predecessors")
        B.need([x["module"] for x in prerequisites] == prior_names,
               "Complete original predecessor metadata order")
        for row in prerequisites:
            B.need(B.strings(row["imports"])
                   and row["status"] in ("EARLIER_CURRENT_REQUIRES_PASS",
                                         "EARLIER_CURRENT_REQUIRES_ALL_THREE_PASS")
                   and F.equal(B.content_pin(row["source"]), earlier[row["module"]]),
                   "Earlier proposed source remains conditional")
        legacy_earlier = closure.get("earlier", [])
        B.need(type(legacy_earlier) is list
               and len({x["module"] for x in legacy_earlier}) == len(legacy_earlier),
               "Unique original incoming-repair predecessor bindings")
        for row in legacy_earlier:
            B.need(row["module"] in earlier and B.strings(row["imports"])
                   and F.equal(B.content_pin(row["source"]), earlier[row["module"]])
                   and row["status"] == "CURRENT_EARLIER_REQUIRES_ALL_THREE_PASS"
                   and row["object"] is None, "Earlier incoming repair is not an accepted object")
        if "standard_imports" in closure:
            B.need(B.strings(closure["standard_imports"])
                   and set(closure["standard_imports"]) <= {"Std", "Lean"},
                   "Exact standard-library metadata, not a new source execution")
        seen = set()
        for row in imports:
            name, kind = row["module"], row["kind"]
            B.need(type(row) is dict and set(row) == {"module", "source", "object", "kind"}
                   and B.module(name) and name not in seen, "Unique complete original import binding")
            seen.add(name)
            observed = B.content_pin(row["source"])
            if kind == "ACCEPTED149":
                B.need(name in names and F.equal(observed, B.content_pin(accepted[name]["source"]))
                       and F.equal(B.content_pin(row["object"]), B.content_pin(accepted[name]["object"])),
                       "Accepted import joins its exact original source/object tuple")
            elif kind == "EARLIER_CURRENT":
                B.need(name in prior_names and F.equal(observed, earlier[name]) and row["object"] is None,
                       "Earlier current-at-original input has no inferred object")
            else:
                B.need(kind in ("PENDING150", "PENDING151", "PENDING152")
                       and name in pending and F.equal(observed, B.content_pin(pending[name]["source"]))
                       and row["object"] is None, "Pending original import remains unaccepted")
                required = {"PENDING150": "PENDING_ORIGINAL150_EVIDENCE_REQUIRES_PASS",
                            "PENDING151": "PENDING_NATIVE151_REQUIRES_ALL_THREE_PASS",
                            "PENDING152": "PENDING_SOURCE_API_AND_NATIVE152"}
                B.need(pending[name]["status"] == required[kind], "Exact original pending version scope")
        earlier[module] = source
    B.need(union == set(accepted), "No accepted-provider metadata omitted from selected closures")
    current = value.get("current_sources", [])
    B.need(F.equal(current, c["current_sources"]), "Exact original incoming-source array")
    if current:
        B.need([x["module"] for x in current] == list(earlier)
               and all(F.equal(B.content_pin(x["source"]), earlier[x["module"]]) for x in current),
               "Original incoming-source and closure identities agree")
    for key in ("native_calls", "native_invocations"):
        if key in value:
            P.required_zero(value, (key,), "The original provider packet performs no native call")
    return {"historical_provider_records": len(providers), "historical_pending_records": pending_records,
            "historical_target_closures": len(closures), "original_locator_kinds": locator_counts,
            "complete_embedded_text_inverses": G.embedded_text_bindings(value),
            "historical_ledger_lacks_sha256": False, "original_status_claims_only": True,
            "pending_or_failed_versions_not_promoted": True, "provider_execution_credit": 0}


def verify_archive_plan(value, binding):
    c = binding["constraints"]
    guard = c["guard"]
    B.need(type(guard) is int and guard in (37, 38)
           and value["schema"] == f"P196_ORIGINAL{guard}_ARCHIVE_RECOVERY_MANIFEST_V1"
           and value["status"] == "EVIDENCE_ONLY_NO_NATIVE_REEXECUTION"
           and value["repository"] == "taco-jpg/p196-algorithm",
           "Only the two exact original archive-recovery metadata records")
    for key in ("original", "artifact", "known_blob_authority", "required_members", "limits", "scope"):
        B.need(F.equal(value[key], c[key]), "Complete original archive plan field: " + key)
    original, artifact, limits = value["original"], value["artifact"], value["limits"]
    for key in ("run_id", "job_id", "attempt", "run_number"):
        B.need(type(original[key]) is int and original[key] > 0, "Typed original run metadata")
    for key in ("activation_commit", "stage_commit"):
        B.need(B.digest(original[key], 40), "Exact original commit metadata")
    for key in ("terminal_run", "terminal_jobs", "terminal_artifacts"):
        B.content_pin(original[key])
    if guard == 37:
        B.need("log_transport_failures" in original and "original_decoded_log_requested" not in original,
               "Original37 retains its failed log transport record")
        B.content_pin(original["log_transport_failures"])
    else:
        B.need("log_transport_failures" not in original
               and original.get("original_decoded_log_requested") is False,
               "Original38 records no decoded-log request")
    B.need(type(artifact["id"]) is int and artifact["id"] > 0
           and type(artifact["size_in_bytes"]) is int and artifact["size_in_bytes"] > 0
           and artifact["workflow_run"]["id"] == original["run_id"]
           and artifact["workflow_run"]["head_sha"] == original["activation_commit"]
           and artifact["workflow_run"]["repository_id"] == 1417407400
           and artifact["workflow_run"]["head_repository_id"] == 1417407400
           and artifact["expired"] is False
           and type(artifact["digest"]) is str and artifact["digest"].startswith("sha256:")
           and B.digest(artifact["digest"][7:], 64), "Historical artifact metadata identity")
    base = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(artifact["id"])
    B.need(artifact["url"] == base and artifact["archive_download_url"] == base + "/zip",
           "Literal historical endpoint strings are metadata only")
    B.need(F.equal(limits, {"archive_bytes": artifact["size_in_bytes"], "member_count": 5000,
                           "member_bytes": 67108864, "total_uncompressed_bytes": 536870912,
                           "tree_json_bytes": 3000000}), "Unchanged original archive plan bounds")
    scope = value["scope"]
    B.need(type(scope["archive_acquisitions_max"]) is int and scope["archive_acquisitions_max"] == 1
           and scope["repository_blob_and_tree_preservation_only"] is True
           and scope["original_observer_mode"] == "COMPLETE_ORIGINAL_BYTES"
           and scope["original_decoded_log_acquired"] is False,
           "Archive planning does not establish actual acquisition or decoded-log custody")
    P.required_zero(scope, ("source_provider_type_compiler_invocations",
                            "old_original_endpoint_requests", "git_ref_changes"),
                    "No original plan grants native, endpoint or ref activity")
    names = value["required_members"]
    B.need(B.strings(names) and len(names) == 10 and len(set(names)) == 10
           and all(B.safe_path(x) and "/" not in x for x in names), "Exact finite required member names")
    known = value["known_existing_blobs"]
    B.need(type(known) is list and len(known) == c["known_blob_count"], "Complete known-blob metadata domain")
    seen = set()
    for row in known:
        identity = exact_pin(row)
        B.need(identity["git_blob"] not in seen, "Unique known original blob identity")
        seen.add(identity["git_blob"])
    return {"historical_required_archive_members": len(names), "historical_known_blob_records": len(known),
            "archive_plan_only": True, "archive_crcs_verified": False,
            "original_archive_acquired_by_this_inspection": False,
            "historical_artifact_id": artifact["id"], "historical_artifact_bytes": artifact["size_in_bytes"]}


def verify_inverse(value, binding, dependencies, raws):
    c = binding["constraints"]
    B.need(value["schema"] == "P196_GUARD37_COMPLETE_STRUCTURED_DATA_INVERSE_V1"
           and value["name"] == "manifest" and value["forward_exact"] is True
           and value["reverse_exact"] is True and value["execution"] is False,
           "Exact original manifest data inverse, without execution")
    B.need(F.equal(B.content_pin(value["before"]), c["before"])
           and F.equal(B.content_pin(value["after"]), c["after"])
           and F.equal(B.content_pin(value["codec"]), c["codec"])
           and F.equal(c["codec"], INVERSE_CODEC)
           and value["serialization"] == c["serialization"],
           "Whole original endpoints and literal shared data codec")
    before, after = dependencies["before"], dependencies["after"]
    B.need(before["schema"] == "P196_ORIGINAL_GUARD36_NATIVE_MANIFEST_V1"
           and after["schema"] == "P196_ORIGINAL_GUARD37_NATIVE_MANIFEST_V1",
           "Exact Guard36 to Guard37 original data boundary")
    rebuilt_after = A.apply_guard32(before, value["changes"], False)
    rebuilt_before = A.apply_guard32(after, value["changes"], True)
    B.need(F.equal(rebuilt_after, after) and F.equal(rebuilt_before, before)
           and A.json_bytes(rebuilt_after) == raws["after"]
           and A.json_bytes(rebuilt_before) == raws["before"]
           and F.equal(B.identity(raws["before"]), c["before"])
           and F.equal(B.identity(raws["after"]), c["after"]),
           "Complete original forward and reverse byte inverses")
    return {"complete_data_forward_inverse": True, "complete_data_reverse_inverse": True,
            "data_before_identity": c["before"], "data_after_identity": c["after"],
            "data_codec_identity": c["codec"], "data_inverse_native_execution": False}


def source_projection(row, index=None):
    B.need(type(row) is dict, "Typed original source row")
    position = row.get("target_index", row.get("index", index))
    audits = row["ordered_audits"] if "ordered_audits" in row else row["audits"]
    return {"module": row["module"], "source": row["source"], "imports": row["imports"],
            "ordered_audits": audits, "target_index": position}


def verify_ffba_dependency(value, dependency, binding):
    c, selection = binding["constraints"], value["source_selection"]
    B.need(dependency["schema"] == c["dependency_schema"]
           and dependency["status"] == c["dependency_status"]
           and F.equal(scalar_fields(dependency), c["dependency_scalar_fields"])
           and F.equal(B.content_pin(selection["authoritative_source_only_selection"]),
                       binding["links"][0]["identity"]), "Exact inactive original FFBA selection")
    raw_rows = dependency[c["dependency_rows_key"]]
    B.need(type(raw_rows) is list and len(raw_rows) == c["source_count"]
           and len(c["source_rows"]) == len(raw_rows), "Complete original selected-source domain")
    reviews = ([x["source_review"] for x in raw_rows] if c["dependency_rows_key"] == "source_order"
               else dependency["source_reviews"])
    B.need(type(reviews) is list and len(reviews) == len(raw_rows)
           and [x["status"] for x in reviews] == c["source_review_statuses"],
           "Exact original source-review and zero-entry distinctions")
    rows = []
    for index, (row, review, expected) in enumerate(zip(raw_rows, reviews, c["source_rows"]), 1):
        B.need(F.equal({key: row[key] for key in expected}, expected)
               and F.equal(B.content_pin(review["source"]), B.content_pin(row["source"])),
               "Every original source, import, predecessor, entry kind and ordered audit")
        projected = source_projection(row, index)
        B.need(type(projected["target_index"]) is int and projected["target_index"] == index,
               "Exact declared or list-ordered original source position")
        for container in (row, review):
            for key in ("native_entries_at_preparation", "original_native_entries", "source_edits"):
                if key in container:
                    P.required_zero(container, (key,), "Source preparation does not perform a native entry")
        rows.append(projected)
    provider = value["provider_policy"]
    if dependency["schema"] == "FFBA_C13_QUARTET_ORIGINAL_K7_FIVE_SOURCE_SELECTION_V1":
        B.need(c["source_count"] == 5, "Exact original C13/K7 five-source domain")
        counts = dependency["provider_counts"]
        retained, required, unused = (counts[k] for k in ("copied", "required", "unused"))
        P.required_zero(dependency, ("accepted_provider_compiles", "accepted_provider_replays"),
                        "Original copied providers are not recompiled or replayed")
        P.required_zero(dependency["actions"], ("activation", "binary_acquisition", "native", "ref", "source_entry"),
                        "Original five-source preparation remains inactive")
        B.need(counts["selected"] == 5 and counts["required_union"] == required + 5
               and counts["retained_union"] == retained + 5 and counts["audit_vector"] == [1, 1, 1, 2, 4],
               "Exact conditional five-source counts")
    else:
        B.need(dependency["schema"] == "FFBA_ORIGINAL_K3_FOCUSED_TWO_SOURCE_SELECTION_V1"
               and c["source_count"] == 2 and dependency["activation"] is False,
               "Only the exact inactive K3 two-source domain")
        counts = dependency["counts"]
        retained, required, unused = (counts[k] for k in ("retained_copied", "required_copied", "unused_copied"))
        P.required_zero(dependency, ("current_native_entries", "original_log_endpoint_calls"),
                        "Original two-source preparation performs no entry or log request")
        B.need(counts["selected"] == 2 and counts["selected_edges"] == 1
               and counts["required_union"] == required + 2
               and counts["retained_union"] == retained + 2, "Exact conditional two-source counts")
    B.need(F.equal(counts, c["dependency_counts"])
           and all(type(x) is int and x >= 0 for x in (retained, required, unused))
           and retained == required + unused == provider["total_initial_providers"]
           and required == provider["required_provider_count"]
           and unused == provider["retained_context_only_count"]
           and F.equal(B.content_pin(dependency["provider_catalog"]), B.content_pin(value["provider_catalog"]))
           and F.equal(dependency[c["dependency_edges_key"]], selection["selected_target_dependencies"])
           and F.equal(dependency["audit_vector"], selection["inline_audit_vector"]),
           "Complete copied-provider, selected-edge and audit-vector correspondence")
    if "dependency_graph" in dependency:
        B.need(F.equal(B.content_pin(dependency["dependency_graph"]), B.content_pin(selection["dependency_graph"])),
               "Exact original dependency-graph metadata")
    declared = selection["source_order"]
    B.need(type(declared) is list and len(declared) == len(rows)
           and F.equal([source_projection(row) for row in declared], rows),
           "Every manifest source joins its exact inactive local selection")
    return rows


def verify_continuation(value, selected, binding):
    policy, c = value["zero_entry_continuation_policy"], binding["constraints"]
    B.need(policy["schema"] == "FFBA_C13_QUARTET_AND_ORIGINAL_K7_FIRST_ENTRY_POLICY_V1"
           and F.equal(scalar_fields(policy), c["continuation_scalars"])
           and policy["continued_target_indices"] == c["continued_indices"] == [3]
           and policy["fresh_target_indices"] == c["fresh_indices"] == [1, 2, 4, 5]
           and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
           and policy["source_bytes_unchanged"] is True and policy["original_root_files_preserved"] is True
           and type(policy["maximum_continuation_claims_per_source"]) is int
           and policy["maximum_continuation_claims_per_source"] == 1
           and policy["copied_providers"] == value["provider_policy"]["total_initial_providers"]
           and F.equal(policy["selected_dependency_edges"], value["source_selection"]["selected_target_dependencies"]),
           "The exact historical sole first-compilation proposal grants no present entry")
    P.required_zero(policy, ("accepted_provider_compiles", "accepted_provider_replays", "old_global_file_overwrites"),
                    "No copied replay or original authority overwrite")
    contracts = policy["source_contracts"]
    B.need(type(contracts) is list and len(contracts) == len(c["continuation_contracts"]) == 1,
           "Only original target6 / proposed target3 is a continuation")
    contract, expected, source = contracts[0], c["continuation_contracts"][0], selected[2]
    B.need(F.equal({key: contract[key] for key in expected}, expected)
           and type(contract["current_target_index"]) is int and contract["current_target_index"] == 3
           and type(contract["original_target_index"]) is int and contract["original_target_index"] == 6
           and contract["module"] == source["module"]
           and F.equal(contract["source"], source["source"])
           and F.equal(contract["imports"], source["imports"])
           and F.equal(contract["ordered_audits"], source["ordered_audits"])
           and type(contract["maximum_total_source_native_entries"]) is int
           and contract["maximum_total_source_native_entries"] == 1
           and contract["recursive_continuation"] is False, "Exact original continuation source and bound")
    P.required_zero(contract, ("original_native_entries",), "The original source was unentered")
    original = contract["original_summary_row"]
    B.need(original["module"] == source["module"]
           and F.equal(original["source"], source["source"])
           and original["status"] == "UNENTERED_BLOCKED" and original["original_entry"] is None
           and original["verification_status"] is None and type(original["invocations"]) is int
           and original["invocations"] == 0
           and original["expected_imported_axiom_reports"] == len(source["ordered_audits"])
           and original["expected_public_theorem_audits"] == len(source["ordered_audits"]),
           "A pre-entry dependency stop is neither a mathematical rejection nor a PASS")
    for key in ("original_binding_commit", "original_binding_parent"):
        B.need(B.digest(contract[key], 40), "Typed original authority commit")
    identity, source_pin = B.content_pin(contract["original_binding_identity"]), B.content_pin(source["source"])
    B.need(B.safe_path(contract["original_global_path"])
           and contract["original_global_path"].endswith("/" + source_pin["git_blob"] + ".json")
           and B.safe_path(contract["proposed_once_only_continuation_path"])
           and contract["proposed_once_only_continuation_path"].endswith("/" + source_pin["git_blob"] + ".json")
           and contract["proposed_once_only_continuation_path"] != contract["original_global_path"],
           "Proposed continuation metadata never overwrites the original authority")
    request = contract["original_admission_entry"]["request"]
    B.need(F.equal(B.content_pin(request["content_identity"]), identity)
           and request["path"] == contract["original_global_path"]
           and request["sha_argument_supplied"] is False
           and request["repository_full_name"] == "taco-jpg/p196-algorithm"
           and contract["original_admission_entry"]["source_git_blob"] == source_pin["git_blob"],
           "Exact retained original create-only metadata")
    raw = contract["original_binding_full_utf8"].encode("utf-8")
    B.need(F.equal(B.identity(raw), identity), "Complete original authority byte inverse")
    original_binding = F.strict(raw)
    B.need(original_binding["schema"] == policy["original_binding_schema"]
           and original_binding["module"] == source["module"]
           and F.equal(original_binding["source"], source["source"])
           and F.equal(original_binding["ordered_audits"], source["ordered_audits"])
           and F.equal(original_binding["direct_project_dependency_plan"], contract["original_dependency_plan"])
           and original_binding["global_entry_path"] == contract["original_global_path"],
           "Literal original authority remains below the later copied-parent overlay")
    outcome = contract["Root_adoption_outcome"]
    B.need(outcome["status"] == "UNENTERED_BLOCKED" and outcome["original_entry_present"] is False
           and type(outcome["invocations"]) is int and outcome["invocations"] == 0
           and outcome["module"] == source["module"] and F.equal(outcome["source"], source["source"]),
           "Original blocked disposition does not authorize a current run")
    parents, overlays = contract["current_dependency_plan"], policy["copied_parent_overlays"]
    B.need(type(parents) is list and type(overlays) is list and len(parents) == len(overlays) == 2
           and [x["module"] for x in parents] == source["imports"]
           and [x["module"] for x in overlays] == source["imports"], "Exact two copied-parent overlay domain")
    for parent, overlay in zip(parents, overlays):
        B.need(parent["kind"] == "COPIED_EXACT_PROVIDER"
               and F.equal(B.content_pin(parent["source"]), B.content_pin(overlay["repaired_source"]))
               and F.equal(B.content_pin(parent["object"]), B.content_pin(overlay["original_object"]))
               and overlay["exact_public_contracts_unchanged"] is True,
               "Recorded exact original source/object overlay without current acceptance")
    return None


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
    B.need(type(count) is int and count == expected["source_count"] and count in (2, 5),
           "Only the exact two or five selected original sources")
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
               {"target_index", "module", "dependency_index", "required_status", "source"}
               and type(edge["dependency_index"]) is int and type(edge["target_index"]) is int
               and 1 <= edge["dependency_index"] < edge["target_index"] <= count,
               "Strict forward selected-source dependency")
        parent, child = selected[edge["dependency_index"] - 1], selected[edge["target_index"] - 1]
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
        verify_continuation(value, selected, binding)
    embedded = embedded_text_bindings(value)
    return {"historical_planned_sources": count, "historical_planned_ordered_axioms": sum(audits),
            "historical_manifest_status": value["status"], "historical_continuation_proposal": has_policy,
            "historical_source_identities": [B.content_pin(row["source"]) for row in selected],
            "current_continuation_authority": False, "complete_embedded_text_inverses": embedded}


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
    else:
        B.need(kind == "archive-recovery-metadata", "No unknown selected fixed132 record kind")
        metadata = verify_archive_plan(value, binding)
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
    scope = "exact fixed132 historical bytes, original roles, local links, archive plans and data inverses; no current native authority"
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
                     "role": "fixed132-original-manifest-byte-custody", "status": "verified",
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


# The complete fixed132 inspector above remains literal.
_fixed132_inspect = inspect


def inspect(name, value, rows, *, root, validator_role=None):
    result = _fixed132_inspect(name, value, rows, root=root, validator_role=validator_role)
    if result is not None:
        return result
    import audit_fixed127_manifests as extension
    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)


# Exact fixed179 roles precede older shared-schema dispatch; all earlier code stays literal.
_fixed127_chain_inspect = inspect


def inspect(name, value, rows, *, root, validator_role=None):
    import audit_fixed179_manifests as extension
    if extension.claims(name, value, validator_role):
        return extension.inspect(name, value, rows, root=root, validator_role=validator_role)
    return _fixed127_chain_inspect(name, value, rows, root=root, validator_role=validator_role)
