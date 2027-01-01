"""Strict fixed176 historical manifest admission and complete data inverses.

Only fifteen exact bodies and nineteen original manifest roles are admitted.
Five selection envelopes and three local selection dependencies are read as data.
Frozen source reviews, copied objects and planned calls confer no current result.
"""
import copy
import json
from pathlib import Path
import audit_fixed_original_manifests as B
import audit_fixed99_ffba_manifests as F
import audit_fixed177_manifests as P

DATA_FILE = "fixed176_manifest_bindings.json"
DATA_PIN = json.loads("{\"bytes\":385770,\"sha256\":\"dd0506f68398f2e68bc82cf354b2e722f027c3c83d4c234dd5e6fc758c52d706\",\"git_blob\":\"e560f87e22c27d9e25209beb4cac10012282de22\"}")
DEPENDENCIES = json.loads("{\"audit_fixed_original_manifests.py\":{\"bytes\":31784,\"sha256\":\"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1\",\"git_blob\":\"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7\"},\"audit_fixed99_ffba_manifests.py\":{\"bytes\":42137,\"sha256\":\"121f42d66f284091c404b30982cfcf1a1733fa4bcb683a21069d0513675134bd\",\"git_blob\":\"00d6420b6fc98e18432d55119f73ce764c6273c9\"},\"audit_fixed177_manifests.py\":{\"bytes\":41697,\"sha256\":\"873a5e5dc7cd0653563b8bcf355904aebdd13ad8e715b87bada56bcc1582fc20\",\"git_blob\":\"61a1ffbab46a347ff6e045416a5759c15de1e17e\"}}")
MAX_BODY = 1270677
MAX_TABLE = 540582
MAX_NODES = 200000
MAX_DEPTH = 64
EXPECTED = json.loads("{\"0e1741c32a770d82578ee8306daa698c18bb3b05\":{\"identity\":{\"bytes\":205541,\"sha256\":\"25049e95ebe2797dfd1bce0417b0a73dca1945df6aceab0f33d61807464a82af\",\"git_blob\":\"0e1741c32a770d82578ee8306daa698c18bb3b05\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--0e1741c32a77.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard32/MANIFEST.json\",\"research/checkpoints/494839-original-guard32/original/control_evidence/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD32_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"1f9953a6d643d17d29e23b5b011e3536f467bf0f\":{\"identity\":{\"bytes\":84881,\"sha256\":\"1ba3822e3e223635edc0defcf4924cd5702970714394b7efc9455b6a4aedcd26\",\"git_blob\":\"1f9953a6d643d17d29e23b5b011e3536f467bf0f\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/image-and-obstruction/control-records/manifest--1f9953a6d643.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-nine-six-obstruction-five-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-planned-control\"},\"38fea54e37cf77a77254b45df49447c5b7ed2ab2\":{\"identity\":{\"bytes\":410867,\"sha256\":\"0884dac9ce9f95cb08becfab9e94401769d1f8cb6a452b33296e8c47c6ae6515\",\"git_blob\":\"38fea54e37cf77a77254b45df49447c5b7ed2ab2\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/fresh-cache-manifest--38fea54e37cf.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard30/original/control_evidence/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD30_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-copy-cache\"},\"3cdda462c755b5269a64177c23b18645f9685702\":{\"identity\":{\"bytes\":183833,\"sha256\":\"cd993458f11c6a6669776750b3a43ad7366c9d86b41c04b841b74ae3a97076e7\",\"git_blob\":\"3cdda462c755b5269a64177c23b18645f9685702\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--3cdda462c755.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard31/MANIFEST.json\",\"research/checkpoints/494839-original-guard31/original/control_evidence/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD31_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"4a804cf340a8a729a1ed1d878c048ea7ca989685\":{\"identity\":{\"bytes\":88940,\"sha256\":\"bca1407af47c1b5ae87f299cbc3ae3f19271ed41f165bf1e88d20e1f088de065\",\"git_blob\":\"4a804cf340a8a729a1ed1d878c048ea7ca989685\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/manifest-prepared--4a804cf340a8.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-nine-eleven-five-source-repair-artifact-only/MANIFEST.prepared.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_SOURCE_PEERS_CLOSED_PENDING_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-planned-control\"},\"5fbd6f86ecca59299ff0082ae38cea27217cdd9f\":{\"identity\":{\"bytes\":89124,\"sha256\":\"6b9701d6d7ccf31208cb6a9af48592a16037a372a92d7d75bb0a3a6af3ed8afc\",\"git_blob\":\"5fbd6f86ecca59299ff0082ae38cea27217cdd9f\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/manifest--5fbd6f86ecca.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-nine-eleven-five-source-repair-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-planned-control\"},\"60e7f0389a044b2d81d589cd5fcb8bbc9fa88aa0\":{\"identity\":{\"bytes\":146797,\"sha256\":\"e137f46bfeb25839293222d5d2c159d1a352db59ab0b541bdb58b863a191def8\",\"git_blob\":\"60e7f0389a044b2d81d589cd5fcb8bbc9fa88aa0\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--60e7f0389a04.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard30/MANIFEST.json\",\"research/checkpoints/494839-original-guard30/original/control_evidence/MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD30_NATIVE_MANIFEST_V1\",\"recorded_status\":null,\"kind\":\"guard-control\"},\"66a2db63809323308ea94a49664809734bce9a2e\":{\"identity\":{\"bytes\":118169,\"sha256\":\"8cfa1a2ae1f2e095e4d27e24f88e3b19f0915b2a67e3e4bff1262fb5d4ec7d50\",\"git_blob\":\"66a2db63809323308ea94a49664809734bce9a2e\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/future-rows-and-carry/control-records/manifest-prepared--66a2db638093.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-future-rows-nine-image-carry-five-source-artifact-only/MANIFEST.prepared.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"PREPARED_INACTIVE_REQUIRES_DISTINCT_CONTROL_AND_ROOT_FREEZE\",\"kind\":\"ffba-planned-control\"},\"90d1819ba0557825a22879c1ff8801f979b912bd\":{\"identity\":{\"bytes\":457641,\"sha256\":\"1e1033862cc69ad11a4052ef40d40ebaa963c68f24e94b9d52b475051547922e\",\"git_blob\":\"90d1819ba0557825a22879c1ff8801f979b912bd\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/fresh-cache-manifest--90d1819ba055.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard32/FRESH_CACHE_MANIFEST.json\",\"research/checkpoints/494839-original-guard32/original/control_evidence/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD32_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-copy-cache\"},\"aceb6e4ff242a3d5e8a5391d08321261286a370d\":{\"identity\":{\"bytes\":417161,\"sha256\":\"c99ab5d1057178dc63dd89a6bad2648ea432c083c3851409483645bb23108693\",\"git_blob\":\"aceb6e4ff242a3d5e8a5391d08321261286a370d\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest--aceb6e4ff242.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard31/inverses/MANIFEST.json\"],\"schema\":\"P196_GUARD31_SINGLE_DATA_DOCUMENT_INVERSE_V1\",\"recorded_status\":null,\"kind\":\"guard31-inverse\"},\"b1c2b8d9a5a634ee1732484657397e839bf8a656\":{\"identity\":{\"bytes\":118480,\"sha256\":\"47e7a1de09b3241e8db1c438ecd7598edff367574a130161f2d64e5cc1f69989\",\"git_blob\":\"b1c2b8d9a5a634ee1732484657397e839bf8a656\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/future-rows-and-carry/control-records/manifest--b1c2b8d9a5a6.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-future-rows-nine-image-carry-five-source-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-planned-control\"},\"b2b72eb009311c960cb1e4a098b0443eada10932\":{\"identity\":{\"bytes\":119155,\"sha256\":\"b05012d087afb3008ca7287e63408be4d3a1e9236629a770efae61727518f97e\",\"git_blob\":\"b2b72eb009311c960cb1e4a098b0443eada10932\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/manifest-data--b2b72eb00931.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard32/inverses/MANIFEST_DATA.json\"],\"schema\":\"P196_GUARD32_COMPLETE_STRUCTURED_DATA_INVERSE_V1\",\"recorded_status\":\"COMPLETE_DISABLED_DATA_NO_EXECUTION\",\"kind\":\"guard32-inverse\"},\"c254aee1cff68c01ca5f804adbeec3181ed8986a\":{\"identity\":{\"bytes\":438144,\"sha256\":\"60d5549da9a92be118ce4bedb73864d380054e83d8097d625a6b8cb07116f387\",\"git_blob\":\"c254aee1cff68c01ca5f804adbeec3181ed8986a\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/fresh-cache-manifest--c254aee1cff6.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard31/original/control_evidence/FRESH_CACHE_MANIFEST.json\"],\"schema\":\"P196_ORIGINAL_GUARD31_FRESH_CACHE_V1\",\"recorded_status\":null,\"kind\":\"guard-copy-cache\"},\"d125ae2332009c0c585faf8500b572cee6495e9a\":{\"identity\":{\"bytes\":88750,\"sha256\":\"201c694cc6723f15135792cd045e7f93a727c1ce3784c8b56ff56cac4fb4c1dc\",\"git_blob\":\"d125ae2332009c0c585faf8500b572cee6495e9a\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/manifest--d125ae233200.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-earlier-rows-first-entry-continuation-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_INACTIVE_REQUIRES_EXACT_ACTIVATE_ONLY_CHILD\",\"kind\":\"ffba-planned-control\"},\"f67774fb8f895efe307e79fa302042a50317d328\":{\"identity\":{\"bytes\":92264,\"sha256\":\"30d49d4eec6c32fcd1d31c2f1699cccf4c237f018f6a8ed094a7ac383015c89e\",\"git_blob\":\"f67774fb8f895efe307e79fa302042a50317d328\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/manifest--f67774fb8f89.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-earlier-rows-first-entry-continuation-repair01-artifact-only/MANIFEST.json\"],\"schema\":\"FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1\",\"recorded_status\":\"ROOT_FROZEN_FOR_ONE_EXECUTION\",\"kind\":\"ffba-planned-control\"}}")
NONAUTOMATIC = json.loads("{\"8924af93021c1886dd487271017cb9981975850c\":{\"identity\":{\"bytes\":416285,\"sha256\":\"1a7943f8f2a0b0b54a292d17b1110f79462b0533dc88bb695f5c77a6719da763\",\"git_blob\":\"8924af93021c1886dd487271017cb9981975850c\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--8924af93021c.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard31/inverses/SELECTION.json\"],\"schema\":\"P196_GUARD31_SINGLE_DATA_DOCUMENT_INVERSE_V1\",\"recorded_status\":null},\"925cab7a30efb85eda37234ba588b01185720437\":{\"identity\":{\"bytes\":146681,\"sha256\":\"6d648b4282dff026671924029d489cdd3563f74010a780bb8a48458e0d3cb3c1\",\"git_blob\":\"925cab7a30efb85eda37234ba588b01185720437\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--925cab7a30ef.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard30/original/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard30/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD30_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_FOURTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"f29ac479aecf34d5487337a8933efcb870595f50\":{\"identity\":{\"bytes\":183717,\"sha256\":\"be6a38d8b35dd475a84222e172ab4de01d163c756be29fda6f5dfac68bdb4939\",\"git_blob\":\"f29ac479aecf34d5487337a8933efcb870595f50\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--f29ac479aecf.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard31/original/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard31/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD31_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_FOURTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"f2d8fb0994021b66f21580faaa7a2d9542a24487\":{\"identity\":{\"bytes\":118516,\"sha256\":\"7808939c4bbc8f73126a57b7a2a28fce494d89e19b95746e4ada1d1f55de63ef\",\"git_blob\":\"f2d8fb0994021b66f21580faaa7a2d9542a24487\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection-data--f2d8fb099402.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard32/inverses/SELECTION_DATA.json\"],\"schema\":\"P196_GUARD32_COMPLETE_STRUCTURED_DATA_INVERSE_V1\",\"recorded_status\":\"COMPLETE_DISABLED_DATA_NO_EXECUTION\"},\"ffb6f4c218599a1a261cbb40a3eae13953fc1b63\":{\"identity\":{\"bytes\":205426,\"sha256\":\"16aac4ec29e42c0ea5e2493c1a54206813333bab869c3b1b4b6547ecb684a7aa\",\"git_blob\":\"ffb6f4c218599a1a261cbb40a3eae13953fc1b63\"},\"canonical_path\":\"research/automata/closed-safe-dfa/arithmetic-guard/stock-lineage-and-contact/control-records/selection--ffb6f4c21859.json\",\"original_roles\":[\"research/checkpoints/494839-original-guard32/original/control_evidence/SELECTION.json\",\"research/checkpoints/494839-original-guard32/SELECTION.json\"],\"schema\":\"P196_ORIGINAL_GUARD32_EXACT_SELECTION_V1\",\"recorded_status\":\"FIXED_SEVENTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY\"},\"c93374a4a6d0f18f2835bd03b428de1532678db6\":{\"identity\":{\"bytes\":27946,\"sha256\":\"8be432b215a4204d05fb4a5d4afd6a0f0741a5ed9cd05bf35f8df373c65c9678\",\"git_blob\":\"c93374a4a6d0f18f2835bd03b428de1532678db6\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/image-and-obstruction/control-records/source-selection--c93374a4a6d0.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-nine-six-obstruction-five-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_NINE_SIX_OBSTRUCTION_FIVE_SOURCE_SELECTION_V1\",\"recorded_status\":\"SOURCE_PEER_CLOSED_PREPARED_INACTIVE_NATIVE_PENDING\"},\"4495175c264779fd20f618d03db2e708ff1c41bd\":{\"identity\":{\"bytes\":33096,\"sha256\":\"3adde28e4161800f48a9a20503f9c8b5f47966f3b35f087a8ff0653bcfadf4e2\",\"git_blob\":\"4495175c264779fd20f618d03db2e708ff1c41bd\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/padded-original-transfer/control-records/source-selection--4495175c2647.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-head13-nine-eleven-five-source-repair-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_HEAD13_NINE_ELEVEN_FRESH_FIVE_SOURCE_ONLY_SELECTION_V1\",\"recorded_status\":\"PREPARED_SOURCE_ONLY_ALL_DISTINCT_SOURCE_PEERS_CLOSED\"},\"cb20725ba8ab2c8d56baf0ef3de867b5d76f94e4\":{\"identity\":{\"bytes\":45460,\"sha256\":\"b0f93924641e71b580156479909ebfe0ddad3b71ba51aa08a95ff277cd1f994e\",\"git_blob\":\"cb20725ba8ab2c8d56baf0ef3de867b5d76f94e4\"},\"canonical_path\":\"research/boundaries/uniform-caps/left-tail/future-rows-and-carry/control-records/source-selection--cb20725ba8ab.json\",\"original_roles\":[\"research/checkpoints/ffba-left-tail-verified52/root361-future-rows-nine-image-carry-five-source-artifact-only/SOURCE_SELECTION.json\"],\"schema\":\"FFBA_FUTURE_ROWS_IMAGE_CARRY_FIVE_SELECTION_V1\",\"recorded_status\":\"SOURCE_ONLY_FIXED_FIVE_FRESH_TARGETS_NATIVE_PENDING\"}}")
ROLE_BODIES = {role: blob for blob, row in EXPECTED.items() for role in row["original_roles"]}
EXCLUSIVE_SCHEMAS = {f"P196_ORIGINAL_GUARD{n}_{kind}_V1"
                     for n in (30, 31, 32) for kind in ("NATIVE_MANIFEST", "FRESH_CACHE")}
STRUCTURED_SCHEMA = "P196_GUARD32_COMPLETE_STRUCTURED_DATA_INVERSE_V1"
_TABLE = None

def exact_pin(value):
    B.need(type(value) is dict and set(value) == {"bytes", "git_blob", "sha256"}
           and type(value["bytes"]) is int and 0 <= value["bytes"] <= MAX_BODY
           and type(value["git_blob"]) is str and B.digest(value["git_blob"], 40)
           and type(value["sha256"]) is str and B.digest(value["sha256"], 64),
           "Exact bounded local content identity")
    return value


def encoding_census(value):
    nodes, maximum_depth = 0, 0
    def walk(item, depth):
        nonlocal nodes, maximum_depth
        nodes += 1
        maximum_depth = max(maximum_depth, depth)
        B.need(nodes <= MAX_NODES and depth <= MAX_DEPTH, "Complete encoded data bound")
        if type(item) is dict:
            B.need(all(type(key) is str for key in item), "String data-object keys")
            for child in item.values():
                walk(child, depth + 1)
        elif type(item) is list:
            for child in item:
                walk(child, depth + 1)
        elif type(item) is int:
            B.need(F.integer(item, -9007199254740991), "Exact finite data integer")
        elif type(item) is float:
            F.scan(item)
        else:
            B.need(item is None or type(item) in (str, bool), "Finite JSON data primitive")
    walk(value, 0)
    return {"nodes": nodes, "maximum_depth": maximum_depth}


def typed_census(value):
    # In this exact schema, patch.fields contains operations named after JSON
    # fields. Those operation dictionaries are not payload identity records.
    if type(value) is dict and value.get("schema") == STRUCTURED_SCHEMA:
        return F.scan({key: child for key, child in value.items() if key != "patch"})
    return F.scan(value)


def load_object(root, name, pin):
    exact_pin(pin)
    raw = B.read_regular(root, name, pin["bytes"])
    B.need(F.equal(B.identity(raw), pin), "Whole selected historical body changed: " + name)
    value = F.strict(raw)
    B.need(type(value) is dict, "Historical JSON object required")
    encoding_census(value)
    typed_census(value)
    return value, raw


def validate_record(row, expected):
    keys = {"identity", "canonical_path", "original_roles", "schema", "recorded_status",
            "automatic_manifest_admission", "top_level_fields", "metadata_census",
            "encoding_census", "field_pins"}
    automatic = expected["identity"]["git_blob"] in EXPECTED
    B.need(type(row) is dict and set(row) == keys | ({"kind", "constraints", "links"} if automatic else set()),
           "Exact finite binding field domain")
    B.need(F.equal({key: row[key] for key in expected}, expected)
           and row["automatic_manifest_admission"] is automatic
           and B.safe_path(row["canonical_path"])
           and type(row["original_roles"]) is list
           and all(B.safe_path(role) for role in row["original_roles"]),
           "Exact current path, original roles and payload tuple")
    exact_pin(row["identity"])
    fields = row["top_level_fields"]
    B.need(type(fields) is list and fields == sorted(set(fields))
           and all(type(key) is str for key in fields)
           and type(row["field_pins"]) is dict and set(row["field_pins"]) == set(fields),
           "Every complete original top-level field is bound")
    for pin in row["field_pins"].values():
        exact_pin(pin)
    for key, domain in (("metadata_census", {"nodes", "maximum_depth", "complete_identities"}),
                        ("encoding_census", {"nodes", "maximum_depth"})):
        census = row[key]
        B.need(type(census) is dict and set(census) == domain
               and all(F.integer(x) for x in census.values())
               and 1 <= census["nodes"] <= MAX_NODES and census["maximum_depth"] <= MAX_DEPTH,
               "Unchanged complete metadata bounds")
    if automatic:
        B.need(type(row["constraints"]) is dict and type(row["links"]) is list,
               "Typed original constraints and local dependency list")
        labels = set()
        for dep in row["links"]:
            B.need(type(dep) is dict and set(dep) ==
                   {"label", "identity", "canonical_path", "schema", "original_paths"},
                   "Exact local dependency fields")
            blob = exact_pin(dep["identity"])["git_blob"]
            target = EXPECTED.get(blob, NONAUTOMATIC.get(blob))
            B.need(target is not None and F.equal(dep["identity"], target["identity"])
                   and dep["canonical_path"] == target["canonical_path"]
                   and dep["schema"] == target["schema"]
                   and type(dep["label"]) is str and dep["label"] not in labels
                   and type(dep["original_paths"]) is dict
                   and set(dep["original_paths"]) == set(row["original_roles"])
                   and all(path in target["original_roles"] for path in dep["original_paths"].values()),
                   "Every original/current dependency is a separately exact local body")
            labels.add(dep["label"])
    return row


def validate_table(value):
    B.need(type(value) is dict and set(value) ==
           {"schema", "selection", "manifests", "nonautomatic", "local_dependencies", "qualification"}
           and value["schema"] == "p196.fixed176.historical-manifest-bindings.v1",
           "Exact fixed176 sidecar schema")
    selection = value["selection"]
    B.need(type(selection) is dict and set(selection) == {
        "candidate", "original_locator", "actual_membership", "dependency_routes",
        "automatic_bodies", "automatic_original_roles", "nonautomatic_bodies",
        "nonautomatic_original_roles", "local_selection_dependencies"},
        "Exact fixed176 selection fields")
    for key, count in (("automatic_bodies", 15), ("automatic_original_roles", 19),
                       ("nonautomatic_bodies", 5), ("nonautomatic_original_roles", 8),
                       ("local_selection_dependencies", 3)):
        B.need(type(selection[key]) is int and selection[key] == count, "Exact finite count: " + key)
    candidate = selection["candidate"]
    B.need(type(candidate) is dict
           and candidate["commit"] == "24b78295abf69e33ad9ac9c5fb5c139abab1cf0c"
           and candidate["tree"] == "eef7ddcf44c88006afaf8547b35700ac0df862ac"
           and F.equal(candidate["parents"], ["09ba20ed4e311a3aff58ee99c63c56d46b18230f",
                                               "ce08eb9466dc1d27410cab103b4538002ee421b9"])
           and all(type(candidate[key]) is int for key in ("files", "A", "M", "D"))
           and (candidate["files"], candidate["A"], candidate["M"], candidate["D"])
           == (124126, 2252, 0, 0), "Exact existing actual membership candidate")
    for key in ("original_locator", "actual_membership", "dependency_routes"):
        exact_pin(selection[key])
    result = {}
    for key, count in (("manifests", 15), ("nonautomatic", 5), ("local_dependencies", 3)):
        rows = value[key]
        B.need(type(rows) is list and len(rows) == count, "Complete selected record list")
        for row in rows:
            blob = exact_pin(row["identity"])["git_blob"]
            expected = EXPECTED.get(blob) if key == "manifests" else NONAUTOMATIC.get(blob)
            B.need(expected is not None and blob not in result, "No duplicate or unknown original body")
            result[blob] = validate_record(row, expected)
    B.need(set(result) == set(EXPECTED) | set(NONAUTOMATIC), "Whole fifteen plus eight local body domain")
    return result


def bindings():
    global _TABLE
    if _TABLE is None:
        base = Path(__file__).resolve().parent
        for name, pin in DEPENDENCIES.items():
            raw = B.read_regular(base, name, pin["bytes"])
            B.need(F.equal(B.identity(raw), pin), "Pinned strict dependency changed: " + name)
        raw = B.read_regular(base, DATA_FILE, MAX_TABLE)
        B.need(F.equal(B.identity(raw), DATA_PIN), "Whole fixed176 table changed")
        _TABLE = validate_table(F.strict(raw))
    return _TABLE


def compare_record(value, binding):
    B.need(type(value) is dict and value.get("schema") == binding["schema"]
           and value.get("status") == binding["recorded_status"]
           and sorted(value) == binding["top_level_fields"]
           and F.equal(typed_census(value), binding["metadata_census"])
           and F.equal(encoding_census(value), binding["encoding_census"]),
           "Complete original schema, status, field domain and typed census")
    for key, pin in binding["field_pins"].items():
        B.need(F.equal(B.identity(F.canonical(value[key])), pin),
               "Complete original field identity: " + key)


def local_dependencies(root, name, role, binding, table):
    current = name == binding["canonical_path"]
    B.need(current or name == role, "Only the exact current or original source-view path")
    values, raw_values, receipts = {}, {}, []
    for dep in binding["links"]:
        path = dep["canonical_path"] if current else dep["original_paths"][role]
        value, raw = load_object(root, path, dep["identity"])
        compare_record(value, table[dep["identity"]["git_blob"]])
        values[dep["label"]], raw_values[dep["label"]] = value, raw
        receipts.append({"path": path, "identity": B.identity(raw),
                         "historical_local_dependency_only": True,
                         "automatic_manifest_admission": False})
    return values, raw_values, receipts


def verify_guard_control(value, binding, dependencies):
    expected = binding["constraints"]
    guard, counts = expected["guard"], value["counts"]
    B.need(type(guard) is int and guard in (30, 31, 32)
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
    B.need(type(sources) is list and len(sources) == n and n == (17 if guard == 32 else 14)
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
    B.need(type(guard) is int and guard in (30, 31, 32)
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
    B.need(type(fresh) is list and len(fresh) == {30: 2, 31: 1, 32: 4}[guard]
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



def json_bytes(value):
    raw = (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode("utf-8")
    B.need(len(raw) <= MAX_BODY, "Complete reconstructed JSON body bound")
    return raw


def data_path(value):
    B.need(type(value) is list and len(value) <= MAX_DEPTH
           and all((type(part) is str and bool(part)) or
                   (type(part) is int and 0 <= part <= MAX_NODES) for part in value),
           "Exact typed JSON data path")
    return tuple(value)


def child_at(value, path):
    current = value
    for part in path:
        if type(current) is dict:
            B.need(type(part) is str and part in current, "Present data-object path")
        else:
            B.need(type(current) is list and type(part) is int and 0 <= part < len(current),
                   "Present data-array path")
        current = current[part]
    return current


def patch_state(value):
    B.need(type(value) is dict and type(value.get("present")) is bool
           and set(value) == ({"present", "value"} if value["present"] else {"present"}),
           "Exact present/absent JSON edit state")
    if value["present"]:
        F.scan(value["value"])
    return value


def apply_guard31(value, envelope, reverse=False):
    B.need(type(reverse) is bool and envelope["schema"] == "P196_GUARD31_SINGLE_DATA_DOCUMENT_INVERSE_V1"
           and envelope["coordinate_system"] ==
           "Disjoint JSON value edits, followed by recorded object-key order restoration; serialize JSON.stringify(value,null,2) plus LF."
           and envelope["forward_reverse_byte_exact"] is True, "Exact Guard31 inverse encoding")
    edits, regions = envelope["edits"], envelope["key_order_regions"]
    B.need(type(edits) is list and 0 < len(edits) <= 872
           and type(regions) is list and len(regions) <= 20, "Exact finite Guard31 inverse limits")
    paths, unique_paths = [], set()
    for edit in edits:
        B.need(type(edit) is dict and set(edit) == {"path", "before", "after"}, "Exact disjoint edit")
        path = data_path(edit["path"])
        B.need(path and path not in unique_paths, "Unique non-root edit path")
        paths.append(path)
        unique_paths.add(path)
        for key in ("before", "after"):
            patch_state(edit[key])
    for path in paths:
        B.need(all(path[:end] not in unique_paths for end in range(1, len(path))),
               "No overlapping parent/child JSON edit")
    source_key, target_key = ("after", "before") if reverse else ("before", "after")
    region_paths = set()
    for region in regions:
        B.need(type(region) is dict and set(region) == {"path", "before", "after"},
               "Exact object-order restoration record")
        path = data_path(region["path"])
        B.need(path not in region_paths, "Unique object-order region")
        region_paths.add(path)
        for key in ("before", "after"):
            keys = region[key]
            B.need(type(keys) is list and all(type(k) is str for k in keys)
                   and len(keys) == len(set(keys)), "Exact unique object-key order")
        original = child_at(value, path)
        B.need(type(original) is dict and list(original) == region[source_key],
               "Original object-key order is mandatory")
    out = copy.deepcopy(value)
    for edit, path in zip(edits, paths):
        parent, key = child_at(out, path[:-1]), path[-1]
        before, after = edit[source_key], edit[target_key]
        if type(parent) is dict:
            B.need(type(key) is str and (key in parent) is before["present"], "Exact data-field presence")
        else:
            B.need(type(parent) is list and type(key) is int and 0 <= key < len(parent)
                   and before["present"] and after["present"],
                   "Guard31 retains array length and edits existing indices only")
        if before["present"]:
            B.need(F.equal(parent[key], before["value"]), "Whole disjoint edit before-value")
        if after["present"]:
            parent[key] = copy.deepcopy(after["value"])
        else:
            del parent[key]
    for region in regions:
        path = tuple(region["path"])
        current = child_at(out, path)
        keys = region[target_key]
        B.need(type(current) is dict and set(current) == set(keys),
               "Every changed object retains exactly its recorded fields")
        ordered = {key: current[key] for key in keys}
        if path:
            child_at(out, path[:-1])[path[-1]] = ordered
        else:
            out = ordered
    F.scan(out)
    return out


def apply_guard32(value, delta, reverse=False, depth=0, budget=None):
    if budget is None:
        budget = [0]
    budget[0] += 1
    B.need(type(reverse) is bool and depth <= MAX_DEPTH and budget[0] <= MAX_NODES,
           "Finite structured data inverse")
    if delta is None:
        return copy.deepcopy(value)
    B.need(type(delta) is dict and type(delta.get("op")) is str, "Typed structured patch operation")
    op = delta["op"]
    if op == "replace":
        B.need(set(delta) == {"op", "before", "after"}, "Exact replacement fields")
        old, new = (delta["after"], delta["before"]) if reverse else (delta["before"], delta["after"])
        F.scan(old)
        F.scan(new)
        B.need(F.equal(value, old), "Complete structured replacement preimage")
        return copy.deepcopy(new)
    if op == "object":
        B.need(set(delta) == {"op", "before_keys", "after_keys", "fields"}
               and type(value) is dict and type(delta["fields"]) is dict, "Exact structured object")
        before, after = delta["before_keys"], delta["after_keys"]
        for keys in (before, after):
            B.need(type(keys) is list and all(type(k) is str for k in keys)
                   and len(keys) == len(set(keys)), "Unique complete object-key order")
        source, target = (after, before) if reverse else (before, after)
        B.need(list(value) == source and set(delta["fields"]) <= set(before) | set(after),
               "Complete object source keys and patch domain")
        out = {}
        for key in set(before) | set(after):
            child = delta["fields"].get(key)
            if key not in before:
                B.need(type(child) is dict and set(child) == {"op", "value"} and child["op"] == "added",
                       "Exactly one explicit added field")
                F.scan(child["value"])
                if reverse:
                    B.need(F.equal(value[key], child["value"]), "Added field reverse preimage")
                else:
                    out[key] = copy.deepcopy(child["value"])
            elif key not in after:
                B.need(type(child) is dict and set(child) == {"op", "value"} and child["op"] == "removed",
                       "Exactly one explicit removed field")
                F.scan(child["value"])
                if reverse:
                    out[key] = copy.deepcopy(child["value"])
                else:
                    B.need(F.equal(value[key], child["value"]), "Removed field preimage")
            else:
                B.need(child is None or child.get("op") not in {"added", "removed"},
                       "Existing fields cannot masquerade as insertions or deletions")
                out[key] = apply_guard32(value[key], child, reverse, depth + 1, budget)
        B.need(set(out) == set(target), "No object field omitted or invented")
        return {key: out[key] for key in target}
    B.need(op == "array" and set(delta) ==
           {"op", "before_length", "after_length", "items", "removed"}, "Only the exact array encoding")
    before, after, items, removed = (delta[k] for k in ("before_length", "after_length", "items", "removed"))
    B.need(type(before) is int and type(after) is int and 0 <= before <= MAX_NODES and 0 <= after <= MAX_NODES
           and type(value) is list and len(value) == (after if reverse else before)
           and type(items) is list and len(items) == after and type(removed) is list,
           "Complete finite array dimensions")
    used, deleted = set(), set()
    for item in items:
        B.need(type(item) is dict and set(item) in ({"added"}, {"from", "change"}),
               "Exact selected or added array item")
        if "from" in item:
            index = item["from"]
            B.need(type(index) is int and 0 <= index < before and index not in used, "Unique prior array index")
            used.add(index)
        else:
            F.scan(item["added"])
    for item in removed:
        B.need(type(item) is dict and set(item) == {"index", "value"}, "Exact removed array item")
        index = item["index"]
        B.need(type(index) is int and 0 <= index < before and index not in used and index not in deleted,
               "Unique disjoint removed array index")
        deleted.add(index)
        F.scan(item["value"])
    B.need(used | deleted == set(range(before)), "Every original array item remains accounted for")
    if reverse:
        marker = object()
        out = [marker] * before
        for index, item in enumerate(items):
            if "from" in item:
                out[item["from"]] = apply_guard32(value[index], item["change"], True, depth + 1, budget)
            else:
                B.need(F.equal(value[index], item["added"]), "Exact added-array reverse preimage")
        for item in removed:
            out[item["index"]] = copy.deepcopy(item["value"])
        B.need(all(item is not marker for item in out), "Complete array inverse")
        return out
    for item in removed:
        B.need(F.equal(value[item["index"]], item["value"]), "Exact removed-array preimage")
    return [copy.deepcopy(item["added"]) if "added" in item else
            apply_guard32(value[item["from"]], item["change"], False, depth + 1, budget)
            for item in items]


def verify_one_inverse(envelope, before, before_raw, constraints, *, after=None, after_raw=None):
    B.need(envelope["name"] in ("manifest", "selection")
           and envelope["forward_reverse_byte_exact"] is True
           and F.equal(envelope["before"], constraints["before"])
           and F.equal(envelope["after"], constraints["after"])
           and F.equal(B.identity(before_raw), exact_pin(envelope["before"])),
           "Exact complete inverse endpoints")
    if envelope["schema"] == "P196_GUARD31_SINGLE_DATA_DOCUMENT_INVERSE_V1":
        B.need(len(envelope["edits"]) == constraints["edits"]
               and len(envelope["key_order_regions"]) == constraints["key_order_regions"],
               "Exact Guard31 edit and key-order counts")
        forward = apply_guard31(before, envelope)
        backward = apply_guard31(forward, envelope, True)
    else:
        B.need(envelope["schema"] == STRUCTURED_SCHEMA
               and set(envelope) == {"schema", "status", "name", "before", "after", "codec",
                                     "serialization", "patch", "forward_reverse_byte_exact"}
               and envelope["status"] == "COMPLETE_DISABLED_DATA_NO_EXECUTION"
               and F.equal(envelope["codec"], constraints["codec"])
               and envelope["serialization"] == constraints["serialization"],
               "Exact Guard32 data grammar and non-execution status")
        forward = apply_guard32(before, envelope["patch"])
        backward = apply_guard32(forward, envelope["patch"], True)
    F.scan(forward)
    F.scan(backward)
    raw = json_bytes(forward)
    B.need(F.equal(B.identity(raw), exact_pin(envelope["after"]))
           and json_bytes(backward) == before_raw, "Complete byte-exact structured forward and inverse")
    if after is not None:
        B.need(F.equal(forward, after) and raw == after_raw, "Current retained endpoint is the complete inverse result")
    guard = 31 if envelope["schema"].startswith("P196_GUARD31_") else 32
    suffix = "_NATIVE_MANIFEST_V1" if envelope["name"] == "manifest" else "_EXACT_SELECTION_V1"
    B.need(before["schema"] == f"P196_ORIGINAL_GUARD{guard - 1}" + suffix
           and forward["schema"] == f"P196_ORIGINAL_GUARD{guard}" + suffix,
           "The inverse preserves the exact original control or selection role")
    return forward, raw


def verify_inverse(value, binding, dependencies, raws):
    expected = binding["constraints"]
    B.need(value["name"] == expected["name"] == "manifest", "Only the exact original manifest inverse is automatic")
    manifest, manifest_raw = verify_one_inverse(
        value, dependencies["before"], raws["before"], expected,
        after=dependencies.get("after"), after_raw=raws.get("after"))
    selected = dependencies["selection-inverse"]
    second = {"before": expected["selection_before"], "after": expected["selection_after"]}
    if binding["kind"] == "guard31-inverse":
        second.update(edits=expected["selection_edits"],
                      key_order_regions=expected["selection_key_order_regions"])
    else:
        second.update(codec=expected["codec"], serialization=expected["serialization"])
    B.need(selected["name"] == "selection", "Companion inverse remains a nonautomatic selection")
    selection, selection_raw = verify_one_inverse(
        selected, dependencies["selection-before"], raws["selection-before"], second,
        after=dependencies.get("selection-after"), after_raw=raws.get("selection-after"))
    rebuilt = dict(selection)
    del rebuilt["status"]
    rebuilt["schema"] = manifest["schema"]
    rebuilt["selection"] = B.identity(selection_raw)
    B.need(F.equal(rebuilt, manifest), "Both full inverse outputs retain manifest/selection correspondence")
    return {"complete_original_data_inverse": True, "inverse_before": value["before"],
            "inverse_after": value["after"], "inverse_selection_after": selected["after"],
            "data_codec_executed": False,
            "intermediate_guard31_afterimage_not_final_control": binding["kind"] == "guard31-inverse",
            "historical_only_no_source_outcome": True}



def source_projection(row):
    return {key: row[key] for key in ("module", "source", "imports", "ordered_audits", "target_index")}


def verify_ffba_dependency(value, dependency, binding):
    selection = value["source_selection"]
    schema = dependency["schema"]
    B.need(F.equal(selection["authoritative_source_only_selection"], binding["links"][0]["identity"]),
           "Whole exact source-only selection dependency")
    if schema == "FFBA_NINE_SIX_OBSTRUCTION_FIVE_SOURCE_SELECTION_V1":
        B.need(dependency["status"] == "SOURCE_PEER_CLOSED_PREPARED_INACTIVE_NATIVE_PENDING"
               and dependency["activation"] is False and dependency["no_provider_replays"] is True,
               "Inactive exact original obstruction selection")
        P.required_zero(dependency, ("source_entries",), "No source-only compiler entry")
        rows = dependency["ordered_sources"]
        for row in rows:
            P.required_zero(row, ("original_compiler_entries_at_preparation",), "No original preparation entry")
        provider_pin = dependency["copied_provider_catalog"]
        retained, required = dependency["retained_copied_count"], dependency["required_copied_count"]
        edges = dependency["selected_parent_edges"]
    elif schema == "FFBA_HEAD13_NINE_ELEVEN_FRESH_FIVE_SOURCE_ONLY_SELECTION_V1":
        B.need(dependency["status"] == "PREPARED_SOURCE_ONLY_ALL_DISTINCT_SOURCE_PEERS_CLOSED",
               "Inactive exact original repaired-source selection")
        P.required_zero(dependency["execution"], ("accepted_replays", "artifact_payload_acquisitions",
            "original_job_log_endpoint_calls", "provider_compiles", "ref_changes", "source_entries"),
            "Source-only preparation confers no original execution")
        rows = dependency["source_order"]
        for row in rows:
            P.required_zero(row, ("native_entries",), "No source-only compiler entry")
        provider_pin = dependency["provider_catalog"]
        retained, required = dependency["retained_copied_provider_count"], dependency["required_copied_provider_count"]
        edges = dependency["selected_target_dependencies"]
    else:
        B.need(schema == "FFBA_FUTURE_ROWS_IMAGE_CARRY_FIVE_SELECTION_V1"
               and dependency["status"] == "SOURCE_ONLY_FIXED_FIVE_FRESH_TARGETS_NATIVE_PENDING",
               "Only the exact original future-row selection")
        rows = dependency["ordered_sources"]
        provider_pin = dependency["provider_catalog"]
        retained, required = dependency["copied_provider_count"], dependency["required_provider_count"]
        edges = dependency["source_dependency_edges"]
    B.need(type(dependency["source_count"]) is int and dependency["source_count"] == 5
           and type(rows) is list and len(rows) == 5
           and F.equal(provider_pin, value["provider_catalog"])
           and type(retained) is int and type(required) is int
           and retained == value["provider_policy"]["total_initial_providers"]
           and required == value["provider_policy"]["required_provider_count"]
           and F.equal(edges, selection["selected_target_dependencies"])
           and F.equal(dependency["audit_vector"], selection["inline_audit_vector"]),
           "Exact complete dependency counts, source edge list and copied-provider catalog")
    for row in rows:
        B.need(row["source_review"]["status"] == "CLOSED_SOURCE_PEER_NATIVE_PENDING",
               "A source peer is not a native outcome")
    raw_order = selection["source_order"]
    B.need(type(raw_order) is list and len(raw_order) == 5, "Complete five source references")
    if all(type(row) is dict and set(row) == {"bytes", "git_blob", "sha256"} for row in raw_order):
        B.need(F.equal(raw_order, [row["source"] for row in rows]), "Every source pin joins its complete named selection")
    else:
        B.need(F.equal([source_projection(row) for row in raw_order],
                       [source_projection(row) for row in rows]), "Complete original named source correspondence")
    return rows


def verify_continuation(value, selected):
    policy = value["zero_entry_continuation_policy"]
    B.need(policy["schema"] == "FFBA_REPAIR01_HEAD13_EARLIER_ROWS_FIRST_ENTRY_POLICY_V1"
           and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
           and policy["original_root_files_preserved"] is True and policy["source_bytes_unchanged"] is True
           and type(policy["maximum_continuation_claims_per_source"]) is int
           and policy["maximum_continuation_claims_per_source"] == 1
           and type(policy["target_count"]) is int and policy["target_count"] == 1
           and type(policy["total_ordered_audits"]) is int and policy["total_ordered_audits"] == 1,
           "Only the exact original single-source nonrecursive proposal")
    P.required_zero(policy, ("accepted_provider_compiles", "accepted_provider_replays",
                            "old_global_file_overwrites"), "No inherited original source calls")
    policy_raw = (json.dumps(policy, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")
    B.need(F.equal(B.identity(policy_raw), B.content_pin(value["source_selection"]["selected_policy"])),
           "The complete inline policy is the exact separately identified original document")
    contracts = policy["source_contracts"]
    B.need(type(contracts) is list and len(contracts) == len(selected) == 1
           and policy["continued_target_indices"] == [1] and policy["fresh_target_indices"] == []
           and policy["selected_dependency_edges"] == [], "One original continuation; no invented fresh target")
    row, source = contracts[0], selected[0]
    B.need(row["module"] == source["module"]
           and F.equal(B.content_pin(row["source"]), B.content_pin(source["source"]))
           and F.equal(row["ordered_audits"], source["ordered_audits"])
           and F.equal(row["imports"], source["imports"])
           and row["Root_adoption_outcome"]["status"] == "UNENTERED_BLOCKED"
           and row["original_summary_row"]["status"] == "UNENTERED_BLOCKED"
           and row["recursive_continuation"] is False
           and type(row["maximum_total_source_native_entries"]) is int
           and row["maximum_total_source_native_entries"] == 1,
           "The original unentered source remains unentered")
    P.required_zero(row, ("original_native_entries",), "No original source entry invented")
    P.required_zero(row["Root_adoption_outcome"], ("invocations",), "No old adoption invocation invented")
    P.required_zero(row["original_summary_row"], ("invocations",), "No old summary invocation invented")
    raw = row["original_binding_full_utf8"].encode("utf-8")
    B.need(F.equal(B.identity(raw), B.content_pin(row["original_binding_identity"])),
           "Complete original binding-string identity")
    original = F.strict(raw)
    F.scan(original)
    B.need(original["module"] == row["module"]
           and F.equal(B.content_pin(original["source"]), B.content_pin(row["source"]))
           and F.equal(original["ordered_audits"], row["ordered_audits"])
           and original["global_entry_path"] == row["original_global_path"]
           and row["original_global_path"] != row["proposed_once_only_continuation_path"]
           and B.safe_path(row["original_global_path"])
           and B.safe_path(row["proposed_once_only_continuation_path"]),
           "Original bound bytes and proposed continuation remain separate historical data")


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
    B.need(type(count) is int and count == expected["source_count"] and count in (1, 5),
           "Only the exact one or five selected original sources")
    selected = (verify_ffba_dependency(value, dependencies["source-selection"], binding)
                if "source-selection" in dependencies else selection["source_order"])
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
    return {"historical_planned_sources": count, "historical_planned_ordered_axioms": sum(audits),
            "historical_manifest_status": value["status"], "historical_continuation_proposal": has_policy,
            "historical_source_identities": [B.content_pin(row["source"]) for row in selected],
            "current_continuation_authority": False}


def verify_metadata(value, binding, dependencies, raws):
    compare_record(value, binding)
    kind = binding["kind"]
    if kind == "guard-control":
        metadata = verify_guard_control(value, binding, dependencies)
    elif kind == "guard-copy-cache":
        metadata = verify_guard_cache(value, binding, dependencies)
    elif kind in ("guard31-inverse", "guard32-inverse"):
        metadata = verify_inverse(value, binding, dependencies, raws)
    else:
        B.need(kind == "ffba-planned-control", "No unknown selected historical kind")
        metadata = verify_ffba(value, binding, dependencies)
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
    scope = "exact fixed176 historical bytes, original roles, local links and data inverses; no current native authority"
    try:
        B.need(B.safe_path(role) and role in ROLE_BODIES, "An exact original manifest role is mandatory")
        table = bindings()
        binding = table[ROLE_BODIES[role]]
        B.need(name in (role, binding["canonical_path"]), "Exact original or selected current path")
        parsed, raw = load_object(root, name, binding["identity"])
        B.need(F.equal(parsed, value), "Typed parsed value differs from whole original bytes")
        dependencies, dependency_raws, receipts = local_dependencies(root, name, role, binding, table)
        metadata = verify_metadata(parsed, binding, dependencies, dependency_raws)
        current = name == binding["canonical_path"]
        observed = B.identity(raw)
        rows.append({"manifest": name, "declared_path": role, "resolved_path": name,
                     "role": "fixed176-original-manifest-byte-custody", "status": "verified",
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


# The complete fixed176 inspector above remains literal.
_fixed176_inspect = inspect


def inspect(name, value, rows, *, root, validator_role=None):
    result = _fixed176_inspect(name, value, rows, root=root, validator_role=validator_role)
    if result is not None:
        return result
    import audit_fixed210_manifests as extension
    return extension.inspect(name, value, rows, root=root, validator_role=validator_role)
