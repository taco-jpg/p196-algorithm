def guard64(raw,activation):
    require(NATIVE64_PLAN_STATUS=="ROOT_FROZEN_NATIVE64_TERMINAL_CONTINUATION" and
            isinstance(NATIVE64_SELECTION_PIN,dict) and isinstance(NATIVE64_CONTINUATION_PIN,dict) and
            isinstance(NATIVE64_AUTHORITY_PIN,dict) and isinstance(NATIVE64_WORKFLOW_PIN,dict) and
            isinstance(NATIVE64_ARCHIVE_TRANSPORT_PIN,dict) and
            isinstance(NATIVE44_EVIDENCE_COMMIT,str) and
            re.fullmatch(r"[0-9a-f]{40}",NATIVE44_EVIDENCE_COMMIT) is not None,
            "Unactivated63 requires coordinated transport, exact evidence and explicit Root freeze")
    require(NATIVE63_PLAN_STATUS=="ROOT_FROZEN_NATIVE63_TERMINAL_CONTINUATION",
            "Failed63 frozen controls remain exact historical evidence")
    require(NATIVE62_PLAN_STATUS=="ROOT_FROZEN_NATIVE62_TERMINAL_CONTINUATION",
            "Failed62 frozen controls remain exact historical evidence")
    require(NATIVE61_PLAN_STATUS=="ROOT_FROZEN_NATIVE61_TERMINAL_CONTINUATION",
            "Original61 frozen controls remain exact historical evidence")
    require(NATIVE60_PLAN_STATUS=="ROOT_FROZEN_NATIVE60_TERMINAL_CONTINUATION" and
            NATIVE59_PLAN_STATUS=="ROOT_FROZEN_NATIVE59_TERMINAL_CONTINUATION" and
            NATIVE58_PLAN_STATUS=="ROOT_FROZEN_NATIVE58_TERMINAL_CONTINUATION" and
            NATIVE57_PLAN_STATUS=="ROOT_FROZEN_NATIVE57_TERMINAL_CONTINUATION" and
            NATIVE56_PLAN_STATUS=="ROOT_FROZEN_NATIVE56_TERMINAL_CONTINUATION" and
            NATIVE55_PLAN_STATUS=="ROOT_FROZEN_NATIVE55_TERMINAL_CONTINUATION" and
            NATIVE54_PLAN_STATUS=="ROOT_FROZEN_NATIVE54_TERMINAL_CONTINUATION" and
            NATIVE53_PLAN_STATUS=="ROOT_FROZEN_NATIVE53_TERMINAL_CONTINUATION" and
            NATIVE52_PLAN_STATUS=="ROOT_FROZEN_NATIVE52_TERMINAL_CONTINUATION" and
            NATIVE51_PLAN_STATUS=="ROOT_FROZEN_NATIVE51_TERMINAL_CONTINUATION" and
            NATIVE50_PLAN_STATUS=="ROOT_FROZEN_NATIVE50_COORDINATED_PREENTRY_RECOVERY" and
            NATIVE49_PLAN_STATUS=="ROOT_FROZEN_NATIVE49_TERMINAL_CONTINUATION" and
            NATIVE48_PLAN_STATUS=="ROOT_FROZEN_NATIVE48_COORDINATED_PREENTRY_RECOVERY" and
            NATIVE47_PLAN_STATUS=="ROOT_FROZEN_NATIVE47_COORDINATED_PREENTRY_RECOVERY" and
            NATIVE46_PLAN_STATUS=="ROOT_FROZEN_NATIVE46_COORDINATED_PREENTRY_RECOVERY" and
            NATIVE45_PLAN_STATUS=="ROOT_FROZEN_NATIVE45_COORDINATED_PREENTRY_RECOVERY" and
            NATIVE44_PLAN_STATUS=="ROOT_FROZEN_NATIVE44_TERMINAL_CONTINUATION" and
            NATIVE43_PLAN_STATUS=="ROOT_FROZEN_NATIVE43_PREENTRY_RECOVERY" and
            NATIVE42_PLAN_STATUS=="ROOT_FROZEN_NATIVE42_COMPLETE_CONTINUATION" and
            NATIVE41_PLAN_STATUS=="ROOT_FROZEN_NATIVE41_PREENTRY_RECOVERY" and
            NATIVE40_PLAN_STATUS=="ROOT_FROZEN_NATIVE40_PARTIAL",
            "All prior frozen control generations remain immutable historical evidence")
    require(isinstance(NATIVE50_RECORD_PIN,dict) and isinstance(NATIVE50_FILE_INDEX_PIN,dict) and
            type(NATIVE50_ORIGINAL_RUN) is int and NATIVE50_ORIGINAL_RUN==52701461618 and
            type(NATIVE50_ORIGINAL_JOB) is int and NATIVE50_ORIGINAL_JOB==163101623499 and
            NATIVE50_EVIDENCE_COMMIT=="95b8b4e58f0e1f620f7c17baa586854d660a3c3b" and
            NATIVE50_EVIDENCE_ROOT=="research/checkpoints/494839-native50-evidence-52701461618" and
            NATIVE51_PROVIDER_COUNT==917 and NATIVE51_CONSUMED_COUNT==516 and
            isinstance(NATIVE51_REGISTRY_PIN,dict) and isinstance(NATIVE51_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE51_ADOPTION_PIN,dict),
            "Canonical complete50 terminal evidence binds exact917/516 and the adopted original Actual")
    require(isinstance(NATIVE51_RECORD_PIN,dict) and isinstance(NATIVE51_FILE_INDEX_PIN,dict) and
            type(NATIVE51_ORIGINAL_RUN) is int and NATIVE51_ORIGINAL_RUN==52708410306 and
            type(NATIVE51_ORIGINAL_JOB) is int and NATIVE51_ORIGINAL_JOB==163124372550 and
            NATIVE51_EVIDENCE_COMMIT=="3e2c37c2649031d52eb8a81cf1fa6fa29d827b52" and
            NATIVE51_EVIDENCE_ROOT=="research/checkpoints/494839-native51-evidence-52708410306" and
            NATIVE52_PROVIDER_COUNT==923 and NATIVE52_CONSUMED_COUNT==524 and
            isinstance(NATIVE52_REGISTRY_PIN,dict) and isinstance(NATIVE52_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE52_ADOPTION_PIN,dict),
            "Canonical complete51 terminal evidence binds exact923/524 and all six original object adoptions")
    require(isinstance(NATIVE52_RECORD_PIN,dict) and isinstance(NATIVE52_FILE_INDEX_PIN,dict) and
            type(NATIVE52_ORIGINAL_RUN) is int and NATIVE52_ORIGINAL_RUN==52718642861 and
            type(NATIVE52_ORIGINAL_JOB) is int and NATIVE52_ORIGINAL_JOB==163158545526 and
            isinstance(NATIVE52_EVIDENCE_COMMIT,str) and
            re.fullmatch(r"[0-9a-f]{40}",NATIVE52_EVIDENCE_COMMIT) is not None and
            NATIVE52_EVIDENCE_ROOT=="research/checkpoints/494839-native52-evidence-52718642861" and
            NATIVE53_PROVIDER_COUNT==931 and NATIVE53_CONSUMED_COUNT==535 and
            isinstance(NATIVE53_REGISTRY_PIN,dict) and isinstance(NATIVE53_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE53_ADOPTION_PIN,dict),
            "Canonical complete52 terminal evidence binds exact931/535 and all eight original object adoptions")
    require(isinstance(NATIVE53_RECORD_PIN,dict) and isinstance(NATIVE53_FILE_INDEX_PIN,dict) and
            type(NATIVE53_ORIGINAL_RUN) is int and NATIVE53_ORIGINAL_RUN==52729213828 and
            type(NATIVE53_ORIGINAL_JOB) is int and NATIVE53_ORIGINAL_JOB==163194169582 and
            NATIVE53_EVIDENCE_COMMIT=="7099a22c7c250966bc13dfc3e71321f8d310aa36" and
            NATIVE53_EVIDENCE_ROOT=="research/checkpoints/494839-native53-evidence-52729213828" and
            NATIVE54_PROVIDER_COUNT==934 and NATIVE54_CONSUMED_COUNT==542 and
            isinstance(NATIVE54_REGISTRY_PIN,dict) and isinstance(NATIVE54_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE54_ADOPTION_PIN,dict),
            "Canonical complete53 terminal evidence binds exact934/542 and all three original object adoptions")
    require(isinstance(NATIVE54_RECORD_PIN,dict) and isinstance(NATIVE54_FILE_INDEX_PIN,dict) and
            type(NATIVE54_ORIGINAL_RUN) is int and NATIVE54_ORIGINAL_RUN==52740189409 and
            type(NATIVE54_ORIGINAL_JOB) is int and NATIVE54_ORIGINAL_JOB==163231172822 and
            NATIVE54_EVIDENCE_COMMIT=="9f5d148d02b7cbb8334b1698926334fa90ca8e7c" and
            NATIVE54_EVIDENCE_ROOT=="research/checkpoints/494839-native54-evidence-52740189409" and
            NATIVE55_PROVIDER_COUNT==941 and NATIVE55_CONSUMED_COUNT==556 and
            isinstance(NATIVE55_REGISTRY_PIN,dict) and isinstance(NATIVE55_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE55_ADOPTION_PIN,dict),
            "Canonical complete54 terminal evidence binds exact941/556 and all seven original object adoptions")
    require(isinstance(NATIVE55_RECORD_PIN,dict) and isinstance(NATIVE55_FILE_INDEX_PIN,dict) and
            type(NATIVE55_ORIGINAL_RUN) is int and NATIVE55_ORIGINAL_RUN==52752602711 and
            type(NATIVE55_ORIGINAL_JOB) is int and NATIVE55_ORIGINAL_JOB==163273043091 and
            NATIVE55_EVIDENCE_COMMIT=="4b491cb3b58e59ce6c8588e37c451a14a0e2d5c6" and
            NATIVE55_EVIDENCE_ROOT=="research/checkpoints/494839-native55-evidence-52752602711" and
            NATIVE56_PROVIDER_COUNT==959 and NATIVE56_CONSUMED_COUNT==582 and
            isinstance(NATIVE56_REGISTRY_PIN,dict) and isinstance(NATIVE56_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE56_ADOPTION_PIN,dict),
            "Canonical complete55 evidence binds exact959/582 and all eighteen original object adoptions")
    require(isinstance(NATIVE56_RECORD_PIN,dict) and isinstance(NATIVE56_FILE_INDEX_PIN,dict) and
            type(NATIVE56_ORIGINAL_RUN) is int and NATIVE56_ORIGINAL_RUN==52768543251 and
            type(NATIVE56_ORIGINAL_JOB) is int and NATIVE56_ORIGINAL_JOB==163327085508 and
            NATIVE56_EVIDENCE_COMMIT=="d63d85a989daed048869dac5fa3fc4a8e0f8c35c" and
            NATIVE56_EVIDENCE_ROOT=="research/checkpoints/494839-native56-evidence-52768543251" and
            NATIVE57_PROVIDER_COUNT==987 and NATIVE57_CONSUMED_COUNT==621 and
            isinstance(NATIVE57_REGISTRY_PIN,dict) and isinstance(NATIVE57_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE57_ADOPTION_PIN,dict),
            "Canonical complete56 evidence binds exact987/621 and all twenty-eight original object adoptions")
    require(isinstance(NATIVE57_RECORD_PIN,dict) and isinstance(NATIVE57_FILE_INDEX_PIN,dict) and
            type(NATIVE57_ORIGINAL_RUN) is int and NATIVE57_ORIGINAL_RUN==52789659888 and
            type(NATIVE57_ORIGINAL_JOB) is int and NATIVE57_ORIGINAL_JOB==163399286679 and
            NATIVE57_EVIDENCE_COMMIT=="89a6a2216a5f2bd9f2d3757119f909ca485f351a" and
            NATIVE57_EVIDENCE_ROOT=="research/checkpoints/494839-native57-evidence-52789659888" and
            NATIVE58_PROVIDER_COUNT==1006 and NATIVE58_CONSUMED_COUNT==655 and
            isinstance(NATIVE58_REGISTRY_PIN,dict) and isinstance(NATIVE58_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE58_ADOPTION_PIN,dict),
            "Canonical complete57 evidence binds exact1006/655 and all nineteen original object adoptions")
    require(isinstance(NATIVE58_RECORD_PIN,dict) and isinstance(NATIVE58_FILE_INDEX_PIN,dict) and
            type(NATIVE58_ORIGINAL_RUN) is int and NATIVE58_ORIGINAL_RUN==52810526673 and
            type(NATIVE58_ORIGINAL_JOB) is int and NATIVE58_ORIGINAL_JOB==163470809633 and
            NATIVE58_EVIDENCE_COMMIT=="d935d492a8aa1d200a43b9435bc3206af1c9d5cd" and
            NATIVE58_EVIDENCE_ROOT=="research/checkpoints/494839-native58-evidence-52810526673" and
            NATIVE59_PROVIDER_COUNT==1022 and NATIVE59_CONSUMED_COUNT==683 and
            isinstance(NATIVE59_REGISTRY_PIN,dict) and isinstance(NATIVE59_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE59_ADOPTION_PIN,dict) and
            isinstance(NATIVE58_TERMINAL_CUMULATIVE_PIN,dict),
            "Canonical complete58 evidence and separate Std consumption bind exact1022/global683")
    require(isinstance(NATIVE59_RECORD_PIN,dict) and isinstance(NATIVE59_FILE_INDEX_PIN,dict) and
            type(NATIVE59_ORIGINAL_RUN) is int and NATIVE59_ORIGINAL_RUN==52832473395 and
            type(NATIVE59_ORIGINAL_JOB) is int and NATIVE59_ORIGINAL_JOB==163545394901 and
            NATIVE59_EVIDENCE_COMMIT=="e0aed3bcc5829b330a8c22ab462e48fa5f68e684" and
            NATIVE59_EVIDENCE_ROOT=="research/checkpoints/494839-native59-evidence-52832473395" and
            NATIVE60_PROVIDER_COUNT==1038 and NATIVE60_CONSUMED_COUNT==710 and
            isinstance(NATIVE60_REGISTRY_PIN,dict) and isinstance(NATIVE60_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE60_ADOPTION_PIN,dict) and
            isinstance(NATIVE59_TERMINAL_CUMULATIVE_PIN,dict),
            "Canonical complete59 evidence and separate Stock3/Stock4 consumption bind exact1038/global710")
    require(isinstance(NATIVE60_RECORD_PIN,dict) and isinstance(NATIVE60_FILE_INDEX_PIN,dict) and
            type(NATIVE60_ORIGINAL_RUN) is int and NATIVE60_ORIGINAL_RUN==52850415918 and
            type(NATIVE60_ORIGINAL_JOB) is int and NATIVE60_ORIGINAL_JOB==163606354547 and
            NATIVE60_EVIDENCE_COMMIT=="fa3bb725a5b57c7becdfa177a6c09fd45ad4bc38" and
            NATIVE60_EVIDENCE_ROOT=="research/checkpoints/494839-native60-evidence-52850415918" and
            NATIVE61_PROVIDER_COUNT==1053 and NATIVE61_CONSUMED_COUNT==732 and
            isinstance(NATIVE61_REGISTRY_PIN,dict) and isinstance(NATIVE61_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE61_ADOPTION_PIN,dict),
            "Canonical complete60 evidence binds exact1053/global732 with no new stock or provider replay")
    require(isinstance(NATIVE61_RECORD_PIN,dict) and isinstance(NATIVE61_FILE_INDEX_PIN,dict) and
            type(NATIVE61_ORIGINAL_RUN) is int and NATIVE61_ORIGINAL_RUN==52868908296 and
            type(NATIVE61_ORIGINAL_JOB) is int and NATIVE61_ORIGINAL_JOB==163669065132 and
            NATIVE61_EVIDENCE_COMMIT=="307c5cbef01d4efb87a55c9acfbe9dadad518b53" and
            NATIVE61_EVIDENCE_ROOT=="research/checkpoints/494839-native61-evidence-52868908296" and
            NATIVE64_PROVIDER_COUNT==1073 and NATIVE64_CONSUMED_COUNT==756 and
            isinstance(NATIVE64_REGISTRY_PIN,dict) and isinstance(NATIVE64_CUMULATIVE_PIN,dict) and
            isinstance(NATIVE62_ADOPTION_PIN,dict),
            "Canonical complete61 evidence binds exact1073/global756 with all24 original entries consumed")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO and
            os.environ.get("GITHUB_REF_NAME")==CURRENT_NATIVE_BRANCH and
            os.environ.get("GITHUB_EVENT_NAME")=="push" and
            os.environ.get("GITHUB_RUN_ATTEMPT")=="1","Exact repository, current-main push and first attempt")
    require(activation["schema"]=="P196_ROOT_NATIVE64_ACTIVATION_V1" and
            activation["target_git_blobs"]==NATIVE64_TARGETS and
            activation["manifest_sha256"]==sha(raw) and
            activation["root_authorized_original"] is True and
            activation["status"]=="ROOT_ACTIVATE_NATIVE64_TERMINAL_CONTINUATION" and
            activation["selection_pin"]==NATIVE64_SELECTION_PIN and
            activation["continuation_pin"]==NATIVE64_CONTINUATION_PIN and
            activation["archive_input_transport"]==NATIVE64_ARCHIVE_TRANSPORT_PIN,
            "Only the separate exact63 Root activation is current")
    require(time.time()>=NATIVE33_QUOTA_RESET and time.time()>=NATIVE35_QUOTA_RESET,
            "Historical recorded quota windows remain honored")
    head=git("rev-parse","HEAD")
    require(head==os.environ["GITHUB_SHA"],"Current checkout identity")
    require(git("show","-s","--format=%P",head).split()==[activation["expected_plan_parent"]],
            "Exact single prepared parent")
    root=Path(git("rev-parse","--show-toplevel"))
    require(git("diff-tree","--no-commit-id","--name-only","-r",head).splitlines()==
                [str((HERE/"ACTIVATE.json").relative_to(root))],
            "Only the current activation path may change")
    observation=offline_history_observation64(raw,activation,root)
    verify_current_main_evidence_ancestry64(activation,root,observation)
    require(isinstance(NATIVE45_EVIDENCE_COMMIT,str) and
            re.fullmatch(r"[0-9a-f]{40}",NATIVE45_EVIDENCE_COMMIT) is not None,
            "Exact canonical original45 evidence commit")
    require(isinstance(NATIVE46_EVIDENCE_COMMIT,str) and
            re.fullmatch(r"[0-9a-f]{40}",NATIVE46_EVIDENCE_COMMIT) is not None,
            "Exact canonical original46 evidence commit")
    require(NATIVE47_EVIDENCE_COMMIT=="db9636ecba10778f10922c2ba6cbd370687a728d",
            "Exact canonical CP444 original47 evidence commit")
    require(NATIVE48_EVIDENCE_COMMIT=="2acea393d1b163cfd1f2bdbc54c7bfc2235f2e47",
            "Exact canonical CP448 complete original48 terminal-evidence commit")
    custody_raw=get_blob(NATIVE50_HISTORICAL_CUSTODY_PIN);custody=json.loads(custody_raw)
    require(custody["schema"]=="P196_HISTORICAL_FIXED_CONTROL_CUSTODY_INVENTORY_V1" and
            custody["repository"]==REPO and custody["bound_controller"]==NATIVE49_ORIGINAL_CONTROLLER_PIN and
            custody["unique_count"]==len(custody["entries"])==len(NATIVE50_HISTORICAL_INPUT_CUSTODY)==446 and
            [item["pin"] for item in custody["entries"]]==NATIVE50_HISTORICAL_INPUT_CUSTODY and
            len({pin["git_blob"] for pin in NATIVE50_HISTORICAL_INPUT_CUSTODY})==446 and
            custody["total_declared_bytes"]==sum(pin["bytes"] for pin in NATIVE50_HISTORICAL_INPUT_CUSTODY)==127260846 and
            all(pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in NATIVE49_HISTORICAL_INPUT_CUSTODY) and
            NATIVE47_ORIGINAL_ACTIVATION_PIN in NATIVE50_HISTORICAL_INPUT_CUSTODY and
            NATIVE47_ORIGINAL_CONTROLLER_PIN in NATIVE50_HISTORICAL_INPUT_CUSTODY and
            NATIVE47_WORKFLOW_PIN in NATIVE50_HISTORICAL_INPUT_CUSTODY and
            NATIVE47_ORIGINAL_TRANSPORT_SCRIPT_PIN in NATIVE50_HISTORICAL_INPUT_CUSTODY,
            "Complete frozen historical-control custody superset including all four missing47 controls")
    for pin in NATIVE50_HISTORICAL_INPUT_CUSTODY:
        get_blob(pin)
    (OUT/"NATIVE52_HISTORICAL_CONTROL_INVENTORY.json").write_bytes(custody_raw)
    save(OUT/"NATIVE50_HISTORICAL_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE50_HISTORICAL_INPUT_CUSTODY,"inventory":NATIVE50_HISTORICAL_CUSTODY_PIN,"semantic_changes":0,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY) and
            all(pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE50_ORIGINAL_ACTIVATION_PIN,NATIVE50_ORIGINAL_CONTROLLER_PIN,
                NATIVE50_ORIGINAL_MANIFEST_PIN,NATIVE50_ORIGINAL_OBSERVATION_PIN,
                NATIVE50_ORIGINAL_ANCESTRY_PIN,NATIVE50_WORKFLOW_PIN,NATIVE50_AUTHORITY_PIN,
                NATIVE50_ARCHIVE_TRANSPORT_PIN,NATIVE50_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE50_SELECTION_PIN,NATIVE50_CONTINUATION_PIN,NATIVE50_RECORD_PIN,
                NATIVE50_FILE_INDEX_PIN,NATIVE51_REGISTRY_PIN,NATIVE51_CUMULATIVE_PIN,
                NATIVE51_ADOPTION_PIN)),
            "Explicit local custody retains every immediate50 control and complete terminal input")
    for pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE51_ORIGINAL50_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY) and
            all(pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE51_ORIGINAL_ACTIVATION_PIN,NATIVE51_ORIGINAL_CONTROLLER_PIN,
                NATIVE51_ORIGINAL_MANIFEST_PIN,NATIVE51_ORIGINAL_OBSERVATION_PIN,
                NATIVE51_ORIGINAL_ANCESTRY_PIN,NATIVE51_WORKFLOW_PIN,NATIVE51_AUTHORITY_PIN,
                NATIVE51_ARCHIVE_TRANSPORT_PIN,NATIVE51_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE51_SELECTION_PIN,NATIVE51_CONTINUATION_PIN,NATIVE51_RECORD_PIN,
                NATIVE51_FILE_INDEX_PIN,NATIVE52_REGISTRY_PIN,NATIVE52_CUMULATIVE_PIN,
                NATIVE52_ADOPTION_PIN,NATIVE52_MEASURED_REPAIRS_PIN)),
            "Exact local custody retains every immediate51 control, source evidence and current adoption input")
    for pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE52_ORIGINAL51_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY) and
            all(pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE52_ORIGINAL_ACTIVATION_PIN,NATIVE52_ORIGINAL_CONTROLLER_PIN,
                NATIVE52_ORIGINAL_MANIFEST_PIN,NATIVE52_ORIGINAL_OBSERVATION_PIN,
                NATIVE52_ORIGINAL_ANCESTRY_PIN,NATIVE52_WORKFLOW_PIN,NATIVE52_AUTHORITY_PIN,
                NATIVE52_ARCHIVE_TRANSPORT_PIN,NATIVE52_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE52_SELECTION_PIN,NATIVE52_CONTINUATION_PIN,NATIVE52_RECORD_PIN,
                NATIVE52_FILE_INDEX_PIN,NATIVE53_REGISTRY_PIN,NATIVE53_CUMULATIVE_PIN,
                NATIVE53_ADOPTION_PIN,NATIVE53_MEASURED_REPAIRS_PIN)),
            "Exact local custody retains every immediate52 control, source evidence and current adoption input")
    for pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE53_ORIGINAL52_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY) and
            all(pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE53_ORIGINAL_ACTIVATION_PIN,NATIVE53_ORIGINAL_CONTROLLER_PIN,
                NATIVE53_ORIGINAL_MANIFEST_PIN,NATIVE53_ORIGINAL_OBSERVATION_PIN,
                NATIVE53_ORIGINAL_ANCESTRY_PIN,NATIVE53_WORKFLOW_PIN,NATIVE53_AUTHORITY_PIN,
                NATIVE53_ARCHIVE_TRANSPORT_PIN,NATIVE53_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE53_SELECTION_PIN,NATIVE53_CONTINUATION_PIN,NATIVE53_RECORD_PIN,
                NATIVE53_FILE_INDEX_PIN,NATIVE54_REGISTRY_PIN,NATIVE54_CUMULATIVE_PIN,
                NATIVE54_ADOPTION_PIN,NATIVE54_MEASURED_REPAIRS_PIN)),
            "Exact local custody retains every immediate53 control, source evidence and current adoption input")
    for pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE54_ORIGINAL53_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY) and
            all(pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE54_ORIGINAL_ACTIVATION_PIN,NATIVE54_ORIGINAL_CONTROLLER_PIN,
                NATIVE54_ORIGINAL_MANIFEST_PIN,NATIVE54_ORIGINAL_OBSERVATION_PIN,
                NATIVE54_ORIGINAL_ANCESTRY_PIN,NATIVE54_WORKFLOW_PIN,NATIVE54_AUTHORITY_PIN,
                NATIVE54_ARCHIVE_TRANSPORT_PIN,NATIVE54_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE54_SELECTION_PIN,NATIVE54_CONTINUATION_PIN,NATIVE54_RECORD_PIN,
                NATIVE54_FILE_INDEX_PIN,NATIVE55_REGISTRY_PIN,NATIVE55_CUMULATIVE_PIN,
                NATIVE55_ADOPTION_PIN,NATIVE55_MEASURED_REPAIRS_PIN,NATIVE55_HISTORY_COMMIT_CONFIRMATION_PIN)),
            "Exact local custody retains every immediate54 control, source evidence and current adoption input")
    for pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE55_ORIGINAL54_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==205 and
            all(pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE55_ORIGINAL_ACTIVATION_PIN,NATIVE55_ORIGINAL_CONTROLLER_PIN,
                NATIVE55_ORIGINAL_MANIFEST_PIN,NATIVE55_ORIGINAL_OBSERVATION_PIN,
                NATIVE55_ORIGINAL_ANCESTRY_PIN,NATIVE55_WORKFLOW_PIN,NATIVE55_AUTHORITY_PIN,
                NATIVE55_ARCHIVE_TRANSPORT_PIN,NATIVE55_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE55_SELECTION_PIN,NATIVE55_CONTINUATION_PIN,NATIVE55_RECORD_PIN,
                NATIVE55_FILE_INDEX_PIN,NATIVE56_REGISTRY_PIN,NATIVE56_CUMULATIVE_PIN,
                NATIVE56_ADOPTION_PIN,NATIVE56_MEASURED_REPAIRS_PIN,NATIVE56_SOURCE_SELECTION_REVIEW_PIN)),
            "Exact local custody retains every immediate55 control, original receipt and current adoption input")
    for pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE56_ORIGINAL55_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE57_CUSTODY_COUNT and
            all(pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE56_ORIGINAL_ACTIVATION_PIN,NATIVE56_ORIGINAL_CONTROLLER_PIN,
                NATIVE56_ORIGINAL_MANIFEST_PIN,NATIVE56_ORIGINAL_OBSERVATION_PIN,
                NATIVE56_ORIGINAL_ANCESTRY_PIN,NATIVE56_WORKFLOW_PIN,NATIVE56_AUTHORITY_PIN,
                NATIVE56_ARCHIVE_TRANSPORT_PIN,NATIVE56_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE56_SELECTION_PIN,NATIVE56_CONTINUATION_PIN,NATIVE56_RECORD_PIN,
                NATIVE56_FILE_INDEX_PIN,NATIVE57_REGISTRY_PIN,NATIVE57_CUMULATIVE_PIN,
                NATIVE57_ADOPTION_PIN,NATIVE57_MEASURED_REPAIRS_PIN,NATIVE57_SOURCE_SELECTION_REVIEW_PIN,
                NATIVE56_ORIGINAL_AUTHORIZATION_PIN,NATIVE56_ORIGINAL_LOG_FAILURE_PIN)),
            "Exact local custody retains every immediate56 control, original receipt and current adoption input")
    for pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE57_ORIGINAL56_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE58_CUSTODY_COUNT and
            all(pin in NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE57_ORIGINAL_ACTIVATION_PIN,NATIVE57_ORIGINAL_CONTROLLER_PIN,
                NATIVE57_ORIGINAL_MANIFEST_PIN,NATIVE57_ORIGINAL_OBSERVATION_PIN,
                NATIVE57_ORIGINAL_ANCESTRY_PIN,NATIVE57_WORKFLOW_PIN,NATIVE57_AUTHORITY_PIN,
                NATIVE57_ARCHIVE_TRANSPORT_PIN,NATIVE57_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE57_SELECTION_PIN,NATIVE57_CONTINUATION_PIN,NATIVE57_RECORD_PIN,
                NATIVE57_FILE_INDEX_PIN,NATIVE58_REGISTRY_PIN,NATIVE58_CUMULATIVE_PIN,
                NATIVE58_ADOPTION_PIN,NATIVE58_MEASURED_REPAIRS_PIN,NATIVE58_SOURCE_SELECTION_REVIEW_PIN,
                NATIVE57_ORIGINAL_AUTHORIZATION_PIN,NATIVE57_ORIGINAL_LOG_FAILURE_PIN,
                NATIVE57_DISPOSITION_RECORD_PIN,NATIVE57_ROOT_VERIFICATION_PIN,
                NATIVE57_IMMUTABLE_PUBLICATION_PIN)),
            "Exact local custody retains every immediate57 control, original receipt and adopted1006/655 input")
    for pin in NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE58_ORIGINAL57_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE59_CUSTODY_COUNT and
            all(pin in NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE58_ORIGINAL_ACTIVATION_PIN,NATIVE58_ORIGINAL_CONTROLLER_PIN,
                NATIVE58_ORIGINAL_MANIFEST_PIN,NATIVE58_ORIGINAL_OBSERVATION_PIN,
                NATIVE58_ORIGINAL_ANCESTRY_PIN,NATIVE58_WORKFLOW_PIN,NATIVE58_AUTHORITY_PIN,
                NATIVE58_ARCHIVE_TRANSPORT_PIN,NATIVE58_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE58_SELECTION_PIN,NATIVE58_CONTINUATION_PIN,NATIVE58_RECORD_PIN,
                NATIVE58_FILE_INDEX_PIN,NATIVE59_REGISTRY_PIN,NATIVE59_CUMULATIVE_PIN,
                NATIVE59_ADOPTION_PIN,NATIVE59_MEASURED_REPAIRS_PIN,NATIVE59_SOURCE_SELECTION_REVIEW_PIN,
                NATIVE58_ORIGINAL_AUTHORIZATION_PIN,NATIVE58_ROOT_VERIFICATION_PIN,
                NATIVE58_IMMUTABLE_PUBLICATION_PIN,NATIVE58_LEDGER_BASIS_RECORD_PIN,
                NATIVE58_TERMINAL_CUMULATIVE_PIN,NATIVE58_RECONCILIATION_PIN,
                NATIVE59_STD1_RECORD_PIN,NATIVE59_STD2_RECORD_PIN,NATIVE59_STD_SNAPSHOT_PIN)),
            "Exact local custody retains all immediate58 controls and both separate Std consumption records")
    for pin in NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE59_ORIGINAL58_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE60_CUSTODY_COUNT and
            all(pin in NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE59_ORIGINAL_ACTIVATION_PIN,NATIVE59_ORIGINAL_CONTROLLER_PIN,
                NATIVE59_ORIGINAL_MANIFEST_PIN,NATIVE59_ORIGINAL_OBSERVATION_PIN,
                NATIVE59_ORIGINAL_ANCESTRY_PIN,NATIVE59_WORKFLOW_PIN,NATIVE59_AUTHORITY_PIN,
                NATIVE59_ARCHIVE_TRANSPORT_PIN,NATIVE59_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE59_SELECTION_PIN,NATIVE59_CONTINUATION_PIN,NATIVE59_RECORD_PIN,
                NATIVE59_FILE_INDEX_PIN,NATIVE60_REGISTRY_PIN,NATIVE60_CUMULATIVE_PIN,
                NATIVE60_ADOPTION_PIN,NATIVE60_MEASURED_REPAIRS_PIN,NATIVE60_SOURCE_SELECTION_REVIEW_PIN,
                NATIVE59_ORIGINAL_AUTHORIZATION_PIN,NATIVE59_RECONCILIATION_PIN,
                NATIVE59_IMMUTABLE_PUBLICATION_PIN,NATIVE59_INDEPENDENT_PEER_PIN,
                NATIVE59_INDEPENDENT_REVIEW_PIN,NATIVE59_SOURCE_EVIDENCE_PIN,
                NATIVE59_TERMINAL_CUMULATIVE_PIN,NATIVE60_STOCK3_RECORD_PIN,
                NATIVE60_STOCK4_RECORD_PIN,NATIVE60_STOCK_SNAPSHOT_PIN,NATIVE60_STOCK3_CUMULATIVE_PIN)),
            "Exact local custody retains all immediate59 controls and both separate stock consumption records")
    for pin in NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE60_ORIGINAL59_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE61_CUSTODY_COUNT and
            all(pin in NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE60_ORIGINAL_ACTIVATION_PIN,NATIVE60_ORIGINAL_CONTROLLER_PIN,
                NATIVE60_ORIGINAL_MANIFEST_PIN,NATIVE60_ORIGINAL_OBSERVATION_PIN,
                NATIVE60_ORIGINAL_ANCESTRY_PIN,NATIVE60_WORKFLOW_PIN,NATIVE60_AUTHORITY_PIN,
                NATIVE60_ARCHIVE_TRANSPORT_PIN,NATIVE60_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE60_SELECTION_PIN,NATIVE60_CONTINUATION_PIN,NATIVE60_RECORD_PIN,
                NATIVE60_FILE_INDEX_PIN,NATIVE61_REGISTRY_PIN,NATIVE61_CUMULATIVE_PIN,
                NATIVE61_ADOPTION_PIN,NATIVE61_MEASURED_REPAIRS_PIN,NATIVE61_SOURCE_SELECTION_REVIEW_PIN,
                NATIVE60_ORIGINAL_AUTHORIZATION_PIN,NATIVE60_RECONCILIATION_PIN,
                NATIVE60_IMMUTABLE_PUBLICATION_PIN,NATIVE60_ROOT_CHECKS_PIN,
                NATIVE60_SOURCE_EVIDENCE_PIN)),
            "Exact local custody retains all immediate60 controls and the complete original evidence joins")
    for pin in NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE61_ORIGINAL60_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE62_CUSTODY_COUNT and
            all(pin in NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY or
                    pin in NATIVE50_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE61_ORIGINAL_ACTIVATION_PIN,
                NATIVE61_ORIGINAL_CONTROLLER_PIN,
                NATIVE61_ORIGINAL_MANIFEST_PIN,
                NATIVE61_ORIGINAL_OBSERVATION_PIN,
                NATIVE61_ORIGINAL_ANCESTRY_PIN,
                NATIVE61_WORKFLOW_PIN,
                NATIVE61_AUTHORITY_PIN,
                NATIVE61_ARCHIVE_TRANSPORT_PIN,
                NATIVE61_ORIGINAL_TRANSPORT_SCRIPT_PIN,
                NATIVE61_SELECTION_PIN,
                NATIVE61_CONTINUATION_PIN,
                NATIVE61_RECORD_PIN,
                NATIVE61_FILE_INDEX_PIN,
                NATIVE64_REGISTRY_PIN,
                NATIVE64_CUMULATIVE_PIN,
                NATIVE62_ADOPTION_PIN,
                NATIVE62_MEASURED_REPAIRS_PIN,
                NATIVE62_SOURCE_SELECTION_REVIEW_PIN,
                NATIVE61_ORIGINAL_AUTHORIZATION_PIN,
                NATIVE61_RECONCILIATION_PIN,
                NATIVE61_IMMUTABLE_PUBLICATION_PIN,
                NATIVE61_ROOT_CHECKS_PIN,
                NATIVE61_SOURCE_EVIDENCE_PIN)),
            "Exact local custody retains all immediate61 controls and the complete original evidence joins")
    for pin in NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE62_ORIGINAL61_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE63_CUSTODY_COUNT and
            all(pin in NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE62_PREENTRY_RECORD_PIN,NATIVE62_PREENTRY_INDEX_PIN,NATIVE62_ORIGINAL_FAILURE_PIN,
                NATIVE62_ORIGINAL_CONTROLLER_PIN,NATIVE62_ORIGINAL_MANIFEST_PIN,
                NATIVE62_ORIGINAL_OBSERVATION_PIN,NATIVE62_ORIGINAL_ANCESTRY_PIN,
                NATIVE62_ORIGINAL_ACTIVATION_PIN,NATIVE62_ORIGINAL_RUN_METADATA_PIN,
                NATIVE62_ORIGINAL_JOBS_METADATA_PIN,NATIVE62_ORIGINAL_ARTIFACTS_METADATA_PIN,
                NATIVE62_ORIGINAL_LOG_PIN,NATIVE62_SELECTION_PIN,NATIVE62_CONTINUATION_PIN,
                NATIVE62_AUTHORITY_PIN,NATIVE62_WORKFLOW_PIN,NATIVE62_ARCHIVE_TRANSPORT_PIN)),
            "Exact additional custody preserves every immediate62 input without replacing prior custody")
    for pin in NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE63_ORIGINAL62_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    require(isinstance(NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,list) and
            len({pin["git_blob"] for pin in NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY})==
                len(NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)==NATIVE64_CUSTODY_COUNT and
            all(pin in NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY for pin in (
                NATIVE63_PREENTRY_RECORD_PIN,NATIVE63_PREENTRY_INDEX_PIN,NATIVE63_ORIGINAL_FAILURE_PIN,
                NATIVE63_ORIGINAL_CONTROLLER_PIN,NATIVE63_ORIGINAL_MANIFEST_PIN,
                NATIVE63_ORIGINAL_OBSERVATION_PIN,NATIVE63_ORIGINAL_ANCESTRY_PIN,
                NATIVE63_ORIGINAL_ACTIVATION_PIN,NATIVE63_ORIGINAL_RUN_METADATA_PIN,
                NATIVE63_ORIGINAL_JOBS_METADATA_PIN,NATIVE63_ORIGINAL_RAW_JOBS_METADATA_PIN,
                NATIVE63_ORIGINAL_ARTIFACT_METADATA_PIN,NATIVE63_RECOVERY_SUMMARY_PIN,
                NATIVE63_SELECTION_PIN,NATIVE63_CONTINUATION_PIN,NATIVE63_AUTHORITY_PIN,
                NATIVE63_WORKFLOW_PIN,NATIVE63_ARCHIVE_TRANSPORT_PIN,
                NATIVE64_OPTIONAL_OVERLAY_HELPER_PIN,NATIVE64_OPTIONAL_OVERLAY_PEER_PIN,
                NATIVE64_PREENTRY_HELPER_PIN,NATIVE64_PREENTRY_HELPER_PEER_PIN,
                NATIVE64_SOURCE_SELECTION_REVIEW_PIN,NATIVE64_INVENTORY_PIN)),
            "Exact additional custody preserves every immediate63 text input and the reviewed admission correction")
    for pin in NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY:get_blob(pin)
    save(OUT/"NATIVE64_ORIGINAL63_INPUT_CUSTODY.json",{
        "status":"EXACT_REQUIRED_HISTORICAL_INPUTS_AVAILABLE",
        "pins":NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "provider_invocations":0,"source_invocations":0})
    archived47_raw=get_blob(NATIVE47_ORIGINAL_MANIFEST_PIN);archived47=json.loads(archived47_raw)
    record47=original47_controller_preentry_guard(archived47)
    archived46_raw=get_blob(NATIVE46_ORIGINAL_MANIFEST_PIN);archived46=json.loads(archived46_raw)
    record46=original46_transport_preentry_guard(archived46)
    archived45_raw=get_blob(NATIVE45_ORIGINAL_MANIFEST_PIN);archived45=json.loads(archived45_raw)
    record45=original45_transport_preentry_guard(archived45)
    archived44_raw=get_blob(NATIVE44_ORIGINAL_MANIFEST_PIN);archived44=json.loads(archived44_raw)
    archived44_observation=json.loads(get_blob(NATIVE44_ORIGINAL_OBSERVATION_PIN))
    require(archived44_observation["controller"]==NATIVE44_ORIGINAL_CONTROLLER_PIN and
            archived44_observation["manifest_sha256"]==NATIVE44_ORIGINAL_MANIFEST_PIN["sha256"] and
            archived44_observation["current_execution_authority"]==CURRENT_NATIVE_AUTHORITY_PIN,
            "Archived44 manifest, controller and authority are never rebound to47")
    record44=original44_checkout_preentry_guard(archived44)
    record41_raw=get_blob(NATIVE41_RECORD_PIN);record41=json.loads(record41_raw)
    previous41=json.loads(get_blob(record41["original_manifest"]))
    preentry40=original40_preentry_guard(previous41,archived44_observation)
    original39,accounting39,registry868,consumed443=original39_partial_evidence_guard(previous41)
    counts40=continuation40_partial_guard(previous41,original39,accounting39,registry868,consumed443)
    preentry42_record=json.loads(get_blob(NATIVE42_PREENTRY_RECORD_PIN))
    planned42=json.loads(get_blob(preentry42_record["unactivated_preparation"]["manifest"]))
    rows41,registry874,consumed452=original41_complete_evidence_guard(
        planned42,record41,previous41,registry868,consumed443)
    counts42=continuation42_guard(
        planned42,original39,accounting39,previous41,rows41,record41,registry874,consumed452)
    preentry42=original42_preentry_guard(planned42,archived44_observation)
    record43_raw=get_blob(NATIVE43_RECORD_PIN);record43=json.loads(record43_raw)
    archived43=json.loads(get_blob(record43["original_manifest"]))
    counts43=continuation43_revised_guard(archived43,planned42,record41,consumed452)
    rows43,registry915,consumed512=original43_terminal_evidence_guard(
        archived44,record43,archived43,registry874,consumed452)
    counts44=continuation44_guard(
        archived44,archived43,rows43,record43,registry915,consumed512,
        original39,accounting39,previous41,rows41)
    counts45=continuation45_guard(archived45,archived44,record44,record43,registry915,consumed512,
        original39,previous41,archived43)
    counts46=continuation46_guard(archived46,archived45,record45,record43,registry915,consumed512)
    counts47=continuation47_guard(archived47,archived46,record46,record43,registry915,consumed512)
    archived48_raw=get_blob(NATIVE48_ORIGINAL_MANIFEST_PIN);archived48=json.loads(archived48_raw)
    counts48=continuation48_guard(archived48,archived47,record47,record43,registry915,consumed512)
    record48_raw=get_blob(NATIVE48_RECORD_PIN);record48=json.loads(record48_raw)
    archived49_raw=get_blob(NATIVE49_ORIGINAL_MANIFEST_PIN);archived49=json.loads(archived49_raw)
    rows48,registry916,consumed514=original48_terminal_evidence_guard(
        archived49,record48,archived48,registry915,consumed512)
    counts49=continuation49_guard(archived49,archived48,record48,rows48,registry916,consumed514)
    record49=original49_controller_preentry_guard(archived49)
    archived50_raw=get_blob(NATIVE50_ORIGINAL_MANIFEST_PIN);archived50=json.loads(archived50_raw)
    counts50=continuation50_guard(archived50,archived49,record49,record48,registry916,consumed514)
    record50_raw=get_blob(NATIVE50_RECORD_PIN);record50=json.loads(record50_raw)
    require(record50["file_index"]==NATIVE50_FILE_INDEX_PIN and
            record50["adoption"]==NATIVE51_ADOPTION_PIN and
            record50["new_registry"]==NATIVE51_REGISTRY_PIN and
            record50["cumulative_consumption"]==NATIVE51_CUMULATIVE_PIN,
            "Exact final50 evidence pins are separately frozen")
    archived51_raw=get_blob(NATIVE51_ORIGINAL_MANIFEST_PIN);archived51=json.loads(archived51_raw)
    rows50,registry917,consumed516=original50_terminal_evidence_guard(
        archived51,record50,archived50,registry916,consumed514)
    counts51=continuation51_guard(archived51,archived50,record50,rows50,registry917,consumed516)
    record51_raw=get_blob(NATIVE51_RECORD_PIN);record51=json.loads(record51_raw)
    require(record51["file_index"]==NATIVE51_FILE_INDEX_PIN and
            record51["adoption"]==NATIVE52_ADOPTION_PIN and
            record51["new_registry"]==NATIVE52_REGISTRY_PIN and
            record51["cumulative_consumption"]==NATIVE52_CUMULATIVE_PIN,
            "Exact final51 complete evidence pins are separately frozen")
    archived52_raw=get_blob(NATIVE52_ORIGINAL_MANIFEST_PIN);archived52=json.loads(archived52_raw)
    rows51,registry923,consumed524=original51_terminal_evidence_guard(
        archived52,record51,archived51,registry917,consumed516)
    counts52=continuation52_guard(archived52,archived51,record51,rows51,registry923,consumed524)
    record52_raw=get_blob(NATIVE52_RECORD_PIN);record52=json.loads(record52_raw)
    require(record52["file_index"]==NATIVE52_FILE_INDEX_PIN and
            record52["adoption"]==NATIVE53_ADOPTION_PIN and
            record52["new_registry"]==NATIVE53_REGISTRY_PIN and
            record52["cumulative_consumption"]==NATIVE53_CUMULATIVE_PIN,
            "Exact final52 complete evidence pins are separately frozen")
    archived53_raw=get_blob(NATIVE53_ORIGINAL_MANIFEST_PIN);archived53=json.loads(archived53_raw)
    rows52,registry931,consumed535=original52_terminal_evidence_guard(
        archived53,record52,archived52,registry923,consumed524)
    counts53=continuation53_guard(archived53,archived52,record52,rows52,registry931,consumed535)
    record53_raw=get_blob(NATIVE53_RECORD_PIN);record53=json.loads(record53_raw)
    require(record53["file_index"]==NATIVE53_FILE_INDEX_PIN and
            record53["adoption"]==NATIVE54_ADOPTION_PIN and
            record53["new_registry"]==NATIVE54_REGISTRY_PIN and
            record53["cumulative_consumption"]==NATIVE54_CUMULATIVE_PIN,
            "Exact final53 complete evidence pins are separately frozen")
    archived54_raw=get_blob(NATIVE54_ORIGINAL_MANIFEST_PIN);archived54=json.loads(archived54_raw)
    rows53,registry934,consumed542=original53_terminal_evidence_guard(
        archived54,record53,archived53,registry931,consumed535)
    counts54=continuation54_guard(archived54,archived53,record53,rows53,registry934,consumed542)
    record54_raw=get_blob(NATIVE54_RECORD_PIN);record54=json.loads(record54_raw)
    require(record54["file_index"]==NATIVE54_FILE_INDEX_PIN and
            record54["adoption"]==NATIVE55_ADOPTION_PIN and
            record54["new_registry"]==NATIVE55_REGISTRY_PIN and
            record54["cumulative_consumption"]==NATIVE55_CUMULATIVE_PIN,
            "Exact final54 complete evidence pins are separately frozen")
    archived55_raw=get_blob(NATIVE55_ORIGINAL_MANIFEST_PIN);archived55=json.loads(archived55_raw)
    rows54,registry941,consumed556=original54_terminal_evidence_guard(
        archived55,record54,archived54,registry934,consumed542)
    counts55=continuation55_guard(archived55,archived54,record54,rows54,registry941,consumed556)
    record55_raw=get_blob(NATIVE55_RECORD_PIN);record55=json.loads(record55_raw)
    require(record55["file_index"]==NATIVE55_FILE_INDEX_PIN and
            record55["adoption"]==NATIVE56_ADOPTION_PIN and
            record55["new_registry"]==NATIVE56_REGISTRY_PIN and
            record55["cumulative_consumption"]==NATIVE56_CUMULATIVE_PIN,
            "Exact final55 complete evidence pins are separately frozen")
    archived56_raw=get_blob(NATIVE56_ORIGINAL_MANIFEST_PIN);archived56=json.loads(archived56_raw)
    rows55,registry959,consumed582=original55_terminal_evidence_guard(
        archived56,record55,archived55,registry941,consumed556)
    counts56=continuation56_guard(archived56,archived55,record55,rows55,registry959,consumed582)
    record56_raw=get_blob(NATIVE56_RECORD_PIN);record56=json.loads(record56_raw)
    require(record56["file_index"]==NATIVE56_FILE_INDEX_PIN and
            record56["adoption"]==NATIVE57_ADOPTION_PIN and
            record56["new_registry"]==NATIVE57_REGISTRY_PIN and
            record56["cumulative_consumption"]==NATIVE57_CUMULATIVE_PIN,
            "Exact final56 complete evidence pins are separately frozen")
    archived57_raw=get_blob(NATIVE57_ORIGINAL_MANIFEST_PIN);archived57=json.loads(archived57_raw)
    rows56,registry987,consumed621=original56_terminal_evidence_guard(
        archived57,record56,archived56,registry959,consumed582)
    counts57=continuation57_guard(archived57,archived56,record56,rows56,registry987,consumed621)
    record57_raw=get_blob(NATIVE57_RECORD_PIN);record57=json.loads(record57_raw)
    require(record57["file_index"]==NATIVE57_FILE_INDEX_PIN and
            record57["adoption"]==NATIVE58_ADOPTION_PIN and
            record57["new_registry"]==NATIVE58_REGISTRY_PIN and
            record57["cumulative_consumption"]==NATIVE58_CUMULATIVE_PIN,
            "Exact final57 complete evidence pins are separately frozen")
    archived58_raw=get_blob(NATIVE58_ORIGINAL_MANIFEST_PIN);archived58=json.loads(archived58_raw)
    rows57,registry1006,consumed655=original57_terminal_evidence_guard(
        archived58,record57,archived57,registry987,consumed621)
    counts58=continuation58_guard(archived58,archived57,record57,rows57,registry1006,consumed655)
    record58_raw=get_blob(NATIVE58_RECORD_PIN);record58=json.loads(record58_raw)
    require(record58["inputs"]["file_index"]==NATIVE58_FILE_INDEX_PIN and
            record58["controller"]==NATIVE58_ORIGINAL_CONTROLLER_PIN and
            record58["manifest"]==NATIVE58_ORIGINAL_MANIFEST_PIN and
            record58["batch"]==NATIVE58_ORIGINAL_BATCH_PIN and
            record58["counts"]["accepted_after"]==1022 and
            record58["counts"]["consumed_after"]==681,
            "Exact final58 canonical evidence preserves its per-run681 consumption independently")
    archived59_raw=get_blob(NATIVE59_ORIGINAL_MANIFEST_PIN);archived59=json.loads(archived59_raw)
    rows58,registry1022,consumed683=original58_terminal_evidence_guard(
        archived59,record58,archived58,registry1006,consumed655)
    counts59=continuation59_guard(archived59,archived58,record58,rows58,registry1022,consumed683)
    record59_raw=get_blob(NATIVE59_RECORD_PIN);record59=json.loads(record59_raw)
    require(record59["file_index"]==NATIVE59_FILE_INDEX_PIN and
            record59["controller"]=={"git_blob":NATIVE59_ORIGINAL_CONTROLLER_PIN["git_blob"]} and
            record59["manifest"]=={"git_blob":NATIVE59_ORIGINAL_MANIFEST_PIN["git_blob"]} and
            record59["batch"]==NATIVE59_ORIGINAL_BATCH_PIN and
            record59["counts"]["accepted_after"]==1038 and
            record59["counts"]["consumed_after_native"]==708 and
            record59["counts"]["consumed_after_global"]==710,
            "Canonical59 retains its exact native708 basis and separately merged global710")
    archived60_raw=get_blob(NATIVE60_ORIGINAL_MANIFEST_PIN);archived60=json.loads(archived60_raw)
    rows59,registry1038,consumed710=original59_terminal_evidence_guard(
        archived60,record59,archived59,registry1022,consumed683)
    counts60=continuation60_guard(archived60,archived59,record59,rows59,registry1038,consumed710)
    record60_raw=get_blob(NATIVE60_RECORD_PIN);record60=json.loads(record60_raw)
    require(record60["file_index"]==NATIVE60_FILE_INDEX_PIN and
            record60["manifest"]==NATIVE60_ORIGINAL_MANIFEST_PIN and
            record60["batch"]==NATIVE60_ORIGINAL_BATCH_PIN and
            record60["accepted_registry_after"]==NATIVE61_REGISTRY_PIN and
            record60["consumption_after"]==NATIVE61_CUMULATIVE_PIN and
            record60["counts"]["proposed_accepted_after"]==1053 and
            record60["counts"]["proposed_consumed_after"]==732 and
            record60["adoption_authorized"] is True and record60["root_adoption_required"] is False,
            "Canonical60 binds fifteen exact adopted objects and the ordered732 consumption barrier")
    archived61_raw=get_blob(NATIVE61_ORIGINAL_MANIFEST_PIN);archived61=json.loads(archived61_raw)
    rows60,registry1053,consumed732=original60_terminal_evidence_guard(
        archived61,record60,archived60,registry1038,consumed710)
    counts61=continuation61_guard(archived61,archived60,record60,rows60,registry1053,consumed732)
    record61_raw=get_blob(NATIVE61_RECORD_PIN);record61=json.loads(record61_raw)
    require(record61["file_index"]==NATIVE61_FILE_INDEX_PIN and
            record61["manifest"]==NATIVE61_ORIGINAL_MANIFEST_PIN and
            record61["batch"]==NATIVE61_ORIGINAL_BATCH_PIN and
            record61["accepted_registry_after"]==NATIVE64_REGISTRY_PIN and
            record61["consumption_after"]==NATIVE64_CUMULATIVE_PIN and
            record61["counts"]["proposed_accepted_after"]==1073 and
            record61["counts"]["proposed_consumed_after"]==756 and
            record61["adoption_authorized"] is True and record61["root_adoption_required"] is False,
            "Canonical61 binds twenty exact adopted objects and the ordered756 consumption barrier")
    m=json.loads(raw)
    archived62_raw=get_blob(NATIVE62_ORIGINAL_MANIFEST_PIN);archived62=json.loads(archived62_raw)
    rows61,registry1073,consumed756=original61_terminal_evidence_guard(
        archived62,record61,archived61,registry1053,consumed732)
    counts62=continuation62_optional_overlay64_guard(archived62,archived61,record61,rows61,registry1073,consumed756)
    dispositions62=original62_preentry_evidence_guard(archived62,registry1073,consumed756)
    archived63_raw=get_blob(NATIVE63_ORIGINAL_MANIFEST_PIN);archived63=json.loads(archived63_raw)
    counts63=continuation63_guard(archived63,archived62,dispositions62,registry1073,consumed756)
    dispositions63=original63_preentry_evidence_guard(archived63,registry1073,consumed756)
    counts64=continuation64_guard(m,archived63,dispositions63,registry1073,consumed756)
    (OUT/"PREVIOUS_NATIVE63_MANIFEST.json").write_bytes(archived63_raw)
    (OUT/"PREVIOUS_NATIVE62_MANIFEST.json").write_bytes(archived62_raw)
    (OUT/"PREVIOUS_NATIVE61_MANIFEST.json").write_bytes(archived61_raw)
    (OUT/"PREVIOUS_NATIVE60_MANIFEST.json").write_bytes(archived60_raw)
    (OUT/"PREVIOUS_NATIVE59_MANIFEST.json").write_bytes(archived59_raw)
    (OUT/"PREVIOUS_NATIVE58_MANIFEST.json").write_bytes(archived58_raw)
    (OUT/"PREVIOUS_NATIVE57_MANIFEST.json").write_bytes(archived57_raw)
    (OUT/"PREVIOUS_NATIVE56_MANIFEST.json").write_bytes(archived56_raw)
    (OUT/"PREVIOUS_NATIVE55_MANIFEST.json").write_bytes(archived55_raw)
    (OUT/"PREVIOUS_NATIVE54_MANIFEST.json").write_bytes(archived54_raw)
    (OUT/"PREVIOUS_NATIVE53_MANIFEST.json").write_bytes(archived53_raw)
    (OUT/"PREVIOUS_NATIVE52_MANIFEST.json").write_bytes(archived52_raw)
    (OUT/"PREVIOUS_NATIVE51_MANIFEST.json").write_bytes(archived51_raw)
    (OUT/"PREVIOUS_NATIVE50_MANIFEST.json").write_bytes(archived50_raw)
    (OUT/"PREVIOUS_NATIVE49_MANIFEST.json").write_bytes(archived49_raw)
    (OUT/"PREVIOUS_NATIVE48_MANIFEST.json").write_bytes(archived48_raw)
    (OUT/"PREVIOUS_NATIVE47_MANIFEST.json").write_bytes(archived47_raw)
    (OUT/"PREVIOUS_NATIVE46_MANIFEST.json").write_bytes(archived46_raw)
    (OUT/"PREVIOUS_NATIVE45_MANIFEST.json").write_bytes(archived45_raw)
    (OUT/"PREVIOUS_NATIVE44_MANIFEST.json").write_bytes(archived44_raw)
    (OUT/"PREVIOUS_NATIVE41_COMPLETE_EVIDENCE.json").write_bytes(record41_raw)
    save(OUT/"AUTHORIZATION.json",{
        "owner":"/root","targets":NATIVE64_TARGETS,"head":head,
        "plan_parent":activation["expected_plan_parent"],"run_id":os.environ["GITHUB_RUN_ID"],
        "manifest_sha256":sha(raw),"accepted_provider_invocations":0,
        "current_branch":CURRENT_NATIVE_BRANCH,"historical_branch":BRANCH,
        "current_workflow":CURRENT_NATIVE_WORKFLOW,"current_workflow_source":NATIVE64_WORKFLOW_PIN,
        "historical_workflow_source":HISTORICAL_NATIVE_WORKFLOW_PIN,
        "current_execution_authority":NATIVE64_AUTHORITY_PIN,
        "archived_native44_authority":CURRENT_NATIVE_AUTHORITY_PIN,
        "archive_input_transport":NATIVE64_ARCHIVE_TRANSPORT_PIN,
        "previous_original_run":NATIVE63_ORIGINAL_RUN,"previous_original_job":NATIVE63_ORIGINAL_JOB,
        "native63_preentry_record":NATIVE63_PREENTRY_RECORD_PIN,"native63_preentry_index":NATIVE63_PREENTRY_INDEX_PIN,
        "native63_evidence_commit":NATIVE63_EVIDENCE_COMMIT,
        "native63_recovery_publication_commit":NATIVE63_RECOVERY_PUBLICATION_COMMIT,
        "native63_controller_invocations":1,"native63_source_invocations":0,"native63_original_batch":None,
        "native63_dispositions":dispositions63,"native63_input_custody":NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "archived_native63_authority":NATIVE63_AUTHORITY_PIN,
        "optional_overlay_helper":NATIVE64_OPTIONAL_OVERLAY_HELPER_PIN,
        "optional_overlay_helper_peer":NATIVE64_OPTIONAL_OVERLAY_PEER_PIN,
        "native62_preentry_record":NATIVE62_PREENTRY_RECORD_PIN,"native62_preentry_index":NATIVE62_PREENTRY_INDEX_PIN,
        "native62_evidence_commit":NATIVE62_EVIDENCE_COMMIT,"native62_controller_invocations":1,
        "native62_source_invocations":0,"native62_original_batch":None,
        "native62_dispositions":dispositions62,"native62_input_custody":NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "archived_native62_authority":NATIVE62_AUTHORITY_PIN,
        "native61_canonical_adoption_commit":NATIVE61_CANONICAL_ADOPTION_COMMIT,
        "native61_record":NATIVE61_RECORD_PIN,"native61_file_index":NATIVE61_FILE_INDEX_PIN,
        "native61_original_batch":record61["batch"],"native61_adoption":NATIVE62_ADOPTION_PIN,
        "native61_evidence_commit":NATIVE61_EVIDENCE_COMMIT,"native61_controller_invocations":1,
        "native61_source_invocations":24,"native61_disposition_counts":record61["counts"],
        "archived_native61_authority":NATIVE61_AUTHORITY_PIN,
        "native61_input_custody":NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native60_record":NATIVE60_RECORD_PIN,"native60_file_index":NATIVE60_FILE_INDEX_PIN,
        "native60_original_batch":record60["batch"],"native60_adoption":NATIVE61_ADOPTION_PIN,
        "native60_evidence_commit":NATIVE60_EVIDENCE_COMMIT,"native60_controller_invocations":1,
        "native60_source_invocations":22,"native60_disposition_counts":record60["counts"],
        "archived_native60_authority":NATIVE60_AUTHORITY_PIN,
        "native60_input_custody":NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native59_record":NATIVE59_RECORD_PIN,"native59_file_index":NATIVE59_FILE_INDEX_PIN,
        "native59_original_batch":record59["batch"],"native59_adoption":NATIVE60_ADOPTION_PIN,
        "native59_evidence_commit":NATIVE59_EVIDENCE_COMMIT,"native59_controller_invocations":1,
        "native59_source_invocations":25,"native59_disposition_counts":record59["counts"],
        "native59_terminal_consumption":NATIVE59_TERMINAL_CUMULATIVE_PIN,
        "archived_native59_authority":NATIVE59_AUTHORITY_PIN,
        "native59_input_custody":NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "separate_stock_consumption":{"stock3":NATIVE60_STOCK3_RECORD_PIN,"stock4":NATIVE60_STOCK4_RECORD_PIN,
            "source_ids":NATIVE60_STOCK_CONSUMED_IDS,"snapshot":NATIVE60_STOCK_SNAPSHOT_PIN,
            "project_providers_added":0},
        "native58_record":NATIVE58_RECORD_PIN,"native58_file_index":NATIVE58_FILE_INDEX_PIN,
        "native58_original_batch":record58["batch"],"native58_adoption":NATIVE59_ADOPTION_PIN,
        "native58_evidence_commit":NATIVE58_EVIDENCE_COMMIT,"native58_controller_invocations":1,
        "native58_source_invocations":26,"native58_disposition_counts":record58["counts"],
        "native58_terminal_consumption":NATIVE58_TERMINAL_CUMULATIVE_PIN,
        "archived_native58_authority":NATIVE58_AUTHORITY_PIN,
        "native58_input_custody":NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "separate_std_consumption":{"std1":NATIVE59_STD1_RECORD_PIN,"std2":NATIVE59_STD2_RECORD_PIN,
            "source_ids":NATIVE59_STD_CONSUMED_IDS,"snapshot":NATIVE59_STD_SNAPSHOT_PIN,
            "project_providers_added":0},
        "native57_record":NATIVE57_RECORD_PIN,"native57_file_index":NATIVE57_FILE_INDEX_PIN,
        "native57_original_batch":record57["original_batch"],"native57_adoption":NATIVE58_ADOPTION_PIN,
        "native57_evidence_commit":NATIVE57_EVIDENCE_COMMIT,"native57_controller_invocations":1,
        "native57_source_invocations":34,"native57_disposition_counts":record57["counts"],
        "archived_native57_authority":NATIVE57_AUTHORITY_PIN,
        "native57_input_custody":NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native56_record":NATIVE56_RECORD_PIN,"native56_file_index":NATIVE56_FILE_INDEX_PIN,
        "native56_original_batch":record56["original_batch"],"native56_adoption":NATIVE57_ADOPTION_PIN,
        "native56_evidence_commit":NATIVE56_EVIDENCE_COMMIT,"native56_controller_invocations":1,
        "native56_source_invocations":39,"native56_disposition_counts":record56["counts"],
        "archived_native56_authority":NATIVE56_AUTHORITY_PIN,
        "native56_input_custody":NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native55_record":NATIVE55_RECORD_PIN,"native55_file_index":NATIVE55_FILE_INDEX_PIN,
        "native55_original_batch":record55["original_batch"],"native55_adoption":NATIVE56_ADOPTION_PIN,
        "native55_evidence_commit":NATIVE55_EVIDENCE_COMMIT,"native55_controller_invocations":1,
        "native55_source_invocations":26,"native55_disposition_counts":record55["counts"],
        "archived_native55_authority":NATIVE55_AUTHORITY_PIN,
        "native55_input_custody":NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native54_record":NATIVE54_RECORD_PIN,"native54_file_index":NATIVE54_FILE_INDEX_PIN,
        "native54_original_batch":record54["original_batch"],"native54_adoption":NATIVE55_ADOPTION_PIN,
        "native54_evidence_commit":NATIVE54_EVIDENCE_COMMIT,"native54_controller_invocations":1,
        "native54_source_invocations":14,"native54_disposition_counts":record54["counts"],
        "archived_native54_authority":NATIVE54_AUTHORITY_PIN,
        "native54_input_custody":NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native53_record":NATIVE53_RECORD_PIN,"native53_file_index":NATIVE53_FILE_INDEX_PIN,
        "native53_original_batch":record53["original_batch"],"native53_adoption":NATIVE54_ADOPTION_PIN,
        "native53_evidence_commit":NATIVE53_EVIDENCE_COMMIT,"native53_controller_invocations":1,
        "native53_source_invocations":7,"native53_disposition_counts":record53["counts"],
        "archived_native53_authority":NATIVE53_AUTHORITY_PIN,
        "native53_input_custody":NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native52_record":NATIVE52_RECORD_PIN,"native52_file_index":NATIVE52_FILE_INDEX_PIN,
        "native52_original_batch":record52["original_batch"],"native52_adoption":NATIVE53_ADOPTION_PIN,
        "native52_evidence_commit":NATIVE52_EVIDENCE_COMMIT,"native52_controller_invocations":1,
        "native52_source_invocations":11,"native52_disposition_counts":record52["counts"],
        "archived_native52_authority":NATIVE52_AUTHORITY_PIN,
        "native52_input_custody":NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native51_record":NATIVE51_RECORD_PIN,"native51_file_index":NATIVE51_FILE_INDEX_PIN,
        "native51_original_batch":record51["original_batch"],"native51_adoption":NATIVE52_ADOPTION_PIN,
        "native51_evidence_commit":NATIVE51_EVIDENCE_COMMIT,"native51_controller_invocations":1,
        "native51_source_invocations":8,"native51_disposition_counts":record51["counts"],
        "archived_native51_authority":NATIVE51_AUTHORITY_PIN,
        "native51_input_custody":NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native50_record":NATIVE50_RECORD_PIN,"native50_file_index":NATIVE50_FILE_INDEX_PIN,
        "native50_original_batch":record50["original_batch"],"native50_adoption":NATIVE51_ADOPTION_PIN,
        "native50_evidence_commit":NATIVE50_EVIDENCE_COMMIT,"native50_controller_invocations":1,
        "native50_source_invocations":2,"native50_disposition_counts":record50["counts"],
        "archived_native50_authority":NATIVE50_AUTHORITY_PIN,
        "native50_input_custody":NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native49_preentry_record":NATIVE49_PREENTRY_RECORD_PIN,"native49_preentry_index":NATIVE49_PREENTRY_INDEX_PIN,
        "native49_original_batch":None,
        "native49_evidence_commit":NATIVE49_EVIDENCE_COMMIT,"native49_controller_invocations":1,
        "native49_source_invocations":0,
        "native49_selected_classification":"UNENTERED",
        "archived_native49_authority":NATIVE49_AUTHORITY_PIN,
        "native48_record":NATIVE48_RECORD_PIN,"native48_file_index":record48["file_index"],
        "native48_original_batch":record48["original_batch"],
        "native48_adoption":record48["adoption"],
        "native48_evidence_commit":NATIVE48_EVIDENCE_COMMIT,
        "native48_controller_invocations":1,"native48_source_invocations":2,
        "native48_disposition_counts":record48["counts"],
        "archived_native48_authority":NATIVE48_AUTHORITY_PIN,
        "native47_preentry_record":NATIVE47_PREENTRY_RECORD_PIN,
        "native47_preentry_index":NATIVE47_PREENTRY_INDEX_PIN,
        "native47_evidence_commit":NATIVE47_EVIDENCE_COMMIT,
        "native47_controller_invocations":1,"native47_source_invocations":0,"native47_original_batch":None,
        "archived_native47_authority":NATIVE47_AUTHORITY_PIN,
        "historical_input_custody":NATIVE50_HISTORICAL_INPUT_CUSTODY,
        "historical_control_inventory":NATIVE50_HISTORICAL_CUSTODY_PIN,
        "native46_preentry_record":NATIVE46_PREENTRY_RECORD_PIN,
        "native46_evidence_commit":NATIVE46_EVIDENCE_COMMIT,
        "native46_source_invocations":0,"native46_original_batch":None,
        "archived_native46_authority":NATIVE46_AUTHORITY_PIN,
        "native45_preentry_record":NATIVE45_PREENTRY_RECORD_PIN,
        "native45_evidence_commit":NATIVE45_EVIDENCE_COMMIT,
        "native45_source_invocations":0,"native45_original_batch":None,
        "archived_native45_authority":NATIVE45_AUTHORITY_PIN,
        "native44_preentry_record":NATIVE44_PREENTRY_RECORD_PIN,
        "native44_evidence_commit":NATIVE44_EVIDENCE_COMMIT,
        "native44_source_invocations":0,"native44_original_batch":None,
        "last_source_original_run":NATIVE61_ORIGINAL_RUN,
        "last_source_original_job":NATIVE61_ORIGINAL_JOB,
        "native43_record":NATIVE43_RECORD_PIN,"native43_file_index":record43["file_index"],
        "native43_original_batch":record43["original_batch"],
        "native43_evidence_commit":NATIVE43_EVIDENCE_COMMIT,
        "native43_disposition_counts":record43["counts"],
        "structural_successor_admission":NATIVE44_STRUCTURAL_ADMISSION_PIN,
        "native42_preentry_record":NATIVE42_PREENTRY_RECORD_PIN,
        "native42_source_invocations":preentry42["source_invocations"],
        "native41_record":NATIVE41_RECORD_PIN,"native41_evidence_commit":NATIVE41_EVIDENCE_COMMIT,
        "native40_preentry_record":NATIVE40_PREENTRY_RECORD_PIN,
        "native40_source_invocations":preentry40["source_invocations"],
        "original39_derived_accounting":NATIVE39_ACCOUNTING_PIN,
        "current_cumulative_consumption":NATIVE64_CUMULATIVE_PIN,
        "selection_pin":NATIVE64_SELECTION_PIN,"continuation_pin":NATIVE64_CONTINUATION_PIN,
        "historical40_classification":counts40,"historical42_classification":counts42,
        "historical43_classification":counts43,"archived44_classification":counts44,
        "historical45_classification":counts45,"historical46_classification":counts46,
        "historical47_classification":counts47,"historical48_classification":counts48,
        "historical49_classification":counts49,"historical50_classification":counts50,
        "historical51_classification":counts51,"historical52_classification":counts52,
        "historical53_classification":counts53,
        "historical54_classification":counts54,
        "historical55_classification":counts55,
        "historical56_classification":counts56,
        "historical57_classification":counts57,
        "historical58_classification":counts58,
        "historical59_classification":counts59,
        "historical60_classification":counts60,
        "historical61_classification":counts61,
        "historical62_source_admission":counts62,
        "historical63_source_admission":counts63,
        "current_original_classification":counts64,
        "accepted_provider_count":len(registry1073),"cumulative_consumed_count":len(consumed756)})

