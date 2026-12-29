return function build242RepairExecutables(H,B,S,source,sourcePeer) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const py=x=>x===null?"None":x===true?"True":x===false?"False":Array.isArray(x)?"["+x.map(py).join(",")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+py(v)).join(",")+"}":JSON.stringify(x);
 const old=JSON.parse(B["TARGET_SPECIFICATION.json"]),target=clone(old);
 Object.assign(target,{
 source_pin:[source.bytes,source.sha256],source_git_sha1:source.git_blob_sha1,
 source_review_blob:sourcePeer.git_blob_sha1,source_review_publication:null,source_review_path:null,
 source_review_origin:{kind:"immutable_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:sourcePeer.git_blob_sha1},
 source_review_scope:"Genuine Cap85/9 focused actual-error repair peer; prior Uniform132/20 retained without rerun. Full17/17 audit and4+4 outputs unchanged. Original242 failure closure remains required before fresh native activation.",
 source_origin_publication:"7960ded1e965ee0e70fe3ef080fa8ba5927bbae1",
 source_origin_root:"research/checkpoints/four-lower-finite-exit-source242-repair01",
 source_status:"SOURCE_ONLY_GENUINELY_REVIEWED_REPAIR_NATIVE_PENDING"
 });
 const runnerGroups=[
 {label:"current repair scope description",before:'"""Disabled sole242 lower-four finite exit;37 accepted providers include original admitted240repair01; fresh Root activation required."""',after:'"""Disabled sole242repair01;37 exact admitted providers unchanged; original242 full-failure closure and fresh Root activation required."""'},
 {label:"distinct repair packet path",before:'PACKET = "research/checkpoints/four-lower-finite-exit-core-hosted242"',after:'PACKET = "'+S.root+'"'},
 {label:"current reviewed repaired source identity and authority only",before:"TARGETS = "+py([old]),after:"TARGETS = "+py([target])},
 {label:"distinct result schema",before:'"schema": "p196-four-lower-finite-exit-native242-result-v1"',after:'"schema": "'+S.schema+'"'},
 {label:"distinct pass scope",before:'"PASS_FOUR_LOWER_FINITE_EXIT_CORE"',after:'"'+S.pass+'"'},
 {label:"distinct activation status scope",before:'"ROOT_APPROVED_FOUR_LOWER_FINITE_EXIT_CORE_ACCEPTED_OBJECTS_ONLY"',after:'"'+S.activation_status+'"'}
 ];
 function apply(raw,groups){for(const g of groups){g.occurrences=raw.split(g.before).length-1;if(g.occurrences!==(g.expected_occurrences||1))throw Error("Unexpected span count: "+g.label);raw=raw.split(g.before).join(g.after);}return raw;}
 const runner=apply(B["HOSTED_RUNNER.py"],runnerGroups),rp=H.fingerprint(runner),oldRp=H.fingerprint(B["HOSTED_RUNNER.py"]);
 const workflowGroups=[
 {label:"workflow current scope name",before:"name: P196 sole lower four finite exit with37 admitted providers",after:"name: P196 sole lower four finite exit repair01 with37 admitted providers"},
 {label:"packet trigger and env paths",before:"research/checkpoints/four-lower-finite-exit-core-hosted242",after:S.root,expected_occurrences:2},
 {label:"distinct concurrency scope",before:"p196-four-lower-finite-exit-core-single-root-custody",after:"p196-four-lower-finite-exit-repair01-core-single-root-custody"},
 {label:"step scope description",before:"Verify the exact activated runner and the lower four finite exit core",after:"Verify the exact activated runner and the lower four finite exit repair01 core"},
 {label:"fresh bootstrap and evidence directory",before:"p196-four-lower-finite-exit-core-hosted",after:"p196-four-lower-finite-exit-repair01-core-hosted",expected_occurrences:2},
 {label:"exact repaired runner hash joins",before:oldRp.sha256,after:rp.sha256,expected_occurrences:2},
 {label:"current workflow self-fetch path",before:".github/workflows/p196-four-lower-finite-exit-core.yml",after:S.workflow},
 {label:"distinct artifact scope",before:"p196-four-lower-finite-exit-core-native-",after:"p196-four-lower-finite-exit-repair01-core-native-"}
 ];
 const workflow=apply(B["HOSTED_WORKFLOW.yml.txt"],workflowGroups);
 function inverse(raw,groups){for(const g of groups.slice().reverse()){if(raw.split(g.after).length-1!==g.occurrences)throw Error("Inverse span count: "+g.label);raw=raw.split(g.after).join(g.before);}return raw;}
 if(inverse(runner,runnerGroups)!==B["HOSTED_RUNNER.py"]||inverse(workflow,workflowGroups)!==B["HOSTED_WORKFLOW.yml.txt"])throw Error("Whole executable inverse");
 return {target,runner,workflow,delta:{schema:"p196-native242repair01-exact-executable-delta-v1",baseline_head:"a3f8f5f48b821b93f422e0b7fb6698e18e2248e7",baseline_runner:oldRp,baseline_workflow:H.fingerprint(B["HOSTED_WORKFLOW.yml.txt"]),current_runner:rp,current_workflow:H.fingerprint(workflow),runner_groups:runnerGroups,runner_group_count:runnerGroups.length,workflow_groups:workflowGroups,workflow_group_count:workflowGroups.length,whole_forward:true,whole_inverse:true,no_native_engine_change_outside_scope_and_target_pins:true,no_resource_change:true,no_canonical_source_patch:true,no_native_execution:true}};
};