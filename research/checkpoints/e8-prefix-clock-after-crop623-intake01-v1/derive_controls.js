function generate(){
 const cfg=load(N+"config"),base=load(N+"baseline_outer"),artifact=load(N+"recovered_transport");
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):typeof x==="string"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>py(k)+": "+py(v)).join(", ")+"}":String(x);
 const oldControl="research/ci/e8_four_edge_after_crop623_intake01_v1",oldPrefix="reports/research/EightBoundarySixCrop623Native03/52156462208";
 const rebase=x=>JSON.parse(JSON.stringify(x).split(oldControl).join(cfg.controls));
 const pin=t=>G.textPin(t),desc=(path,p)=>({path,sha256:p.sha256,bytes:p.bytes});
 const out={derivations:[]};
 function edit(role,text){const groups=[];return{
   all(label,old,neu){if(old===neu)return;let offsets=[],at=0;while((at=text.indexOf(old,at))!==-1){offsets.push(at);at+=old.length;}if(!offsets.length)throw Error(role+" missing "+label);const before=pin(text),next=text.split(old).join(neu);groups.push({label,old,new:neu,count:offsets.length,old_offsets:offsets,new_offsets:offsets.map((x,i)=>x+i*(neu.length-old.length)),before,after:pin(next)});text=next;},
   one(label,old,neu){if(text.split(old).length!==2)throw Error(role+" nonunique "+label);this.all(label,old,neu);},
   constant(name,value){const m=text.match(new RegExp("^"+name+" = .*$","m"));if(!m)throw Error(name);this.one("fixed "+name,m[0],name+" = "+py(value));},
   current(){return text;},done(){out.derivations.push({role,baseline:pin(load(N+"baseline_"+role+"_text")),current:pin(text),groups});return text;}
 };}
 const directoryPin=pin(load(N+"directory_text")),partsPin=pin(load(N+"original_data_parts_text"));
 let asm=edit("assembler",load(N+"baseline_assembler_text"));
 for(const [label,old,neu] of [
 ["outer archive SHA","f1fed0937bbd1e898f5f3606ac8883501ba33c2f1298acb79dee49999384cf53","36d9ccee78f8ade60910ccacfc02c5e98f041ccb97577d833988174e0e8816b7"],
 ["outer archive length","113054732","113072618"],
 ["outer parts manifest SHA","b3f0f1eabc31d783712cfde922d2b93aea00895ecf4cea19a6fdd29f3cab5bdd",partsPin.sha256],
 ["original prefix",oldPrefix,cfg.original_prefix],
 ["archive artifact identity","17995018342","18006919212"],
 ["control prefix",oldControl,cfg.controls],
 ["directory SHA","d52489c3f6f40b5d04679dadb44211f55fea056118d8be5a9d3d495946d56998",directoryPin.sha256],
 ["directory length","654392",String(directoryPin.bytes)],
 ["native archive SHA","7cc0cf1a5d220dac5af92da65954aaf9b3495b9e801551731207935792932172",artifact.sha256],
 ["native archive length","27479478",String(artifact.bytes)],
 ["native archive Git identity","d73a0572ae038989fad32a129629a10b55b4bd3e","2a2411e7193a5b5537ebd0a004796feace2bdb0b"],
 ["native archive CRC","915102304","1360236432"],
 ["native compressed length","27125327","27121103"],
 ["directory schema","e8-four-edge-saved-original-archive-directory-v1","e8-prefix-clock-saved-original-archive-directory-v1"],
 ["outer member count","1967","1922"],
 ["outer expanded bytes","297670069","298312428"]
 ])asm.all(label,old,neu);
 out.assembler=asm.done();const asmPin=pin(out.assembler);
 const result=clone(load(N+"baseline_result_plan"));result.status="ORIGINAL_PREFIX_CLOCK_PASSED_NATIVE_BATCH_INPUT_PLAN";result.transport_artifact=artifact;
 out.result_plan=result;out.result_plan_text=json(result);
 const outer=rebase(base);
 outer.schema="e8-prefix-clock-after-crop623-original-results-intake-plan-v1";outer.branch=cfg.branch;outer.workflow_path=cfg.workflow;
 outer.helpers.result_parts=desc(cfg.controls+"/reassemble_prefix_clock_original.py",asmPin);
 outer.source={...base.source,commit:artifact.source_commit,tree:artifact.source_tree,bundle:desc(cfg.controls+"/assets/prefix_clock_native_source.bundle",{sha256:artifact.native_source_packet.bundle_sha256,bytes:artifact.native_source_packet.bundle_bytes}),proof_plan_path:"research/ci/e8_prefix_certificate_recovery/prefix_clock_crop62301_source_pins.json",proof_plan_sha256:artifact.source_plan_sha256,proof_plan_bytes:295681};
 outer.artifacts.original_result={archive:{bytes:artifact.bytes,sha256:artifact.sha256},file:{path:cfg.original_prefix+"/original_output/result_packet/native_result.zip",sha256:artifact.sha256,bytes:artifact.bytes,git_blob:"2a2411e7193a5b5537ebd0a004796feace2bdb0b"},outer_manifest:desc(cfg.original_prefix+"/original_archives/18006919212/PARTS.json",partsPin),directory:desc(cfg.controls+"/ORIGINAL_ARCHIVE_DIRECTORY.json",directoryPin)};
 outer.result_intake.plan=desc(cfg.controls+"/actual_result/source_pins.json",pin(out.result_plan_text));
 outer.expected_result={...base.expected_result,parent_master_status:"passed",execution_sha256:artifact.execution_sha256,gate_manifest_sha256:artifact.gate_manifest_sha256,native_context_sha256:artifact.native_context_sha256,native_run_id:artifact.native_run_id,accepted_endpoint_count:1,excluded_target_order:[],unaccepted_objects:{}};
 outer.approvals={prefix_clock:desc(cfg.controls+"/accepted_prefix_clock_root.json",pin(load(N+"prefix_adoption_text"))),crop:desc(cfg.controls+"/accepted_crop_root.json",pin(load(N+"crop_root_text")))};
 let w=edit("wrapper",load(N+"baseline_wrapper_text"));
 w.all("branch and work-root lane","e8-four-edge-after-crop623-intake01","e8-prefix-clock-after-crop623-intake01");
 w.all("controls lane",oldControl,cfg.controls);
 w.constant("SCHEMA",outer.schema);
 for(const [k,v] of Object.entries({SOURCE:artifact.source_commit,SOURCE_TREE:artifact.source_tree,SOURCE_PLAN_PATH:outer.source.proof_plan_path,SOURCE_PLAN_SHA:artifact.source_plan_sha256,SOURCE_PLAN_BYTES:295681,BUNDLE_SHA:artifact.native_source_packet.bundle_sha256,BUNDLE_BYTES:artifact.native_source_packet.bundle_bytes,ORIGINAL_RESULT_FILE:outer.artifacts.original_result.file,HELPERS:outer.helpers,SOURCE_BINDING:outer.source,TARGET_COUNTS:load(N+"native_plan").target_counts,EXPECTED_RESULT:outer.expected_result,RESULT_ARTIFACT:outer.artifacts.original_result,APPROVALS:outer.approvals,TARGET_ORDER:artifact.accepted_target_order,ACCEPTED_TARGET_ORDER:artifact.accepted_target_order}))w.constant(k,v);
 const start=w.current().indexOf('    four_edge_approval = read_json('),end=w.current().indexOf('    need(crop_approval["schema"]',start);
 if(start<0||end<start)throw Error("acceptance adapter bounds");
 const adapter='    prefix_approval = read_json(pinned(controls, APPROVALS["prefix_clock"]))\n'+
'    crop_approval = read_json(pinned(controls, APPROVALS["crop"]))\n'+
'    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]\n'+
'    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and\n'+
'         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {\n'+
'             "source_sha256": prefix_approval["source"]["sha256"],\n'+
'             "object_sha256": prefix_approval["object"]["sha256"],\n'+
'             "receipt_sha256": prefix_approval["target_receipt"]["sha256"]},\n'+
'         "Accepted PrefixClock source/object/receipt differs from original result plan")\n'+
'    need(prefix_approval["schema"] == "p196.e8.prefix-clock.native01.root-acceptance.v1" and\n'+
'         prefix_approval["status"] == "ACCEPTED_EXACT_ONE_MODULE_ONE_ENDPOINT" and\n'+
'         prefix_approval["accepted_module_count"] == 1 and\n'+
'         prefix_approval["accepted_endpoint_count"] == 1 and\n'+
'         prefix_approval["module"] == ACCEPTED_TARGET_ORDER[0] and\n'+
'         prefix_approval["endpoint"] ==\n'+
'             "NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.returning_phase_eight_seven_prefix_classes_impossible" and\n'+
'         prefix_approval["accepted_inputs"]["kind"] == "EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP" and\n'+
'         prefix_approval["accepted_inputs"]["pairs"] == PARENT["pairs"] and\n'+
'         prefix_approval["accepted_inputs"]["required_project_suppliers"] == 101 and\n'+
'         prefix_approval["accepted_inputs"]["map"]["sha256"] == PARENT["modules_sha256"] and\n'+
'         prefix_approval["accepted_inputs"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and\n'+
'         prefix_approval["accepted_inputs"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and\n'+
'         prefix_approval["accepted_inputs"]["all623_complete_records_unchanged"] is True and\n'+
'         prefix_approval["existing_proof_rebuilds"] == prefix_approval["existing_proof_replays"] == 0 and\n'+
'         prefix_approval["producer"] == {"head": "0da2ba0ee4fefeb58f41a12787e152ebfe59115c",\n'+
'             "run": 52186955465, "job": 161377456558, "attempt": 1, "conclusion": "success"} and\n'+
'         prefix_approval["master_receipt"]["sha256"] == EXPECTED_RESULT["execution_sha256"] and\n'+
'         prefix_approval["original_source"]["commit"] == SOURCE and\n'+
'         prefix_approval["original_source"]["tree"] == SOURCE_TREE and\n'+
'         prefix_approval["original_source"]["source_plan"]["sha256"] == SOURCE_PLAN_SHA and\n'+
'         prefix_approval["original_source"]["context"]["sha256"] == EXPECTED_RESULT["native_context_sha256"] and\n'+
'         prefix_approval["compiler_sha256"] == RESULT_PLAN_CONTROL["runtime"]["compiler_sha256"] and\n'+
'         prefix_approval["checker_sha256"] == RESULT_PLAN_CONTROL["runtime"]["checker_sha256"] and\n'+
'         prefix_approval["checker_commit"] == RESULT_PLAN_CONTROL["runtime"]["checker_commit"] and\n'+
'         prefix_approval["strict_object_and_replayed_object_identical"] is True and\n'+
'         prefix_approval["source_and_object_unchanged"] is True and\n'+
'         prefix_approval["standard_axioms"] == {\n'+
'             prefix_approval["endpoint"]: ["propext", "Classical.choice", "Quot.sound"]},\n'+
'         "Exact accepted PrefixClock approval changed")\n';
 w.one("exact PrefixClock root acceptance adapter",w.current().slice(start,end),adapter);
 w.one("one-target full passed batch cardinality",
 '         TARGET_COUNTS["modules"] == 6 and expected["accepted_endpoint_count"] == 2,\n         "Exact one-target FourEdge prefix from the original six-target batch is required")',
 '         TARGET_COUNTS["modules"] == 1 and expected["accepted_endpoint_count"] == 1,\n         "Exact one-target one-endpoint PrefixClock batch is required")');
 w.one("original successful master",
 '    need(expected["parent_master_status"] == "failed", "Original failed master with accepted FourEdge prefix is required")',
 '    need(expected["parent_master_status"] == "passed", "Original passed PrefixClock master is required")');
 w.all("actual native run ID","e8-native-fixed-crop623-boundarysix03-52156462208",artifact.native_run_id);
 w.all("batch diagnostic","Original observed Boundary03 run identity changed","Original observed PrefixClock run identity changed");
 w.all("source batch diagnostic","Original Boundary03 batch control/input/profile mismatch","Original PrefixClock batch control/input/profile mismatch");
 w.all("result plan identity","ORIGINAL_FOUR_EDGE_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",result.status);
 w.all("endpoint cardinality",'len(core["endpoints"]) == 2','len(core["endpoints"]) == 1');
 w.one("exact passed target evidence replaces absent failed successor",
 '    failed = regular(out, "proof_basis/target-1.json")\n    need(sha(failed) == "7b959c905073ab8c918f8f7689f12caf708ab3c8e53ae52ae40cbac67467c580" and\n         read_json(failed)["status"] == "failed", "Original failed LEFT evidence changed")',
 '    passed = regular(out, "proof_basis/target-0.json")\n    need(sha(passed) == "8548711df9b1cdb52e5a398439adc24e50c854ee409fec6f0ee62661b5860f88" and\n         read_json(passed)["status"] == "passed", "Original passed PrefixClock evidence changed")');
 w.all("empty excluded successor diagnostic","Failed LEFT and unreached target exclusions changed","Original empty unaccepted target set changed");
 w.all("target label","FourEdge","PrefixClock");
 w.all("result phase identity","ORIGINAL_AFTER_CROP623_FOUR_EDGE_PREFIX_INTAKE_PASS","ORIGINAL_AFTER_CROP623_PREFIX_CLOCK_INTAKE_PASS");
 out.wrapper=w.done();outer.runner=desc(cfg.controls+"/hosted_prefix_intake.py",pin(out.wrapper));out.outer=outer;out.outer_text=json(outer);
 let wf=edit("workflow",load(N+"baseline_workflow_text"));
 for(const [label,old,neu] of [
 ["lane identity","e8-four-edge-after-crop623-intake01","e8-prefix-clock-after-crop623-intake01"],
 ["controls prefix",oldControl,cfg.controls],
 ["original archive prefix",oldPrefix,cfg.original_prefix],
 ["original data ID","17995018342","18006919212"],
 ["wrapper plan SHA",pin(load(N+"baseline_outer_text")).sha256,pin(out.outer_text).sha256],
 ["original parts SHA","b3f0f1eabc31d783712cfde922d2b93aea00895ecf4cea19a6fdd29f3cab5bdd",partsPin.sha256],
 ["directory SHA","d52489c3f6f40b5d04679dadb44211f55fea056118d8be5a9d3d495946d56998",directoryPin.sha256],
 ["assembler filename","reassemble_four_edge_original.py","reassemble_prefix_clock_original.py"],
 ["acceptance filename","accepted_four_edge_root.json","accepted_prefix_clock_root.json"],
 ["direct existing bundle alias",cfg.original_prefix+"/original_output/result_packet/native_source/native_source.bundle",cfg.controls+"/assets/prefix_clock_native_source.bundle"],
 ["reconstruction receipt label","four-edge-original-reconstruction.json","prefix-clock-original-reconstruction.json"],
 ["proof retry field","original_four_edge_native_retried","original_prefix_clock_native_retried"],
 ["target label","FourEdge","PrefixClock"],
 ["passed original batch step","from the failed original batch","from the passed original batch"]
 ])wf.all(label,old,neu);
 wf.one("remove unused unprocessed original transport selector",'            /'+cfg.original_prefix+'/original_output/result_packet/transport_artifact.json\n',"");
 out.workflow=wf.done();
 for(const [role,oldRole,now] of [["outer","baseline_outer",out.outer],["result_plan","baseline_result_plan",out.result_plan]]){
 const old=load(N+oldRole),keys=[...new Set([...Object.keys(old),...Object.keys(now)])],groups=[];
 for(const k of keys)if(JSON.stringify(old[k])!==JSON.stringify(now[k]))groups.push({key:k,old:old[k],new:now[k]});
 out.derivations.push({role,kind:"JSON_ROOTS",baseline:pin(load(N+oldRole+"_text")),current:pin(json(now)),groups});
 }
 return out;
}
