function derivePostSevenIntake(i,G){
const c=i.context,old=i.baseline,out={},inverse={schema:"p196.postseven-after-foundation624.exact-control-inverse.v1",text:{},json:{}};
const clone=x=>JSON.parse(JSON.stringify(x)),js=x=>JSON.stringify(x,null,2)+"\n";
const py=x=>x===null?"None":x===true?"True":x===false?"False":Array.isArray(x)?"["+x.map(py).join(", ")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>py(k)+": "+py(v)).join(", ")+"}":JSON.stringify(x);
function edit(role,text){const b=text,groups=[];return{replace(name,a,z,count){if(a===z)return;const parts=text.split(a),n=parts.length-1;if(!a||n===0||(count!==undefined&&n!==count))throw Error(role+" "+name+" occurrences "+n);const before=G.textPin(text),regions=[];let off=0;for(let j=0;j<n;j++){off+=parts[j].length;regions.push({before_start_utf16:off,after_start_utf16:off+j*(z.length-a.length)});off+=a.length;}text=parts.join(z);groups.push({name,old:a,new:z,occurrences:n,regions,before,after:G.textPin(text)});},constant(name,v){const m=text.match(new RegExp("^"+name+"\\s*=.*$","m"));if(!m)throw Error("constant "+name);this.replace("constant_"+name,m[0],name+" = "+py(v),1);},body(){return text;},finish(){let rev=text;for(const g of [...groups].reverse()){for(const r of [...g.regions].reverse()){const p=r.after_start_utf16;if(rev.slice(p,p+g.new.length)!==g.new)throw Error("inverse region "+g.name);rev=rev.slice(0,p)+g.old+rev.slice(p+g.new.length);}}if(rev!==b)throw Error("inverse "+role);inverse.text[role]={before:G.textPin(b),after:G.textPin(text),groups,group_count:groups.length,region_count:groups.reduce((a,g)=>a+g.occurrences,0),complete_forward_and_reverse:true};return text;}};}
function jd(role,b,a){const groups=[];for(const k of new Set([...Object.keys(b),...Object.keys(a)]))if(JSON.stringify(b[k])!==JSON.stringify(a[k]))groups.push({path:[k],before_exists:Object.hasOwn(b,k),before:b[k]??null,after_exists:Object.hasOwn(a,k),after:a[k]??null});inverse.json[role]={before:G.textPin(js(b)),after:G.textPin(js(a)),groups,group_count:groups.length};return js(a);}
const ci=c.ci,slug=c.branch.slice(9),dir=i.directory;let a=edit("assembler",old.assembler);
for(const[k,v]of Object.entries({ARCHIVE_SHA:c.original_archive.sha256,ARCHIVE_BYTES:c.original_archive.bytes,MANIFEST_SHA:c.original_parts.sha256,MANIFEST_BYTES:c.original_parts.bytes,PARTS_DIR:c.original_parts_path.replace(/\/PARTS.json$/,""),DIRECTORY_REL:ci+"/ORIGINAL_ARCHIVE_DIRECTORY.json",DIRECTORY_SHA:c.directory.sha256,DIRECTORY_BYTES:c.directory.bytes,MEMBER_SHA:c.original_member.sha256,MEMBER_BYTES:c.original_member.bytes,MEMBER_GIT:c.original_member.git_blob,MEMBER_CRC:c.original_member.crc32,MEMBER_COMPRESSED:c.original_member.compressed_bytes,MEMBER_REL:c.original_member.path}))a.constant(k,v);
a.replace("directory_schema","e8-foundation-saved-original-archive-directory-v1",dir.schema,1);a.replace("archive_id","18005811063",String(c.original_archive.artifact_id),2);a.replace("member_count","1959",String(c.original_archive.member_count),3);a.replace("expanded_bytes","298335578",String(c.original_archive.expanded_bytes),3);
if(c.original_archive.maximum_regular_member_bytes!==39635184||c.original_archive.part_count!==27)throw Error("new original maximum or part count needs separate binding");
out.assembler=a.finish();const ap=G.textPin(out.assembler),base=clone(old.outer),helpers=clone(base.helpers);
for(const v of Object.values(helpers))v.path=v.path.replace(c.old_ci,ci);
helpers.delta_content={path:ci+"/restore_foundation624.py",sha256:i.input_transport_pin.sha256,bytes:i.input_transport_pin.bytes};
helpers.delta_parts={path:ci+"/reassemble_foundation624.py",sha256:i.delta_assembler_pin.sha256,bytes:i.delta_assembler_pin.bytes};
helpers.result_parts={path:ci+"/reassemble_postseven_original.py",sha256:ap.sha256,bytes:ap.bytes};
const artifacts={base:clone(base.artifacts.base),delta:{archive:{bytes:c.input_packed.bytes,sha256:c.input_packed.sha256},manifest_sha256:c.input_packed.manifest_sha256,parts_manifest:{path:c.input_parts_path,sha256:c.input_parts.sha256,bytes:c.input_parts.bytes}}};
const source={base_commit:c.native_context.source_bundle_base_commit,base_tree:base.source.base_tree,commit:c.source.source_commit,tree:c.source.source_tree,bundle:{path:c.source_bundle.path,sha256:c.source_bundle.sha256,bytes:c.source_bundle.bytes},proof_plan_path:c.source.source_plan.path,proof_plan_sha256:c.source_plan.sha256,proof_plan_bytes:c.source_plan.bytes};
const originalIntake={...clone(base.original_intake),controller_sha256:i.helper_pin.sha256,plan:{path:ci+"/actual_parent/source_pins.json",sha256:c.input_plan.sha256,bytes:c.input_plan.bytes}};
const resultControl={...clone(base.result_intake)};delete resultControl.plan;resultControl.controller_path=ci+"/intake_after_scalar_moving622_reuse.py";
const resultFile={path:c.original_member.path,sha256:c.original_member.sha256,bytes:c.original_member.bytes,git_blob:c.original_member.git_blob};
const resultArtifact={archive:{bytes:resultFile.bytes,sha256:resultFile.sha256},file:resultFile,outer_manifest:{path:c.original_parts_path,sha256:c.original_parts.sha256,bytes:c.original_parts.bytes},directory:{path:ci+"/ORIGINAL_ARCHIVE_DIRECTORY.json",sha256:c.directory.sha256,bytes:c.directory.bytes}};
const approvals={postseven:{path:ci+"/accepted_postseven_root.json",sha256:c.acceptance.sha256,bytes:c.acceptance.bytes},foundation:{path:ci+"/accepted_foundation624_root.json",sha256:c.input_acceptance.sha256,bytes:c.input_acceptance.bytes},target_receipt:{path:ci+"/accepted_postseven_target.json",sha256:i.target_pin.sha256,bytes:i.target_pin.bytes}};
let w=edit("wrapper",old.wrapper);
w.replace("unit_slug","e8-foundation-after-crop623-intake01",slug);w.replace("control_path",c.old_ci,ci);
w.replace("unit_description","Metadata-only accepted Foundation prefix continuation over exact Crop623. No proof is invoked.","Metadata-only accepted PostSeven prefix continuation over exact Foundation624. No proof is invoked.",1);
w.replace("actual_parent_root","accepted623","accepted624");w.replace("restoration_label","restore623","restore624");w.replace("parent_labels_before_current_bindings","Crop623","Foundation624");w.replace("parent_lower_labels_before_current_bindings","crop623","foundation624");
for(const[k,v]of Object.entries({SCHEMA:"e8-postseven-after-foundation624-original-results-intake-plan-v1",SOURCE:source.commit,SOURCE_TREE:source.tree,SOURCE_PLAN_PATH:source.proof_plan_path,SOURCE_PLAN_SHA:source.proof_plan_sha256,SOURCE_PLAN_BYTES:source.proof_plan_bytes,BUNDLE_SHA:source.bundle.sha256,BUNDLE_BYTES:source.bundle.bytes,PARENT_INTAKE:i.helper_pin.sha256,INPUT_TRANSPORT:i.input_transport_pin.sha256,RESULT_INTAKE:i.helper_pin.sha256,ORIGINAL_RESULT_FILE:resultFile,PARENT:c.actual_input,DELTA_ZIP:artifacts.delta.archive,DELTA_ARCHIVE_PATH:c.input_packed.path,DELTA_MANIFEST:artifacts.delta.manifest_sha256,HELPERS:helpers,ARTIFACTS:artifacts,SOURCE_BINDING:source,ORIGINAL_INTAKE:originalIntake,RESULT_CONTROL:resultControl,TARGET_COUNTS:c.target_counts,EXPECTED_RESULT:c.expected_result,RESULT_ARTIFACT:resultArtifact,APPROVALS:approvals,TARGET_ORDER:c.target_order,ACCEPTED_TARGET_ORDER:[c.selected_module],PARENT_ANCESTRY:c.input_ancestry}))w.constant(k,v);
w.replace("parent_status","CROP623","FOUNDATION624");
const beforeApproval=w.body().slice(w.body().indexOf("    foundation_approval ="),w.body().indexOf("    for item in ARTIFACTS.values():"));
const afterApproval=`    postseven_approval = read_json(pinned(controls, APPROVALS["postseven"]))
    foundation_approval = read_json(pinned(controls, APPROVALS["foundation"]))
    target = read_json(pinned(controls, APPROVALS["target_receipt"]))
    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]
    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and
         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {
             "source_sha256": postseven_approval["source"]["sha256"],
             "object_sha256": postseven_approval["object"]["sha256"],
             "receipt_sha256": postseven_approval["target_receipt"]["sha256"]},
         "Accepted PostSeven source/object/receipt differs from original result plan")
    need(postseven_approval["schema"] == "p196.postseven-original-native-acceptance.v1" and
         postseven_approval["status"] == "LEAN_VERIFIED_ORIGINAL_PASSED_PREFIX_ACCEPTED" and
         postseven_approval["accepted_module_count"] == 1 and
         postseven_approval["accepted_endpoint_count"] == 2 and
         postseven_approval["module"] == ACCEPTED_TARGET_ORDER[0] and
         postseven_approval["endpoints"] == ${py(c.selected_endpoints)} and
         postseven_approval["accepted_inputs"]["pairs"] == PARENT["pairs"] and
         postseven_approval["accepted_inputs"]["required_count"] == 102 and
         postseven_approval["accepted_inputs"]["map"]["sha256"] == PARENT["modules_sha256"] and
         postseven_approval["accepted_inputs"]["authority"]["sha256"] == APPROVALS["foundation"]["sha256"] and
         postseven_approval["accepted_inputs"]["all624_records_byte_equivalent"] is True and
         postseven_approval["native"]["head"] == "4e60d45ef106be431875f70061acceff8db9ffb6" and
         postseven_approval["native"]["run"] == 52227803616 and
         postseven_approval["native"]["job"] == 161508380143 and
         postseven_approval["native"]["attempt"] == 1 and
         postseven_approval["native"]["whole_batch"] == "failed" and
         postseven_approval["native"]["selected_target"] == "passed" and
         postseven_approval["strict_receipt"] == ${py(i.acceptance.strict_receipt)} and
         postseven_approval["replay_receipt"] == ${py(i.acceptance.replay_receipt)} and
         postseven_approval["imported_audit_receipt"] == ${py(i.acceptance.imported_audit_receipt)} and
         postseven_approval["standard_axioms"] == ${py(i.acceptance.standard_axioms)} and
         postseven_approval["scope"]["failed_LateFifteen_excluded"] is True and
         postseven_approval["new_derived_input_map"] is None,
         "Exact accepted PostSeven prefix approval changed")
    need(target["status"] == "passed" and target["stage"] == "complete" and
         target["module"] == ACCEPTED_TARGET_ORDER[0] and
         target["source_sha256"] == postseven_approval["source"]["sha256"] and
         target["object_sha256"] == postseven_approval["object"]["sha256"] and
         target["endpoints"] == postseven_approval["endpoints"] and
         target["completed_predecessors"] == [] and target["predecessor_objects"] == {} and
         target["axioms"] == postseven_approval["standard_axioms"] and
         target["source_unchanged"] is True and target["object_unchanged"] is True and
         target["object_unchanged_after_replay"] is True and
         target["strict_object_and_replayed_object_identical"] is True and
         all(target[key]["status"] == "passed" and target[key]["exit_code"] == 0 and
             target[key]["wall_timeout"] is False for key in ("build", "replay", "endpoint_audit")),
         "Accepted original strict/replay/imported-audit evidence changed")
    need(foundation_approval["schema"] == "p196.e8.root-actual-foundation-on-crop624-admission.v1" and
         foundation_approval["status"] == "ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_FOUNDATION" and
         foundation_approval["actual"]["count"] == PARENT["pairs"] and
         foundation_approval["actual"]["map"]["sha256"] == PARENT["modules_sha256"] and
         foundation_approval["actual"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         foundation_approval["actual"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         foundation_approval["actual"]["complete_existing_records_unchanged"] == 623 and
         foundation_approval["actual"]["added_module"] == "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion" and
         foundation_approval["verification"]["failed"] == 0 and
         foundation_approval["verification"]["all_original623_records_exact"] is True,
         "Exact actual Foundation624 parent approval changed")
`;
w.replace("accepted_postseven_and_foundation_schema",beforeApproval,afterApproval,1);
w.replace("one_target_two_endpoints",'TARGET_COUNTS["modules"] == 3 and expected["accepted_endpoint_count"] == 1','TARGET_COUNTS["modules"] == 2 and expected["accepted_endpoint_count"] == 2',1);
w.replace("two_target_scope","Exact one-target Foundation prefix from the original three-target batch is required","Exact one-target PostSeven prefix from the original two-target batch is required",1);
w.replace("native_run_id","e8-native-fixed-foundation624-sevenfifteenthree02-52180825476",c.native_transport.native_run_id,1);
w.replace("required_original_df79_bytes",'"sha256": RESULT_INTAKE, "bytes": 78898','"sha256": RESULT_INTAKE, "bytes": 89911',1);
w.replace("result_plan_status","ORIGINAL_FOUNDATION_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN","ORIGINAL_POSTSEVEN_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",1);
w.replace("parent_serial_edges",'actual["forest_ancestry"]["serial_native_edges"] == 1','actual["forest_ancestry"]["serial_native_edges"] == 2',1);
w.replace("parent_depth",'actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 17','actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 18',1);
w.replace("successor_ancestry",'ancestry["serial_native_edges"] == 2 and ancestry["maximum_effective_ancestry_depth"] == 18','ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19',1);
w.replace("target_endpoint_count",'len(core["endpoints"]) == 1','len(core["endpoints"]) == 2 and core["endpoints"] == '+py(c.selected_endpoints),1);
w.replace("failed_receipt_sha","dc8f726101fb13f4806908258adfe65a094886f96b87ff202f090be1e0d2c7cc",c.failed_target.sha256,1);
w.replace("failure_label","Failed PostSeven and unreached LateFifteen exclusions changed","Failed LateFifteen exclusion changed",1);
w.replace("failed_target_label","Original failed PostSeven evidence changed","Original failed LateFifteen evidence changed",1);
w.replace("target_labels","Foundation prefix","PostSeven prefix");w.replace("target_source_label","Accepted Foundation source/object/prefix provenance changed","Accepted PostSeven source/object/prefix provenance changed",1);w.replace("batch_label","C3native02","PostLate native01");w.replace("intake_status","ORIGINAL_AFTER_FOUNDATION624_FOUNDATION_PREFIX_INTAKE_PASS","ORIGINAL_AFTER_FOUNDATION624_POSTSEVEN_PREFIX_INTAKE_PASS");
out.wrapper=w.finish();const wp=G.textPin(out.wrapper);
const resultPlan=clone(i.input_plan);resultPlan.status="ORIGINAL_POSTSEVEN_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN";resultPlan.transport_artifact=clone(c.native_transport);out.result_plan=jd("result_plan",i.input_plan,resultPlan);const rp=G.textPin(out.result_plan);
const outer={...clone(base),schema:"e8-postseven-after-foundation624-original-results-intake-plan-v1",branch:c.branch,workflow_path:c.workflow,runner:{path:ci+"/hosted_prefix_intake.py",sha256:wp.sha256,bytes:wp.bytes},helpers,artifacts:{...artifacts,original_result:resultArtifact},source,original_intake:originalIntake,result_intake:{...resultControl,plan:{path:ci+"/actual_result/source_pins.json",sha256:rp.sha256,bytes:rp.bytes}},accepted_parent:c.actual_input,expected_result:c.expected_result,approvals};
out.outer=jd("outer",base,outer);out.directory=jd("directory",old.directory,dir);out.inverse=inverse;return out;
}
