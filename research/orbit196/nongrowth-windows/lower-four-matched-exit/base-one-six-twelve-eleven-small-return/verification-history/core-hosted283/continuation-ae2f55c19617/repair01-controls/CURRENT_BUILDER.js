
const H=new Function(load("dPair_H"))(),clone=x=>JSON.parse(JSON.stringify(x));
const {python,pyToJson}=new Function(load("cap_native283repair01_python_data_code")+";return {python,pyToJson};")();
const topDelta=new Function("H","clone",load("cap_native283repair01_metadata_code")+";return topDelta;")(H,clone);
const auth=load("cap_native283repair01_authority");if(!auth?.publication||!auth.source_path||!auth.audit_path||!auth.peer_path)throw Error("actual Root publication pending");
const get=n=>load("cap_native283repair01_baseline_"+n),S=load("cap_source283repair01_source"),A=load("cap_source283_audit"),P=load("cap_native283repair01_source_peer"),F=load("cap_native283repair01_failure");
const record=(raw,doc)=>({raw,pin:H.fingerprint(raw),...(doc?{doc}:{}),created:false,whole_read:false});
const json=doc=>record(JSON.stringify(doc,null,2)+"\n",doc);
const oldLine=load("cap_native283repair01_old_target_line"),oldTargets=pyToJson(oldLine.slice("TARGETS = ".length));
if(oldTargets.length!==1)throw Error("sole target");
const target=clone(oldTargets[0]),module=target.module,packet="research/checkpoints/base-one-six-twelve-eleven-small-return-core-hosted283";
const workflowPath=".github/workflows/p196-base-one-six-twelve-eleven-small-return-core.yml";
target.source_pin=[S.pin.bytes,S.pin.sha256];target.source_git_sha1=S.pin.git_blob_sha1;
target.source_review_blob=P.pin.git_blob_sha1;target.source_review_publication=auth.publication;target.source_review_path=auth.peer_path;
target.source_review_origin={kind:"immutable_git_commit_path",repository:"taco-jpg/p196-algorithm",commit:auth.publication,path:auth.peer_path,blob_sha:P.pin.git_blob_sha1,whole_read:true};
target.source_review_scope="Genuine Uniform952 measured283repair01 peer:164 current comparisons/8 assessments. Only15 definitionally equal local type aliases cover all17 actual failures. Original22/full22/whole272/SAME finish and2+2 queries exact; prior source suites retained. Current repair controls authored Cap950; independent Root review required.";
target.source_origin_publication=auth.publication;target.source_origin_root=auth.root;target.source_status="GENUINE_283REPAIR01_SOURCE_REVIEW_PASSED_NATIVE_PENDING";
const newLine="TARGETS = "+python([target]);if(get("runner").raw.split(oldLine).length!==2)throw Error("runner target unique");
const runner=record(get("runner").raw.replace(oldLine,newLine));const oldSHA=get("runner").pin.sha256;
if(get("workflow").raw.split(oldSHA).length-1!==2)throw Error("workflow two hashes");
const workflow=record(get("workflow").raw.split(oldSHA).join(runner.pin.sha256));
const oldTemplate=get("template").doc,t=clone(oldTemplate);
t.enabled=false;t.status="DISABLED_283REPAIR01_GENUINE_CURRENT_ROOT_CONTROL_REVIEW_REQUIRED";
for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_current_control_review"])t[k]=null;
t.approved_runner_sha256=runner.pin.sha256;t.approved_workflow_sha256=workflow.pin.sha256;
t.current_revision="283repair01";
t.prior_source_authority=clone(oldTemplate.current_source_authority);
t.current_source_authority={source:S.pin,audit:A.pin,source_peer:P.pin,source_publication:auth.publication,source_peer_publication:auth.publication,source_root:auth.root,source_origin:{commit:auth.publication,path:auth.source_path},audit_origin:{commit:auth.audit_publication,path:auth.audit_path},source_review_origin:target.source_review_origin,source_review_comparisons:164,source_review_assessments:8,source_review_status:"PASS_SOURCE_ONLY_NATIVE_REQUIRED",prior_source_suite_repeated:false};
t.current_source_peer=P.pin;
t.required_source_publication_binding={source_publication:auth.publication,source_peer_publication:auth.publication,source_root:auth.root,source_path:auth.source_path,audit_publication:auth.audit_publication,audit_path:auth.audit_path,source_peer_path:auth.peer_path,source_peer_blob:P.pin.git_blob_sha1,whole_exact_source_and_audit:true};
t.expected_current_control_reviewer="Root797 independently reviews this current Cap950 repair adapter; Uniform952 genuinely reviewed the exact current source.";
t.current_scope_qualification="283repair01 reuses actual original283 engine, owned paths and scope283core. Only TARGETS provenance/source and two derived workflow hashes change; exact57/61/217/121513816 closure and failure exporter remain unchanged.";
t.qualification="Disabled repair01 preparation after the complete actual283 source failure. Original consumed ACTIVATION.json stays untouched. Root supplies fresh task, current independent control peer, preparation, unique activation and latest live ledger.";
t.current_executed_baseline={status:"ACTUALLY_EXECUTED_FAILED_ORIGINAL283",head:F.doc.head,run:F.doc.run_id,job:F.doc.job_id,attempt:1,runner:get("runner").pin,workflow:get("workflow").pin,disabled_template:get("template").pin,source:load("cap_source283_source").pin,audit:A.pin,genuine_control_review:get("peer").pin,prior_comparisons:86,prior_assessments:12,old_suite_rerun:0,original_consumed_activation_path:packet+"/ACTIVATION.json",preserve_consumed_activation:true,upstream_engine_history_reference:get("template").pin};
t.original_failure={record:F.pin,origin:F.origin,raw_compile_log:load("cap_source283repair01_failure_log").pin,public_receipt:F.doc.public_receipt,whole_runner_seconds:F.doc.whole_runner_charge_seconds,leaf_compile_seconds:F.doc.leaf_compile_seconds,whole_counted_once_by_Root:true,charge_by_this_packet:false,no_admission:true};
const template=json(t);
const pinOrigin=(pin)=>({kind:"standalone_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:pin.git_blob_sha1});
const manifestPin={bytes:oldTemplate.closed_manifest_pin[0],sha256:oldTemplate.closed_manifest_pin[1],git_blob_sha1:"6188048a99ea29ae8c9002addace36f152c6ce59",mode:"100644"};
const identitiesPin={bytes:72802,sha256:oldTemplate.physical_custody_sha256,git_blob_sha1:"67eb968eee320f1fdaa26657791468a270be601c",mode:"100644"};
const rows=[
{path:packet+"/HOSTED_RUNNER.py",pin:runner.pin,origin:pinOrigin(runner.pin)},
{path:workflowPath,pin:workflow.pin,origin:pinOrigin(workflow.pin)},
{path:packet+"/ACTIVATION.TEMPLATE.json",pin:template.pin,origin:pinOrigin(template.pin)},
{path:packet+"/source/"+module+".lean.txt",pin:S.pin,origin:{commit:auth.publication,path:auth.source_path}},
{path:packet+"/source/"+module+"Audit.lean.txt",pin:A.pin,origin:{commit:auth.audit_publication,path:auth.audit_path}},
{path:packet+"/CURRENT_SOURCE_REVIEW.json",pin:P.pin,origin:{commit:auth.publication,path:auth.peer_path}},
{path:packet+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json",pin:manifestPin,origin:{commit:F.doc.head,path:packet+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"},status:"UNCHANGED_ACTUAL_BASELINE_REFERENCE"},
{path:packet+"/ACCEPTED_OBJECT_IDENTITIES_61.json",pin:identitiesPin,origin:{commit:F.doc.head,path:packet+"/ACCEPTED_OBJECT_IDENTITIES_61.json"},status:"UNCHANGED_ACTUAL_BASELINE_REFERENCE"}
];
const installation=json({schema:"p196-283repair01-exact-eight-file-installation-v1",status:"DISABLED_PREPARATION_ROOT_ONLY",files:rows,consumed_activation_must_not_be_touched:packet+"/ACTIVATION.json",fresh_root_control_review_alias:packet+"/CURRENT_CONTROL_REVIEW.json",fresh_control_review_and_native_authority:null,scope_id_retained:"283core",current_revision:"283repair01",provider_payloads_to_recopy:0});
const delta=json({schema:"p196-283repair01-exact-control-delta-v1",baseline:t.current_executed_baseline,runner:{before:get("runner").pin,after:runner.pin,groups:[{before:oldLine,after:newLine,occurrences:1}]},workflow:{before:get("workflow").pin,after:workflow.pin,groups:[{before:oldSHA,after:runner.pin.sha256,occurrences:2}]},disabled_template:topDelta(get("template").raw,template.raw),unchanged_manifest:manifestPin,unchanged_identities:identitiesPin,current_source:S.pin,current_full_audit:A.pin,current_source_peer:P.pin,complete_original_failure:F.pin,native:0,ref:0});
for(const[n,r]of Object.entries({runner,workflow,template,installation,delta}))store("cap_native283repair01_"+n,r);
store("cap_native283repair01_builder_state",{module,packet,workflowPath,target,oldTargets,manifestPin,identitiesPin,authority:auth});
return{runner:runner.pin,workflow:workflow.pin,template:template.pin,installation:installation.pin,delta:delta.pin};
