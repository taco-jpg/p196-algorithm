function prepareTupleGate(I,H,L,PY){
const B=I.baseline,F={},J=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x)),checks=[];
const C=(n,b)=>{checks.push({name:n,status:b?"PASS":"FAIL"});if(!b)throw Error(n);};
const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const S=JSON.parse(B["scope.json"]),oldScope=copy(S),T=S.targets[0],R=JSON.parse(I.source_review_text);
let expected=B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"];
for(const [a,b]of I.source_delta.replacements){C("unique source frame",expected.split(a).length===2);expected=expected.replace(a,b);}
C("exact two terms",expected===I.source&&H(I.source).bytes===21441);
C("same audit",I.audit===B["sources/ImportedAudit1.lean.txt"]);
const od=L.declarations(B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"]),nd=L.declarations(I.source);
C("17 identical types",od.length===17&&nd.length===17&&od.every((d,k)=>d.name===nd[k].name&&d.raw_type===nd[k].raw_type));
C("16 other declarations",od.filter((d,k)=>d.whole===nd[k].whole).length===16);
C("current genuine",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.reviewed_commit===I.source_origin.commit&&R.checks_failed===0&&R.blockers.length===0&&!R.native_acceptance);
C("complete type",R.full_expanded_audit_matches_public_type_byte_for_byte&&R.module===T.module&&stable(R.endpoints)===stable(T.endpoints));
for(const role of ["source","audit"]){const o=I[role+"_origin"],p=H(I[role]),r=R[role];
C("current "+role,r.commit===o.commit&&r.path===o.path&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob);
for(const k of ["commit","path"])T[role+"_origin_"+k]=o[k];
for(const k of ["bytes","sha256","git_blob"])T[role+"_"+k]=p[k];}
T.original_source_review={...I.source_review_origin,local_file:"reviews/FourElevenEvenThirdIncomingProfile.COMBINED_REVIEW.json"};
Object.assign(S,{status:"UNFROZEN",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null});
const beforeDesc=H(stable(oldScope.targets)).sha256,descriptor=H(stable(S.targets)).sha256;
C("old descriptor",beforeDesc===I.baseline_descriptor);
const oldLine='TARGET_DESCRIPTOR_SHA="'+beforeDesc+'"',newLine='TARGET_DESCRIPTOR_SHA="'+descriptor+'"',before=B["prepare_affine_nine_consumers_gate.py"];
C("one constant",before.split(oldLine).length===2);
const controller=before.replace(oldLine,newLine),br=PY(before),ar=PY(controller);
C("whole inverse",controller.replace(newLine,oldLine)===before);
C("all35 regions unchanged",br.length===35&&ar.length===35&&br.every((r,k)=>r.name===ar[k].name&&r.body===ar[k].body));
C("same47157 bytes",H(controller).bytes===47157);
for(const name of ["old_root_review","old_peer_review"]){const r=JSON.parse(I[name]);C(name,r.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&r.reviewed_commit===I.baseline_core&&r.controller.sha256===H(before).sha256&&r.workflow.sha256===H(B["research-serotine95-affine-nine-consumers.yml.txt"]).sha256);}
const nr=JSON.parse(I.native_result),diag=JSON.parse(I.native_diagnostic);
C("failed original identity",nr.identity.head===I.native_head&&nr.identity.run_id===52083563728&&nr.identity.job_id===161045697811&&nr.accepted_module_count===0&&nr.checks_failed===0);
C("localized original diagnostic",stable(diag.failed_lines)==="[207,212]"&&diag.compile_returncode===1&&diag.source_pin.sha256===H(B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"]).sha256);
F["scope.json"]=J(S);F["prepare_affine_nine_consumers_gate.py"]=controller;
F["sources/FourElevenEvenThirdIncomingProfile.lean.txt"]=I.source;F["reviews/FourElevenEvenThirdIncomingProfile.COMBINED_REVIEW.json"]=I.source_review_text;
const api=JSON.parse(B["SOURCE_API_BINDINGS.json"]),a=api.targets[0];
Object.assign(a,{source_origin:I.source_origin,audit_origin:I.audit_origin,source_review:T.original_source_review,genuine_source_review_final:I.source_review_final,genuine_source_review_final_receipt:I.source_review_receipt,source_final_qualification:I.source_review_qualification,author_final:I.author_final,author_documents:I.author_documents,preparer_mathematical_reexecution:false});
api.authorship="Incoming repairs exactly two proof terms; R126 independently reviews the current source/API delta. Root copies the approved source/audit/report and changes one descriptor constant.";
F["SOURCE_API_BINDINGS.json"]=J(api);
const contract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]);
Object.assign(contract,{reviewed_commit:null,source_snapshot:null,target_descriptor_sha256:descriptor});
contract.roles.controller={path:I.gate+"/prepare_affine_nine_consumers_gate.py",...H(controller)};
F["CONTROL_REVIEW_CONTRACT.json"]=J(contract);
const ready=JSON.parse(B["READINESS.json"]);
Object.assign(ready,{status:"SOURCE_TUPLE_DELTA_BOUND_CONTROLS_PENDING",source_commit:null,target_descriptor_sha256:descriptor,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,required_source_review_ancestors:[I.source_review_final]});
F["READINESS.json"]=J(ready);
const delta={schema:"p196-one-four-even-tuple-control-delta-v1",baseline_core:I.baseline_core,baseline_final:I.baseline_final,retired:I.retired,source_delta:I.source_delta,controller:{before:H(before),after:H(controller),before_constant:oldLine,after_constant:newLine,whole_inverse:true,unchanged_regions:35,unchanged_whole_callables:32,unchanged_nested_closures:2},workflow:{pin:H(B["research-serotine95-affine-nine-consumers.yml.txt"]),unchanged:true},scope:{before:oldScope,after:S},old_descriptor:beforeDesc,new_descriptor:descriptor,counts:{modules:1,endpoints:1,stages:3,old_imports:6,grafts:111},limits_unchanged:true,restoration_unchanged:true};
F["CONTROL_DELTA.json"]=J(delta);
F["FUNCTION_BINDINGS.json"]=J({schema:"p196-one-four-even-tuple-function-bindings-v1",...delta.controller,regions:br.map(r=>({name:r.name,kind:r.kind,pin:H(r.body),unchanged:true}))});
F["SOURCE_TUPLE_REPAIR_BINDINGS.json"]=J({schema:"p196-current-tuple-source-bindings-v1",source:I.source_origin,audit:I.audit_origin,report:I.source_review_origin,final:I.source_review_final,receipt:I.source_review_receipt,source_delta:I.source_delta,author_final:I.author_final,author_documents:I.author_documents,author_reproduction_correction:I.author_reproduction_correction,native_failure:I.native_result_origin,preparer_source_edit:false,native_pending:true});
const pm=JSON.parse(B["PREPARATION_MANIFEST.json"]);
Object.assign(pm,{schema:"p196-one-four-even-tuple-preparation-v1",status:"UNFROZEN_CURRENT_CONTROLS_PENDING",source_commit:null,reviewed_commit:null,target_descriptor_sha256:descriptor,baseline_core:I.baseline_core,baseline_final:I.baseline_final,preparation_evidence_base:I.publication_parent,preparation_evidence_tree:I.publication_tree,actual_retired_native_head:I.retired,publication_parent:I.publication_parent,additional_ancestry:[],actual_prior_accepted_modules:0,actual_prior_accepted_endpoints:0,actual_prior_failed:nr.partition.failed,actual_prior_unattempted:nr.partition.unattempted,controller_substitutions:1,workflow_substitutions:0,total_regions:35,unchanged_regions:35,whole_callables:32,unchanged_callables:32,nested_closures:2,unchanged_nested_closures:2,genuine_source_reports:[T.original_source_review],current_source_review_final_ancestors:[I.source_review_final],current_controls:{root:null,independent:null},activation_allowed:false,expected_native_head:null,serialized_reproduction:"preparation/one_four_even_tuple/REPRODUCTION.json",generated_file_pins:"preparation/one_four_even_tuple/GENERATED_FILE_PINS.json",input_manifest:"preparation/one_four_even_tuple/INPUTS_MANIFEST.json",current_failure_is_localized:true,old_control_checks_reexecuted:false,original196_status:"UNDECIDED"});
F["CHECKPOINT.md"]="# One FourEven tuple-proof successor\n\nP196 remains UNDECIDED. Two measured failing proof terms are corrected in the independently reviewed source. Every public type and the audit remain unchanged. This preparation changes one descriptor constant while preserving all35 controller regions,32 whole callables,2 nested closures, workflow, six accepted imports,111 original grafts, runtime limits and accepted-proof replay restrictions. Prior current compilation failed without an object. Current controls and native execution are pending. Earlier broad controls are inherited by byte equality, not rerun. Source author runner correction is explicit in SOURCE_TUPLE_REPAIR_BINDINGS.json.\n";
const result={schema:"p196-one-four-even-tuple-preparation-checks-v1",status:"STATIC_DELTA_PASS_CONTROLS_PENDING",checks_passed:checks.length,checks_failed:0,checks,old_control_checks_reexecuted:false,native_calls:0,original_payload_requests:0,accepted_proof_reexecutions:0,original196_status:"UNDECIDED"};
F["AUTHOR_CHECKS.json"]=J(result);pm.author_checks={checks_passed:checks.length,checks_failed:0};F["PREPARATION_MANIFEST.json"]=J(pm);
return{files:F,result,descriptor,scope:S,contract,controller_pin:H(controller),source_delta:I.source_delta};
}
