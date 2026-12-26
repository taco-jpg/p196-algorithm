#!/usr/bin/env node
"use strict";
// Static review reproduction only. Reads the bundled immutable text inputs.
// No network, compiler, checker, archive reconstruction, intake, or ref action.
const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
function H(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function regions(s){const lines=s.split("\n"),off=[0];for(let i=0;i<lines.length;i++)off.push(off.at(-1)+lines[i].length+1);const decl=[];for(let i=0;i<lines.length;i++){const m=lines[i].match(/^(\s*)(def|class) ([A-Za-z_]\w*)/);if(!m)continue;const ind=m[1].length;let j=i+1;for(;j<lines.length;j++){if(!lines[j].trim()||/^\s*#/.test(lines[j]))continue;if(lines[j].length-lines[j].trimStart().length<=ind)break;}let body=s.slice(off[i],off[j]);const parents=decl.filter(x=>x.start<i&&x.end>i&&x.ind<ind);const name=[...parents.map(x=>x.short),m[3]].join(".");decl.push({name,short:m[3],kind:m[2],start:i,end:j,ind,body});}return decl;}
function verifyControls(C,S,H,regions){
 const checks=[],typeMaps=[],regionResults=[];
 const add=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 const parse=r=>JSON.parse(r.content);
 for(const [group,records]of Object.entries({core:C.core,final:C.final,baseline:C.baseline}))
  for(const [n,r]of Object.entries(records))add("hash_"+group+"_"+n,!!r&&pin(H(r.content),r.pin));
 for(const s of S)for(const n of ["source","audit","review"])add("hash_target"+s.index+"_"+n,pin(H(s[n].content),s[n].pin));
 const scope=parse(C.core["scope.json"]),fs=parse(C.final["scope.json"]),contract=parse(C.final["CONTROL_REVIEW_CONTRACT.json"]),project=parse(C.core["PROJECT_CLOSURE.json"]),types=parse(C.core["FULL_TYPE_INVENTORY.json"]),delta=parse(C.core["CONTROL_DELTA.json"]),prior=parse(C.baseline.review);
 const body=C.core["prepare_affine_nine_consumers_gate.py"].content,workflow=C.core["research-serotine95-affine-nine-consumers.yml.txt"].content;
 add("prior_review_genuine",prior.schema==="p196-r95-nine-one-fifth-nine-two-control-review-v1"&&prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&prior.reviewed_commit==="5013c843838d9a8b2751680a2c8b3457dae4abe7"&&prior.checks_failed===0&&eq(prior.blockers,[]));
 for(const [role,before,after]of [["controller",C.baseline.controller.content,body],["workflow",C.baseline.workflow.content,workflow]]){
  const d=delta[role];add(role+"_before_pin",pin(H(before),d.baseline));add(role+"_after_pin",pin(H(after),d.current));
  let f=before,b=after;
  for(const [i,p]of d.ordered_substitutions.entries()){add(role+"_forward_"+i,f.split(p.before).length-1===p.occurrences,{id:p.id});f=f.split(p.before).join(p.after);}
  add(role+"_whole_forward",f===after);
  for(const [i,p]of [...d.ordered_substitutions].reverse().entries()){add(role+"_inverse_"+i,b.split(p.after).length-1===p.occurrences,{id:p.id});b=b.split(p.after).join(p.before);}
  add(role+"_whole_inverse",b===before);
 }
 add("patch_counts",delta.controller.ordered_substitutions.length===32&&delta.workflow.ordered_substitutions.length===6);
 const br=regions(C.baseline.controller.content),cr=regions(body),bindings=parse(C.core["FUNCTION_BINDINGS.json"]);
 add("region_inventory",br.length===35&&cr.length===35&&bindings.regions.length===35);
 for(const r of bindings.regions){
  const b=br.find(x=>x.name===r.name),c=cr.find(x=>x.name===r.name),same=b?.body===c?.body;
  add("region_"+r.name,!!b&&!!c&&pin(H(b.body),r.before)&&pin(H(c.body),r.after)&&same===r.byte_identical);
  regionResults.push({name:r.name,kind:r.kind,byte_identical:same,before:r.before,after:r.after});
 }
 for(const name of ["restore_original_imports","NativeGate.stage","NativeGate.stage.kill_group","NativeGate.stage.interrupt","NativeGate.direct_dependencies","NativeGate.require_integrity","native_limits","child_limits","observed_axioms"])
  add("protected_"+name,br.find(x=>x.name===name)?.body===cr.find(x=>x.name===name)?.body);
 add("runtime_provider_unchanged",C.core["original_provider.py"].pin.sha256===prior.original_provider.sha256);
 add("resource_caps",body.includes("CAP=8*1024**3\nBUDGET=1200")&&body.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&workflow.includes("ulimit -v 8388608")&&workflow.includes("fetch-depth: 2"));
 add("exact_scope_counts",scope.new_module_count===6&&scope.new_endpoint_count===11&&scope.new_native_stages===18&&scope.old_module_count===5);
 add("unfrozen_approval_state",fs.status==="UNFROZEN"&&fs.activation_base===null&&fs.root_control_review===null&&fs.independent_control_review===null);
 add("core_identity_bound",fs.source_commit===C.identity.core&&contract.reviewed_commit===C.identity.core&&contract.source_snapshot===C.identity.core);
 const serialized=JSON.stringify(canon(scope.targets)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 add("target_descriptor",H(serialized).sha256===contract.target_descriptor_sha256&&body.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
 add("Source35_last",scope.targets.at(-1).module.endsWith(".Source35FifthColumnConstraint"));
 add("eleven_unique_endpoints",new Set(scope.targets.flatMap(t=>t.endpoints)).size===11);
 add("old_new_disjoint",scope.targets.every(t=>!project.old_modules.some(m=>m.module===t.module)));
 add("project_counts",project.new_module_count===6&&project.new_endpoint_count===11&&project.new_native_stages===18&&project.old_module_count===5&&types.new_module_count===6&&types.new_endpoint_count===11);
 add("native_summary_counts",body.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,')&&body.includes('"endpoint_count":11,"explicit_imported_types":11,')&&body.includes('"old_source_object_files_unchanged":10,')&&body.includes("assert len(self.receipts)==18 and len(self.accepted)==6"));
 const seen=new Set();for(const t of project.old_modules.concat(project.new_modules)){add("dependency_order_"+t.module,t.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(t.module);}
 add("project_order_exact",eq(project.project_order,project.old_modules.map(x=>x.module).concat(scope.targets.map(x=>x.module)))&&project.old_modules.length===5);
 const inputPins=JSON.parse(body.slice(body.indexOf("INPUT_PINS=")+11,body.indexOf("\nCONTROL_PATHS=")));
 for(const [n,p]of Object.entries(inputPins)){const r=C.core[n];add("input_pin_"+n,!!r&&r.pin.bytes===p.bytes&&r.pin.sha256===p.sha256);}
 const tree=C.packet_tree.data;add("core_tree_complete",tree.truncated===false);
 const entry=p=>tree.tree.find(x=>x.path===p);
 for(const [role,p]of Object.entries(contract.roles)){const local=p.path.slice(C.identity.prefix.length+1),r=C.core[local],e=entry(local);add("contract_role_"+role,!!r&&pin(r.pin,p)&&e?.sha===p.git_blob&&e?.size===p.bytes&&e?.mode==="100644"&&e?.type==="blob");}
 add("exact_eight_roles",Object.keys(contract.roles).length===8);
 for(const s of S){
  const i=s.index,t=scope.targets[i],r=parse(s.review),src=s.source.content,aud=s.audit.content,tag="target"+i;
  add(tag+"_peer_pass",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&eq(r.blockers,[]));
  add(tag+"_peer_target",r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints));
  for(const [role,x]of [["source",s.source],["audit",s.audit]]){
   const p=r[role];add(tag+"_"+role+"_origin",p.commit===x.commit&&p.path===x.path&&x.commit===t[role+"_origin_commit"]&&x.path===t[role+"_origin_path"]&&x.pin.bytes===t[role+"_bytes"]&&x.pin.sha256===t[role+"_sha256"]&&x.pin.git_blob===t[role+"_git_blob"]&&p.git_blob_sha1===x.pin.git_blob&&p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256);
   const e=entry(t[role+"_path"].slice(C.identity.prefix.length+1));add(tag+"_"+role+"_local",e?.type==="blob"&&e?.mode==="100644"&&e?.sha===x.pin.git_blob&&e?.size===x.pin.bytes);
  }
  const p=t.original_source_review,e=entry(p.local_file);add(tag+"_review_binding",s.review.commit===p.commit&&s.review.path===p.path&&pin(s.review.pin,p)&&e?.sha===p.git_blob&&e?.size===p.bytes&&e?.mode==="100644");
  add(tag+"_imports",eq(src.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),t.imports)&&eq(aud.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),[t.module]));
  const pub={},exp={};
  for(const m of src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pub[t.module+"."+m[1]]=src.slice(m.index+m[0].length,src.indexOf(":=",m.index+m[0].length)).trim();
  const ex=[...aud.matchAll(/^example\b/gm)];for(const [j,m]of ex.entries())exp[t.endpoints[j]]=aud.slice(m.index+m[0].length,aud.indexOf(":=",m.index+m[0].length)).trim();
  add(tag+"_full_types",eq(Object.keys(pub),t.endpoints)&&eq(pub,exp)&&eq(pub,r.full_public_types)&&eq(exp,r.full_expanded_types)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const inv=types.modules.find(x=>x.module===t.module);add(tag+"_inventory",!!inv&&eq(inv.endpoints,t.endpoints)&&eq(inv.full_public_types,pub)&&eq(inv.full_expanded_types,exp));
  add(tag+"_type_count",ex.length===t.explicit_imported_types&&ex.length===t.endpoints.length);
  const cs=[...src.matchAll(/^#print axioms (.+)$/gm)],ca=[...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ns=src.indexOf("namespace "+t.module+"\n"),en=src.lastIndexOf("end "+t.module),resolved=cs.map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]);
  add(tag+"_axiom_commands",eq(cs.map(m=>m[1]),t.source_axiom_commands)&&eq(ca,t.audit_axiom_commands)&&eq(ca,t.endpoints)&&eq(resolved,t.endpoints)&&eq(resolved,t.source_axiom_resolved_endpoints)&&cs.every(m=>ns<m.index&&m.index<en));
  typeMaps.push({module:t.module,endpoints:t.endpoints,full_public_types:pub,full_expanded_types:exp});
 }
 for(const f of parse(C.core["METADATA_DELTA.json"]).whole_frames)add("metadata_frame_"+f.name,f.before===C.baseline[f.name].content&&f.after===C.core[f.name].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin));
 for(const f of parse(C.final["FINAL_BINDING_DELTA.json"]).frames)add("final_frame_"+f.name,f.before===C.core[f.name].content&&f.after===C.final[f.name].content);
 const finalNames=["scope.json","CONTROL_REVIEW_CONTRACT.json","PREPARATION_MANIFEST.json","READINESS.json","INPUT_MANIFEST.json","FINAL_BINDING_DELTA.json","CORE_READBACK_RECEIPT.json","PUBLICATION_READBACK.json"].sort();
 add("final_documentary_only",C.comparison.too_large!==true&&eq(C.comparison.files.map(x=>x.filename.slice(C.identity.prefix.length+1)).sort(),finalNames)&&C.comparison.merge_base_commit.sha===C.identity.core);
 const freeze=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review"]);add("scope_nonfreeze_preserved",eq(Object.fromEntries(Object.entries(scope).filter(([k])=>!freeze.has(k))),Object.fromEntries(Object.entries(fs).filter(([k])=>!freeze.has(k)))));
 const grafts=parse(C.core["ORIGINAL_GIT_BINDINGS.json"]);add("graft_inventory",grafts.grafts.length===80&&grafts.original_payload_downloads===0);
 for(const [i,g]of grafts.grafts.entries()){const e=entry(g.path);add("graft_"+i,e?.sha===g.git_blob&&e?.size===g.bytes&&e?.type==="blob"&&e?.mode==="100644");}
 add("foundation_grafts_exact",eq(grafts.grafts.slice(0,4),prior.original_foundation.grafts));
 return{checks,types:typeMaps,regions:regionResults,checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length};
}
function verifyRestoration(R,C,H,regions){
 const checks=[],add=(id,ok,details)=>checks.push({id,status:ok?"PASS":"FAIL",...(details===undefined?{}:{details})});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pin=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const parse=x=>JSON.parse(x.content);
 const rel=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!s.split("/").some(x=>x===".."||x==="."||x==="");
 const path=(o,p)=>p.reduce((v,k)=>v[k],o);
 for(const [name,r]of Object.entries(R).filter(([k])=>k!=="evidence"))add("restoration_input_"+name,pin(H(r.content),r.pin));
 const d=parse(R.descriptor),delta=parse(R.delta),contract=parse(R.contract);
 const base=regions(R.baseline.content),now=regions(R.helper.content);
 const body=(a,n)=>a.find(x=>x.name===n)?.body;
 add("six_function_inventory",eq(now.map(x=>x.name),["fetch_commit","bound_origin","checked_member","stored_original_members","restore_additional_module","restore"]));
 for(const n of delta.exact_reused_functions)add("exact_function_"+n,body(base,n)===body(now,n));
 let forward=body(base,delta.changed_function);
 for(const [i,p]of delta.ordered_substitutions.entries()){add("forward_patch_"+i,forward.split(p.before).length-1===p.occurrences);forward=forward.replace(p.before,p.after);}
 add("whole_forward_exact",forward===body(now,delta.changed_function));
 let inverse=body(now,delta.changed_function);
 for(const [i,p]of [...delta.ordered_substitutions].reverse().entries()){add("inverse_patch_"+i,inverse.split(p.after).length-1===p.occurrences);inverse=inverse.replace(p.after,p.before);}
 add("whole_inverse_exact",inverse===body(base,delta.changed_function));
 add("delta_three_exact",delta.ordered_substitutions.length===3&&eq(delta.exact_reused_functions,["fetch_commit","bound_origin","checked_member"])&&eq(delta.new_functions,["stored_original_members","restore"])&&delta.proof_execution===false&&delta.archive_reconstruction===false);
 add("contract_helper_descriptor",pin(contract.restorer,H(R.helper.content))&&pin(contract.descriptor,H(R.descriptor.content)));
 add("core_helper_descriptor_exact",C.core["restore_original_members.py"].content===R.helper.content&&C.core["ADDITIONAL_ORIGINAL_IMPORTS.json"].content===R.descriptor.content);
 add("descriptor_status",d.schema==="p196-affine-nine-original-member-restoration-v1"&&d.status==="BOUND_PREVIOUSLY_INTAKEN_ORIGINAL_BYTES");
 add("no_new_acquisition_intake_proof",d.new_original_acquisitions===0&&d.new_intake_invocations===0&&d.new_proof_commands===0&&d.whole_archive_reconstruction===false);
 const closure=parse(C.core["PROJECT_CLOSURE.json"]),scope=parse(C.core["scope.json"]);
 add("four_old_order",d.modules.length===4&&eq(d.selected_modules,d.modules.map(s=>s.expected.module))&&eq(contract.fixed_old_order,["P196.Foundations.LychrelDigitSums",...d.selected_modules]));
 add("contract_counts",eq(contract.scope_counts,{new_modules:6,full_endpoints:11,native_stages:18,old_modules:5})&&contract.new_old_proof_executions===0&&contract.original_endpoint_calls===0&&contract.new_intake_invocations===0&&contract.stored_whole_zip_required===false&&contract.stored_chunks_required===false);
 const local=new Map(), summaries=[];
 for(const [i,s]of d.modules.entries()){
  const ev=R.evidence.find(x=>x.index===(i===2?1:i)), report=parse(ev.intake),inv=parse(ev.inventory),tr=parse(ev.transport);
  for(const [role,binding,record]of [["intake",s.intake_review,ev.intake],["inventory",s.file_manifest,ev.inventory],["transport",s.transport_receipt,ev.transport]]){
   add("old"+i+"_"+role+"_origin",binding.commit===record.commit&&binding.path===record.path&&pin(binding,H(record.content))&&pin(record.pin,H(record.content))&&rel(binding.local_file));
  }
  add("old"+i+"_genuine_report_pass",report.checks_failed===0&&eq(report.blockers,[]));
  for(const [j,a]of s.intake_assertions.entries())add("old"+i+"_intake_assertion_"+j,eq(path(report,a.path),a.value));
  for(const [label,v]of [["inventory",inv],["transport",tr]]){
   add("old"+i+"_"+label+"_original",eq(v.original,s.original));
   add("old"+i+"_"+label+"_archive",v.original_archive_bytes===s.archive.bytes&&v.original_archive_sha256===s.archive.sha256&&v.computed_original_zip_git_blob===s.archive.computed_git_blob&&v.original_zip_git_blob===null&&v.original_zip_path===null&&eq(v.original_artifact_acquisitions,s.archive.original_artifact_acquisitions));
  }
  add("old"+i+"_transport_status",tr.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&tr.all_original_bytes_preserved===true&&tr.all_original_member_crc_and_manifest_pins_verified===true&&tr.original_zip_verified===true&&tr.proof_native_commands===0&&tr.carrier_prefix===s.carrier.prefix&&s.archive.whole_blob_stored===false);
  const original=report.original||{head_sha:report.original_native_head,run_id:report.original_native_run_id,job_id:report.original_native_job_id,run_attempt:report.original_run_attempt};
  add("old"+i+"_expected_original",s.expected.run_id===s.original.run_id&&s.expected.run_attempt===s.original.run_attempt&&s.expected.source_commit===s.original.head_sha&&original.run_id===s.original.run_id&&original.head_sha===s.original.head_sha&&original.job_id===s.original.job_id);
  const carrier=report.carrier||{commit:report.carrier_commit,prefix:report.carrier_prefix};
  add("old"+i+"_report_carrier",eq(carrier,s.carrier));
  const archive=report.archive||{bytes:report.archive_bytes,sha256:report.archive_sha256,computed_git_blob:report.computed_original_zip_git_blob};
  add("old"+i+"_report_archive",archive.bytes===s.archive.bytes&&archive.sha256===s.archive.sha256&&archive.computed_git_blob===s.archive.computed_git_blob);
  const m=i===0?report.selected_modules.find(x=>x.module===s.expected.module):i===3?report.accepted_modules.find(x=>x.module===s.expected.module):report.modules.find(x=>x.module===s.expected.module);
  add("old"+i+"_module_present",!!m&&m.module===s.expected.module);
  for(const [role,key]of [["source_member","source"],["audit_member","audit"],["object","object"]]){
   const r=m[key]||m["original_"+key];add("old"+i+"_report_"+role,pin(s[role],r)&&(r.member||r.path)===s[role].member);
  }
  const receipts=m.original_stage_receipts||m.stage_receipts;
  add("old"+i+"_three_receipts",s.stage_receipts.length===3&&s.stage_started.length===3&&s.stage_logs.length===3&&receipts.length===3);
  for(let j=0;j<3;j++){
   const a=s.stage_receipts[j],b=receipts[j];
   add("old"+i+"_receipt_"+j,a.sha256===b.sha256&&a.git_blob===b.git_blob&&(b.member?b.member===a.member:b.name+".json"===a.member.slice("stages/".length))&&(b.status===undefined||b.status==="PASS"));
   for(const [key,rkey]of [["stage_started","original_stage_started"],["stage_logs","original_stage_logs"]]){
    const list=m[key]||m[rkey];if(list)add("old"+i+"_"+key+"_"+j,pin(s[key][j],list[j])&&s[key][j].member===list[j].member);
   }
  }
  add("old"+i+"_carrier_tree_complete",ev.carrier_members_tree.data.truncated===false);
  const tree=new Map(ev.carrier_members_tree.data.tree.map(x=>[x.path,x])),names=new Set();
  for(const [j,item]of s.members.entries()){
   const saved=inv.files["members/"+item.member],node=tree.get(item.member);
   const prior=local.get(item.local_file);if(!prior)local.set(item.local_file,item);
   add("old"+i+"_member_"+j,rel(item.member)&&rel(item.local_file)&&rel(item.path)&&!names.has(item.member)&&item.commit===s.carrier.commit&&item.path===s.carrier.prefix+"/members/"+item.member&&saved?.role==="unchanged-original-zip-member"&&pin(item,saved)&&node?.type==="blob"&&node?.mode==="100644"&&node?.sha===item.git_blob&&node?.size===item.bytes&&(!prior||eq(prior,item)));
   names.add(item.member);
  }
  add("old"+i+"_eighteen_members",s.members.length===18&&names.size===18);
  const chosen=["source_member","object","audit_member","accepted_module","manifest","dependency_context","run_identity","native_result","cohort_receipt"];
  for(const key of chosen)add("old"+i+"_selected_"+key,s.members.some(v=>eq(v,s[key])));
  for(const key of ["stage_receipts","stage_started","stage_logs"])add("old"+i+"_selected_"+key,s[key].every(b=>s.members.some(v=>eq(v,b))));
  add("old"+i+"_expected_source_audit",pin(s.source_member,s.expected.source)&&pin(s.audit_member,s.expected.audit));
  add("old"+i+"_trace_key_absent",s.trace===null&&s.canonical_replay_key===null);
  summaries.push({module:s.expected.module,original:s.original,carrier:s.carrier,archive:s.archive,intake_review:s.intake_review,intake_passed:report.checks_passed,source:s.source_member,audit:s.audit_member,object:s.object,stage_receipts:s.stage_receipts,selected_members:s.members.length});
 }
 add("sixty_seven_unique_members",local.size===67);
 add("historical_acquisitions_preserved",eq(d.modules.map(s=>s.archive.original_artifact_acquisitions),[{prior:1,current:1,total:2},{prior:0,current:1,total:1},{prior:0,current:1,total:1},{prior:0,current:1,total:1}]));
 const grafts=parse(C.core["ORIGINAL_GIT_BINDINGS.json"]).grafts;
 for(const [name,item]of local)add("current_graft_"+name,grafts.some(g=>g.path===name&&g.git_blob===item.git_blob&&g.bytes===item.bytes&&g.sha256===item.sha256&&g.origin_commit===item.commit&&g.origin_path===item.path));
 return{checks,summaries,unique_selected_member_count:local.size,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,scope:"Static source, immutable JSON and Git tree metadata only; no original member body, binary, intake, native or ref operation."};
}
function verifyReportContract(report,contract){
 const checks=[],add=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 add("schema",report.schema===contract.required_schema);
 add("status",report.status===contract.required_status);
 add("reviewed_commit",report.reviewed_commit===contract.reviewed_commit);
 add("source_snapshot",report.source_snapshot===contract.source_snapshot);
 for(const key of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count","target_descriptor_sha256","source_api_reviews_preserved","source_audit_changed"])add(key,report[key]===contract[key]);
 add("blockers",Array.isArray(report.blockers)&&report.blockers.length===0);
 for(const [name,pin]of Object.entries(contract.roles))add("role_"+name,["path","bytes","sha256","git_blob"].every(k=>report[name]?.[k]===pin[k]));
 return{checks,checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length};
}
function materialize(v,texts){
 if(Array.isArray(v))return v.map(x=>materialize(x,texts));
 if(v&&typeof v==="object"){
  if(typeof v.text_git_blob==="string"){const s=texts[v.text_git_blob];if(typeof s!=="string"||H(s).git_blob!==v.text_git_blob)throw Error("Missing or changed text input");const q={...v,content:s};delete q.text_git_blob;return q;}
  return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,materialize(x,texts)]));
 }
 return v;
}
const base=path.resolve(process.argv[2]||__dirname);
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const input=JSON.parse(read("INPUT_BINDINGS.json")),texts={};
for(const p of input.text_packs){const raw=read(p.file),h=H(raw);if(!["bytes","sha256","git_blob"].every(k=>h[k]===p[k]))throw Error("Changed text pack "+p.file);Object.assign(texts,JSON.parse(raw));}
const C=materialize(input.C,texts),R=materialize(input.R,texts),S=materialize(input.S,texts);
const controls=verifyControls(C,S,H,regions),restoration=verifyRestoration(R,C,H,regions);
const report=JSON.parse(read("COMBINED_REVIEW.json")),conformance=verifyReportContract(report,JSON.parse(C.final["CONTROL_REVIEW_CONTRACT.json"].content));
const failed=[...controls.checks,...restoration.checks,...conformance.checks].filter(x=>x.status==="FAIL");
if(controls.checks_passed+restoration.checks_passed!==report.checks_passed||failed.length)throw Error(JSON.stringify({failed,count_mismatch:controls.checks_passed+restoration.checks_passed!==report.checks_passed}));
process.stdout.write(JSON.stringify({control_checks:controls.checks_passed,restoration_checks:restoration.checks_passed,contract_checks:conformance.checks_passed,failures:0,reviewed_commit:report.reviewed_commit,operations:"static bundled-text verification only"},null,2)+"\n");
