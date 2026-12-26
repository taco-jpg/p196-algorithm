function verifyOriginal18R95BootstrapAssembly(input) {
"use strict";
const a=JSON.parse(input.author_input_text),pool=a.inverse.source_pool;
const U=new Function(pool["61094a018a439ca09337395e61977ffd1612c009"]+";return P196RawDataBytes;")();
const checks=[],cache=new Map();
function identity(text){if(!cache.has(text))cache.set(text,U.rawIdentity(U.utf8Encode(text,U.LIMITS.logical_record_bytes)));return cache.get(text);}
const pick=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
function stable(x){return JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);}
const eq=(a,b)=>stable(a)===stable(b);
function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});}
const mf=JSON.parse(input.author_input_manifest_text);
const spec=JSON.parse(pool[a.selected.spec.computed_git_blob]);
const sourceChecks=JSON.parse(input.source_component_checks_text);
const authorChecks=JSON.parse(input.author_checks_text);
const history=JSON.parse(input.author_checker_history_text);
const inputBytes=U.utf8Encode(input.author_input_text,U.LIMITS.logical_record_bytes);
check("assembly.full_identity",eq(U.rawIdentity(inputBytes),mf.assembled_identity),mf.assembled_identity);
check("assembly.seven_parts",mf.parts.length===7&&mf.part_count===7,7);
let off=0;
for(let i=0;i<mf.parts.length;i++){const p=mf.parts[i];check("assembly.part_order."+i,p.part===i+1&&p.offset===off,p.offset);check("assembly.part_identity."+i,eq(U.rawIdentity(inputBytes.slice(p.offset,p.offset+p.bytes)),pick(p)),pick(p));off+=p.bytes;}
check("assembly.total_bytes",off===mf.assembled_identity.bytes,off);
check("assembly.no_view_hash_fetch",mf.whole_identity_is_assembly_only===true&&mf.full_inverse_identity_is_assembly_view_only===true,"Logical input and inverse are assembly-only identities.");
check("assembly.full_inverse",eq(identity(JSON.stringify(a.inverse,null,2)+"\n"),mf.full_inverse_identity),mf.full_inverse_identity);
check("pool.count39",Object.keys(pool).length===39,39);
for(const[pin,body]of Object.entries(pool))check("pool."+pin,typeof body==="string"&&identity(body).computed_git_blob===pin,identity(body));
const inv=a.inverse,byPath=new Map(inv.files.map(x=>[x.path,x]));
check("inverse.counts",inv.files.length===34&&inv.file_count===34&&inv.stage_count===4&&inv.position_count===4&&inv.unchanged_child_files===30,{files:34,stages:4,positions:4,copies:30});
check("inverse.no_actions",inv.child_source_edits===0&&inv.scope_edits===0&&inv.native_execution_performed===false&&inv.provider_requests_performed===0&&inv.ref_actions_performed===0,"Source-only creation and literal copies.");
check("inverse.unique_paths",byPath.size===34,34);
let stages=0,positions=0,creations=0,copies=0;
for(const f of inv.files){
 const after=pool[f.after_ref],before=f.before_ref===null?"":pool[f.before_ref];
 check("inverse.after."+f.path,eq(identity(after),f.after),f.after);
 check("inverse.path."+f.path,f.path.startsWith(a.publication_directory+"/")||f.path.startsWith(spec.child.publication_directory+"/"),f.path);
 if(f.role==="unchanged_frozen_child"){
  copies++;
  check("inverse.literal."+f.path,f.before_ref===f.after_ref&&before===after&&f.stages.length===0,f.after_ref);
  const pin=spec.child.files.find(x=>x.path===f.path);
  check("inverse.selected_copy."+f.path,!!pin&&eq(identity(after),pick(pin)),pin);
 }else{
  creations++;
  check("inverse.creation_count."+f.path,before===""&&f.before_ref===null&&f.stages.length===1,f.stages.length);
  let current=before;const reverse=[];
  for(const s of f.stages){
   stages++;positions++;const p=s.position,newText=pool[p.new_ref];
   check("inverse.exact_creation."+f.path,s.kind==="whole_creation"&&s.before_ref===null&&s.after_ref===f.after_ref&&p.offset_utf16===0&&p.old===""&&p.new_ref===f.after_ref&&current.slice(p.offset_utf16,p.offset_utf16+p.old.length)===p.old,p);
   current=current.slice(0,p.offset_utf16)+newText+current.slice(p.offset_utf16+p.old.length);
   reverse.unshift({offset:p.offset_utf16,old:newText,new:p.old});
  }
  check("inverse.forward."+f.path,current===after,f.after_ref);
  for(const r of reverse){check("inverse.reverse_span."+f.path,current.slice(r.offset,r.offset+r.old.length)===r.old,r.offset);current=current.slice(0,r.offset)+r.new+current.slice(r.offset+r.old.length);}
  check("inverse.reverse."+f.path,current===before,"Whole source creation removed exactly to empty.");
 }
}
check("inverse.totals",stages===4&&positions===4&&creations===4&&copies===30,{stages,positions,creations,copies});
check("selected.roles",eq(Object.keys(a.selected).sort(),["activation","controller","spec","workflow"]),Object.keys(a.selected));
for(const[role,pin]of Object.entries(a.selected))check("selected."+role,eq(identity(pool[pin.computed_git_blob]),pin),pin);
for(const[role,row]of Object.entries(a.donors))check("donor."+role,eq(identity(pool[row.computed_git_blob]),pick(row)),row.computed_git_blob);
check("author.verifier_pin",identity(input.author_verifier_text).computed_git_blob==="dbb4db5d1835cfbab42258e88adc95ee49afb041",identity(input.author_verifier_text));
check("author.checks_pin",identity(input.author_checks_text).computed_git_blob==="728bb98ef57944ec9520e739dec9c21e694696b2",identity(input.author_checks_text));
check("author.reproduced_once",input.author_reproduction.byte_exact===true&&input.author_reproduction.invocations===1&&input.author_reproduction.passed===604&&input.author_reproduction.failed===0&&input.author_reproduction.old_child_or_math_check_repeated===false,input.author_reproduction);
check("author.all604",authorChecks.passed===604&&authorChecks.failed===0&&authorChecks.total_checks===604&&authorChecks.checks.every(x=>x.pass),604);
check("source_component.all492",sourceChecks.passed===492&&sourceChecks.failed===0&&sourceChecks.checks.every(x=>x.pass),492);
check("source_component.exact_checks",identity(input.source_component_checks_text).computed_git_blob==="47f251b429dcda9d16f6eb479b84b76a046a1f58",identity(input.source_component_checks_text));
check("history.no_runtime_change",history.source_runtime_changed===false,false);
const hp=history.source_pool;
for(const[pin,body]of Object.entries(hp))check("history.pool."+pin,identity(body).computed_git_blob===pin,pin);
let hc=hp[history.initial_checker.computed_git_blob];const hr=[];
for(let i=0;i<history.stages.length;i++){const s=history.stages[i];check("history.before."+i,identity(hc).computed_git_blob===s.before_ref&&hc.slice(s.offset_utf16,s.offset_utf16+s.old.length)===s.old,s.reason);hc=hc.slice(0,s.offset_utf16)+s.new+hc.slice(s.offset_utf16+s.old.length);check("history.after."+i,identity(hc).computed_git_blob===s.after_ref&&hc===hp[s.after_ref],s.after_ref);hr.unshift(s);}
check("history.selected",hc===input.author_verifier_text&&history.selected_checks===604&&history.initial_result===null,"Initial scan exception was not an author-pass result.");
for(let i=0;i<hr.length;i++){const s=hr[i];check("history.reverse_span."+i,hc.slice(s.offset_utf16,s.offset_utf16+s.new.length)===s.new,s.offset_utf16);hc=hc.slice(0,s.offset_utf16)+s.old+hc.slice(s.offset_utf16+s.new.length);}
check("history.whole_reverse",hc===hp[history.initial_checker.computed_git_blob],history.initial_checker.computed_git_blob);
const code=pool[a.selected.controller.computed_git_blob],reads=[];
for(const m of code.matchAll(/\b(?:self\.)?spec((?:\["[^"]+"\])+)/g)){
 const path=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]);let val=spec,found=true;
 for(const k of path){if(val===null||typeof val!=="object"||!Object.prototype.hasOwnProperty.call(val,k)){found=false;break;}val=val[k];}
 check("spec_access."+m.index,found,path);reads.push({offset_utf16:m.index,path,value_type:Array.isArray(val)?"array":val===null?"null":typeof val});
}
check("spec_access.full96",reads.length===96&&eq(reads,a.complete_spec_accesses),96);
const jobs=JSON.parse(input.held_actual295_jobs_raw),job=jobs.jobs[0];
check("old_jobs.identity",identity(input.held_actual295_jobs_raw).computed_git_blob==="1b8f2944066d5397da2210a5e518f2e980688de8",identity(input.held_actual295_jobs_raw));
check("old_jobs.qualification",input.held_actual295_jobs_are_schema_evidence_only===true,"Not the new bootstrap response.");
for(const k of ["id","run_id","head_sha","name","workflow_name","head_branch","status","url"])check("old_jobs.field."+k,Object.prototype.hasOwnProperty.call(job,k),typeof job[k]);
check("old_jobs.numeric_ids",Number.isInteger(job.id)&&job.id>0&&Number.isInteger(job.run_id)&&job.run_id>0,{job:job.id,run:job.run_id});
const oldRuntime=pool[a.donors.runtime_materializer.computed_git_blob];
for(const s of ['manifest["checker_commit"] != spec["checker_commit"]','manifest["p196_compilations"] != 0','manifest["p196_replays"] != 0','spec["tar_sha256"]','item["type"] == "file"','item["type"] == "symlink"','item["type"] != "directory"','checked != spec["regular_file_count"]'])check("old_runtime.schema."+s,oldRuntime.includes(s),s);
check("runtime_body_unheld",a.runtime_schema_evidence.literal_runtime_manifest_held===false&&a.runtime_schema_evidence.complete_manifest_acquired_and_authenticated_only_in_future_host===true,"Only the future authorized host authenticates the actual raw runtime manifest.");
const meta=input.final_metadata;
for(const[role,e]of Object.entries(meta))check("metadata.identity."+role,eq(identity(e.text),pick(e.record))&&e.record.readback==="EXACT",pick(e.record));
const idx=JSON.parse(meta.index.text),pub=JSON.parse(meta.publication.text),ct=JSON.parse(meta.contract.text),cl=JSON.parse(meta.closure.text),view=JSON.parse(meta.inverse_view.text);
check("index.selected",eq(idx.selected_host,a.selected),a.selected);
check("contract.selected",eq(ct.selected,a.selected),a.selected);
check("index.author604",idx.author.passed===604&&idx.author.failed===0&&idx.author.entry==="verifyOriginal18ActionsHost",idx.author.passed);
check("contract.author604",ct.author.passed===604&&ct.author.failed===0,ct.author.passed);
check("index.source_peer_pending",idx.source_peer.final_independent_host_index===null&&idx.source_peer.bounded_component_passed===492&&ct.full_peer===null,"This final review resolves the pending marker without author-index rewriting.");
check("index.future_null",Object.values(idx.future).every(x=>x===null),idx.future);
check("contract.activation_null",["base_commit","source_commit","run_id","job_id","attempt"].every(k=>ct.activation[k]===null),ct.activation);
check("index.scope_exact",eq(idx.scope,a.source_scope)&&eq(ct.scope,a.source_scope),a.source_scope);
check("contract.native_resources",eq(ct.resources,spec.limits),spec.limits);
check("inverse_view.identity",eq(view.inverse_identity,mf.full_inverse_identity)&&view.json_pointer==="/inverse"&&view.identity_is_assembly_view_only===true,view.inverse_identity);
check("inverse_view.counts",view.files===34&&view.creations===4&&view.positions===4&&view.unchanged_child_files===30&&view.host_source_mutations_after_first_freeze===0&&view.child_source_mutations===0,"All complete original selected bodies unchanged.");
check("publication.count22",pub.publication_paths_before_layout_and_index.length===20&&pub.publication_path_count_including_layout_and_index===22&&idx.publication_files_without_this_index.length===21&&idx.complete_physical_path_count_including_this_index===22,22);
check("publication.layouts",pub.index_path===idx.self_path&&pub.layout_path.endsWith("/Publication.json"),{index:idx.self_path,layout:pub.layout_path});
check("publication.unchanged_child30",eq(pub.unchanged_child_paths,spec.child.files)&&pub.unchanged_child_files_are_already_published_under_their_original_directory===true,30);
check("publication.inactive_only",pub.source_checkpoint_has_no_active_workflow===true&&pub.future_source_commit===null&&pub.future_run_id===null&&pub.future_job_id===null&&pub.original_runtime_intake_performed===false&&pub.original295_intake_performed===false,"No execution/activation or original acquisition.");
const records=new Map(Object.entries(pool).map(([pin,body])=>[pin,identity(body)]));
for(const e of Object.values(meta))records.set(e.record.computed_git_blob,identity(e.text));
for(const raw of [input.author_verifier_text,input.author_checks_text,input.author_input_manifest_text,input.author_checker_history_text])records.set(identity(raw).computed_git_blob,identity(raw));
for(const[pin,body]of Object.entries(hp))records.set(pin,identity(body));
for(const p of mf.parts)records.set(p.computed_git_blob,pick(p));
const paths=new Set();
for(const row of idx.publication_files_without_this_index){
 check("publication.unique_path."+row.path,!paths.has(row.path),row.path);paths.add(row.path);
 check("publication.path_scope."+row.path,row.path.startsWith(a.publication_directory+"/")&&!row.path.startsWith(".github/"),row.path);
 check("publication.exact_body."+row.path,records.has(row.computed_git_blob)&&eq(records.get(row.computed_git_blob),pick(row))&&row.readback==="EXACT",pick(row));
}
check("publication.index_rows_match",eq(idx.publication_files_without_this_index.filter(x=>x.path!==pub.layout_path),pub.publication_paths_before_layout_and_index),"The layout adds only itself before the self-index.");
check("publication.final_rows",paths.size===21&&!paths.has(idx.self_path),21);
const expectedPaths=[...spec.child.files.map(x=>x.path),spec.workflow.spec_path,spec.workflow.controller_path,spec.workflow.inactive_path,spec.workflow.activation_path,spec.workflow.active_path];
check("closure.exact35_paths",cl.current_checkout_path_count===35&&cl.current_checkout_inputs.length===35&&eq(cl.current_checkout_inputs.map(x=>x.path).sort(),expectedPaths.sort()),35);
check("closure.base_and_generated",cl.clean_base_literal_inputs===33&&cl.generated_current_inputs.length===1&&cl.generated_current_inputs[0].path===spec.child.binding_output_path&&cl.generated_current_inputs[0].future_identity===null,"33 immutable base files, old activation template, new active workflow, generated child binding.");
const expectedReadRecords=new Map(spec.child.files.map(x=>[x.path,x]));
for(const[role,path]of [["spec",spec.workflow.spec_path],["controller",spec.workflow.controller_path],["workflow",spec.workflow.inactive_path],["workflow",spec.workflow.active_path]])expectedReadRecords.set(path,a.selected[role]);
for(const row of cl.current_checkout_inputs){
 const expected=expectedReadRecords.get(row.path);
 if(row.path===spec.workflow.activation_path)check("closure.activation_template",eq(row.template,a.selected.activation),row.template);
 else check("closure.exact_record."+row.path,!!expected&&eq(pick(row),pick(expected)),pick(row));
 const covered=cl.sparse_patterns.some(p=>p.endsWith("/")?row.path.startsWith(p.slice(1)):p.slice(1)===row.path);
 check("closure.sparse."+row.path,covered,row.path);
}
const workflow=pool[a.selected.workflow.computed_git_blob];
check("closure.five_patterns",cl.sparse_patterns.length===5&&cl.sparse_patterns.every(p=>workflow.includes("            "+p+"\n")),cl.sparse_patterns);
check("closure.runtime_origin",cl.full_runtime_source_schema_from==="972c878632bfa1c254125b0b30098a9bd23f99af",cl.full_runtime_source_schema_from);
check("closure.original_requests",cl.external_original_inputs.runtime.artifact_id===17786433755&&cl.external_original_inputs.child295.artifact_id===17936872470&&cl.external_original_inputs.original291.provider_requests===0,cl.external_original_inputs);
check("closure.raw_manifest_unheld",cl.external_original_inputs.runtime.manifest_byte_body_not_preheld===true&&cl.external_original_inputs.runtime.zip_exact_bytes===null,"No unobserved body/length fabricated.");
check("qualification.source_only",a.qualifications.no_python_ast_controller_or_native_execution===true&&a.qualifications.no_actual_github_current_metadata_or_original_acquisition===true&&a.qualifications.child_author_or_math_checks_not_repeated===true,a.qualifications);
const failed=checks.filter(x=>!x.pass);
return {schema:"p196-original18-r95-child295-bootstrap-independent-assembly-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY_ROOT_ACTIVATION_REQUIRED",passed:checks.length-failed.length,failed:failed.length,checks,scope:{source_component_passed:492,author_reproduction:604,author_reproduction_invocations:1,inverse_pairs:34,creation_stages:4,literal_child_files:30,current_checkout_paths:35,sparse_patterns:5,new_modules:6,full_endpoints:8,arguments:110,runtime_files:4672,whole295_products:322,whole295_descriptors:46},qualifications:{actual_runtime_manifest_unheld:true,original295_unacquired_by_reviewer:true,no_native_or_provider_or_ref_execution:true,all_actual_new_execution_identity_unbound:true,no_child_source_or_math_reproof:true}};
}