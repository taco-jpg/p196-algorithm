function reviewGuard37(input,H){
const checks=[],findings=[];const eq=(a,b)=>H.canonical(a)===H.canonical(b),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),project=(v,keys)=>Object.fromEntries(keys.map(k=>[k,v[k]]));
function check(id,fn){let ok=false,error;try{ok=fn()===true;}catch(e){error=String(e.message||e);}const row={id,ok};if(error)row.error=error;checks.push(row);if(!ok)findings.push(row);}
function get(p){if(!p||typeof input.texts[p.git_blob]!=="string")throw Error("Missing immutable text "+p?.git_blob);return input.texts[p.git_blob];}
const P=n=>{if(!input.roles[n])throw Error("Missing role "+n);return input.roles[n];},R=n=>get(P(n)),D=n=>JSON.parse(R(n)),J=p=>JSON.parse(get(p)),select=(x,path)=>path.reduce((v,k)=>{if(v===undefined||v===null)throw Error("Invalid path "+JSON.stringify(path));return v[k];},x);
function applyChecked(value,c,reverse=false){if(c===null)return value;if(c.op==="replace"){if(JSON.stringify(value)!==JSON.stringify(reverse?c.after:c.before))throw Error("replace");return reverse?c.before:c.after;}if(c.op==="object"){const expected=reverse?c.after_keys:c.before_keys;if(JSON.stringify(Object.keys(value))!==JSON.stringify(expected))throw Error("object keys");const out={};for(const k of reverse?c.before_keys:c.after_keys){const z=c.fields[k];if(!z)out[k]=value[k];else if(z.op==="added"){if(!reverse)out[k]=z.value;}else if(z.op==="removed"){if(reverse)out[k]=z.value;}else out[k]=applyChecked(value[k],z,reverse);}return out;}if(c.op==="array"){if(!Array.isArray(value)||value.length!==(reverse?c.after_length:c.before_length))throw Error("arraylen");if(!reverse)return c.items.map(z=>Object.hasOwn(z,"added")?z.added:applyChecked(value[z.from],z.change,false));const out=Array(c.before_length),used=new Set();for(let j=0;j<c.items.length;j++){const z=c.items[j];if(Object.hasOwn(z,"from")){if(used.has(z.from))throw Error("duplicate");used.add(z.from);out[z.from]=applyChecked(value[j],z.change,true);}}for(const z of c.removed){if(used.has(z.index))throw Error("duplicate removed");used.add(z.index);out[z.index]=z.value;}if(used.size!==c.before_length)throw Error("missing array");return out;}throw Error("unknown op");}
const C={input,H,check,eq,pin,project,get,P,R,D,J,select,applyChecked};
const unique=new Map(input.references.map(r=>[r.pin.git_blob,r.pin]));
for(const [sha,p]of unique)check("input.complete_hash."+sha,()=>eq(H.textPin(get(p)),p));
function verifyStructure(C){
  const {input,H,check,eq,R,D,P,get,pin,project}=C;
  const parent=R("parent_controller"),current=R("controller"),v=R("validate");
  for(const name of ["controller","workflow","validate","main","finalizer"]){
    const inv=D(name+"_inverse"),before=get(inv.before),after=get(inv.after);
    check("inverse."+name+".before",()=>inv.whole_before_utf8===before);
    check("inverse."+name+".after",()=>inv.whole_after_utf8===after);
    let value=before;
    inv.regions.forEach((r,i)=>{check("inverse."+name+".forward."+i,()=>value.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);value=value.slice(0,r.start_utf16)+r.after+value.slice(r.start_utf16+r.before.length);});
    check("inverse."+name+".forward.exact",()=>value===after);
    [...inv.regions].reverse().forEach((r,i)=>{check("inverse."+name+".reverse."+i,()=>value.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);value=value.slice(0,r.start_utf16)+r.before+value.slice(r.start_utf16+r.after.length);});
    check("inverse."+name+".reverse.exact",()=>value===before);
  }
  const names=["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","emit_cloud_files","api_json","get_blob","content_at","select_path","restore_adopted_guard34","restore_saved38","restore_adopted_guard25","restore_adopted_guard26","restore_adopted_guard27","restore_adopted_guard28","restore_saved_affine","invoke_original_guard","import_type_audit","install_fresh_object","restore_adopted_guard30","restore_adopted_guard31","restore_adopted_guard32"];
  function block(s,name){const start=s.indexOf("def "+name+"(");if(start<0)throw Error(name);const tail=s.slice(start+1);const n=tail.search(/\n(?:def |class |if __name__)/);return s.slice(start,n<0?s.length:start+1+n).trim();}
  names.forEach(n=>check("literal.protected."+n,()=>block(parent,n)===block(current,n)));
  check("literal.saved59.embedded",()=>current.includes(R("saved59_helper")));
  for(const n of ["validate","main","finalizer"])check("literal.component."+n,()=>current.includes(R(n)));
  check("literal.complete_source_type_gate",()=>{
    const q=D("type_gate_qualification").complete_source_type_gate;
    return D("validate_inverse").whole_before_utf8.slice(q.parent_start_utf16,q.parent_end_utf16)===v.slice(q.current_start_utf16,q.current_end_utf16);
  });
  const parentGuard=block(parent,"activation_guard"),guard=block(current,"activation_guard");
  check("literal.activation_guard.only_temp37",()=>parentGuard.replaceAll("original-guard36-ACTIVATE.json","original-guard37-ACTIVATE.json")===guard);
  check("activation.temp37.uppercase",()=>guard.includes('original-guard37-ACTIVATE.json')&&guard.includes('/CONTROLLER.py')&&!guard.includes('original-guard36-ACTIVATE.json'));
  const mdi=D("data_inverse_index");
  check("data.seven.names",()=>eq(mdi.changed.map(x=>x.name),["manifest","selection","authority","bundle","types","graph","owner"]));
  const applyChecked=C.applyChecked;
  mdi.changed.forEach(r=>{
    const inv=D("data_inverse_"+r.name),before=R("data_prior_"+r.name),after=R("data_current_"+r.name);
    check("data."+r.name+".pins",()=>eq(r.before,P("data_prior_"+r.name))&&eq(r.after,P("data_current_"+r.name))&&eq(r.inverse,P("data_inverse_"+r.name))&&eq(inv.before,r.before)&&eq(inv.after,r.after));
    check("data."+r.name+".forward",()=>JSON.stringify(applyChecked(JSON.parse(before),inv.changes,false),null,2)+"\n"===after);
    check("data."+r.name+".reverse",()=>JSON.stringify(applyChecked(JSON.parse(after),inv.changes,true),null,2)+"\n"===before);
  });
  const f=D("freeze"),allowed=["authority.status","authority.execution_authorized","controller.PLAN_STATUS","controller.AUTHORITY_PIN","workflow.CONTROLLER_PIN"];
  check("freeze.five_fields",()=>eq(f.five_fields.map(x=>x.field),allowed));
  for(const n of ["authority","controller","workflow"]){
    check("freeze."+n+".whole_before",()=>f.whole_before[n]===R(n)&&eq(f.disabled[n],P(n)));
    check("freeze."+n+".whole_after",()=>f.whole_after[n]===R("frozen_"+n)&&eq(f.frozen[n],P("frozen_"+n)));
  }
  const a=D("authority"),fa=D("frozen_authority");
  check("freeze.authority.only_two_fields",()=>eq({...a,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true},fa));
  let fc=R("controller"),fw=R("workflow");
  for(const r of f.five_fields.filter(r=>r.field.startsWith("controller."))){check("freeze.unique."+r.field,()=>fc.split(r.before).length===2);fc=fc.replace(r.before,r.after);}
  check("freeze.controller.exact",()=>fc===R("frozen_controller"));
  for(const r of f.five_fields.filter(r=>r.field.startsWith("workflow."))){check("freeze.unique."+r.field,()=>fw.split(r.before).length===2);fw=fw.replace(r.before,r.after);}
  check("freeze.workflow.exact",()=>fw===R("frozen_workflow"));
  for(const [n,role]of Object.entries({manifest:"manifest",selection:"selection",current_owner:"root_owner",current962:"context962",actual59:"actual59"}))check("freeze.unchanged."+n,()=>eq(f.unchanged[n],P(role)));
  for(const[n,p]of Object.entries({MANIFEST_PIN:P("manifest"),AUTHORITY_PIN:P("authority")}))check("controller.header."+n,()=>current.includes(n+"="+JSON.stringify(p)));
  check("workflow.frozen_controller_pin",()=>R("frozen_workflow").includes("CONTROLLER_PIN="+JSON.stringify(P("frozen_controller"))));
  const pub=D("publisher_inverse");let s=R("publisher36");
  check("publisher.before_identity",()=>pub.whole_before===s&&eq(pub.parent,P("publisher36")));
  check("publisher.after_identity",()=>pub.whole_after===R("publisher")&&eq(pub.current,P("publisher")));
  pub.regions.forEach((r,i)=>{check("publisher.region."+i+".count",()=>s.split(r.before).length-1===r.count);s=s.split(r.before).join(r.after);});
  check("publisher.forward_exact",()=>s===R("publisher"));
  [...pub.regions].reverse().forEach((r,i)=>{check("publisher.reverse."+i+".count",()=>s.split(r.after).length-1===r.count);s=s.split(r.after).join(r.before);});
  check("publisher.reverse_exact",()=>s===R("publisher36"));
  const ps=R("publisher");
  for(const x of ['!load("g37_final_control_peer_pin")','!load("g37_final_observer_peer_pin")','!load("g37_release_pin")','load("g37_stage_verification")?.status!=="ALL_PATHS_MATCH"','load("g37_freeze_held")','load("g37_control_peer_required")','load("g37_activation_successful")','expected_sha:head','force:false','stage_commit:head','f.name==="ACTIVATE.json"','root+"/CONTROLLER.py"','checkpoint629'])
    check("publisher.invariant."+x,()=>ps.includes(x));
  check("publisher.no_old_task_scratch",()=>!/(?:g36_|guard36|Guard36|cp625|checkpoint625)/.test(ps));
  check("publisher.five_actual_parent_controls",()=>ps.includes('["controller",root+"/CONTROLLER.py"')&&ps.includes('["authority",root+"/AUTHORITY.json"')&&ps.includes('["manifest",root+"/MANIFEST.json"')&&ps.includes('["selection",root+"/SELECTION.json"')&&ps.includes('["workflow",".github/workflows/research-494839-original-guard37-once.yml"'));
  check("publisher.sole_child_file",()=>ps.includes('const e=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]')&&ps.includes("base_tree_sha:base.tree.sha")&&ps.includes("parent_sha:head"));
  check("publisher.uninvoked_record",()=>pub.source_provider_or_workflow_invocations===0&&pub.activation_invocations===0);
}

function verifyHistory(C){
 const {H,check,eq,R,D,P,get,J,pin,project}=C;
 const m=D("manifest"),old=D("data_prior_manifest"),v=R("validate"),c=D("context962"),p=D("context960"),p955=D("context955");
 const snap=m.guard36_consumption_snapshot,ad=D("snapshot36_adoption"),ba=D("snapshot36_batch"),ca=D("snapshot36_cache"),inv=D("snapshot36_inventory"),cu=D("snapshot36_custody"),obs=D("snapshot36_observation");
 const extractMap=n=>{const x=v.match(new RegExp(n+"=({[\\s\\S]*?})"));if(!x)throw Error(n);return JSON.parse(x[1]);};
 const mapping=extractMap("guard36_source_successors"),historicalMapping=extractMap("uninvoked_source_successors");
 const expectedMapping={
 "c56b1280b2539236641c1229ed71e15384487c63":"08ebe8c6d82c2e591b2f09a26ce45d3c7a866c7a",
 "e9693b33232c3598cdca136ea76d528dd2363a60":"42373d1a4e7050f39bcc50a73550d44111550222",
 "0fe24f7155cb7c8d437b743de35e658f7a7b1e1d":"836fbe257ac9ec435f6059ebe336573089a7e488",
 "845def6c4bcb5a3d70f812bca3cd943d37f24a77":"31b2b30c1d1f013489270ca2b7f625968c10b1c3",
 "e73cf055da4434cd84d90baa2c4b74f1b0f5cfd8":"12f5eb8ac5a85010fe0274a6a2a0e27da05c0929",
 "ac9dfb005559c5cf75fc2a25bf67d0f0c8b43cb2":"9f404f1a29ed7785aa2f08d38316238cb7fa5dd9",
 "647931d92762f078948d37979aacb684c37fb18c":"874cbba148990f8daa6b0e1c0b2610e79cc9b7ff"};
 check("history36.exact_seven_successors",()=>eq(mapping,expectedMapping));
 check("history36.historical_manifest_pin",()=>eq(m.historical_original36_manifest,P("data_prior_manifest"))&&old.schema==="P196_ORIGINAL_GUARD36_NATIVE_MANIFEST_V1");
 check("history36.schema_status",()=>c.schema==="P196_CURRENT_CONSUMPTION_CONTEXT_AFTER_GUARD36_V1"&&c.status==="CURRENT_AFTER_COMPLETE_ORIGINAL36_PARTITION");
 check("history36.context_binding",()=>eq(c.prior_context,P("context960"))&&eq(c.guard35_zero_entry_history,m.guard35_pre_entry_snapshot)&&c.prior_count===960&&c.count===962);
 for(const[k,field]of Object.entries({batch:"guard36_batch",adoption:"guard36_adoption",inventory:"guard36_inventory",observation:"guard36_observation"}))
  check("history36.context."+k,()=>eq(c[field],snap[k]));
 check("history36.adoption_status",()=>ad.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION"&&ad.original_provider_count===58&&ad.provider_count_after_admission===59&&ad.original_pool_unchanged===true&&ad.separate_affine_providers_unchanged===true&&ad.new_original_object_bytes===278872&&eq(ad.findings,[]));
 check("history36.custody_join",()=>eq(ad.custody,snap.custody)&&eq(cu.inventory,snap.inventory)&&cu.run_id===ba.run_id&&cu.activation_commit===ba.head&&eq(ba.manifest,m.historical_original36_manifest));
 check("history36.observer_join",()=>eq(ad.observer_result,snap.observation)&&eq(c.guard36_observation,snap.observation));
 check("history36.entered_rows",()=>eq(c.entered_guard36,ad.consumed)&&eq(c.entered_guard36.map(r=>r.index),[0,1])&&eq(ba.results.map(r=>r.index),[0,1])&&eq(c.entered_guard36.map(r=>r.source),ba.results.map(r=>pin(r.source))));
 check("history36.status_partition",()=>eq(ba.results.map(r=>r.status),["PASS","REJECTED"])&&eq(ba.results.map(r=>r.original.status),["PASS","REJECTED"])&&eq(ba.results.map(r=>r.usable_fresh_object),[true,false]));
 check("history36.one_type_admission",()=>eq(ad.source_and_type_admissions.map(r=>r.index),[0])&&ba.imported_type_audit_results.length===1&&ba.imported_type_audit_results.every(r=>r.status==="PASS")&&ba.imported_type_audit_compiler_invocations===1);
 check("history36.append_order962",()=>eq(c.excluded_source_ids,p.excluded_source_ids.concat(c.entered_guard36.map(r=>r.source.git_blob)))&&new Set(c.excluded_source_ids).size===962&&c.entered_guard36_count===2&&c.entered_guard36.every(r=>r.reentry_allowed===false));
 check("history36.seventeen_uninvoked",()=>eq(c.guard36_uninvoked,ad.uninvoked)&&eq(c.guard36_uninvoked.map(r=>r.index),Array.from({length:17},(_,i)=>i+2))&&eq(c.guard36_uninvoked.map(r=>r.index),ba.uninvoked.map(r=>r.index))&&eq(c.guard36_uninvoked.map(r=>r.source),ba.uninvoked.map(r=>pin(r.source))));
 const members=new Map(inv.files.map(r=>[r.path,r.pin]));
 check("history36.batch_cache_inventory",()=>eq(members.get("control_evidence/BATCH_RECEIPT.json"),snap.batch)&&eq(members.get("control_evidence/FRESH_CACHE_MANIFEST.json"),snap.cache));
 for(const r of c.entered_guard36){
  const folder="source_"+r.index,marker=J(r.marker),sp=members.get(folder+"/PROCESS_STARTED.json"),started=J(sp);
  check("history36.entered."+r.index+".marker_pin",()=>eq(members.get(folder+"/SOURCE_CONSUMED.json"),r.marker));
  check("history36.entered."+r.index+".whole_marker",()=>eq(pin(marker.target.source),r.source)&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false);
  check("history36.entered."+r.index+".whole_start",()=>eq(pin(started.source),r.source)&&started.module===r.module&&started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0);
 }
 function uninvokedEligible(r,oldRow,targets,excluded,map){
  return r.status==="EXPLICIT_UNINVOKED"&&oldRow.status===r.status&&oldRow.compiler_invocations===0&&Array.isArray(oldRow.blocked_imports)&&oldRow.blocked_imports.length>0&&
   !excluded.includes(r.source.git_blob)&&targets.some(t=>t.module===r.module&&t.source.git_blob===(map[r.source.git_blob]||r.source.git_blob)&&!excluded.includes(t.source.git_blob));
 }
 c.guard36_uninvoked.forEach((r,i)=>{
  const folder="source_"+r.index;
  check("history36.uninvoked."+r.index+".literal_evidence",()=>eq(members.get(folder+"/UNINVOKED.json"),r.evidence.uninvoked)&&eq(J(r.evidence.uninvoked),ba.uninvoked[i]));
  check("history36.uninvoked."+r.index+".no_process",()=>!members.has(folder+"/SOURCE_CONSUMED.json")&&!members.has(folder+"/PROCESS_STARTED.json"));
  check("history36.uninvoked."+r.index+".eligible",()=>uninvokedEligible(r,ba.uninvoked[i],m.build_order,c.excluded_source_ids,mapping));
 });
 check("history36.current18_exact_order",()=>m.build_order.length===18&&old.build_order.length===19&&m.build_order.every((t,i)=>t.index===i&&t.module===old.build_order[i+1].module&&t.source.git_blob===(mapping[old.build_order[i+1].source.git_blob]||old.build_order[i+1].source.git_blob)&&eq(t.public_type_audit.source,old.build_order[i+1].public_type_audit.source)));
 check("history36.seven_changed_eleven_literal",()=>m.build_order.filter((t,i)=>!eq(t.source,old.build_order[i+1].source)).length===7&&m.build_order.filter((t,i)=>eq(t.source,old.build_order[i+1].source)).length===11);
 check("history36.no_current_consumed",()=>m.build_order.every(t=>!c.excluded_source_ids.includes(t.source.git_blob)));
 check("history36.admitted_source_excluded",()=>!m.build_order.some(t=>t.module==="P196.CarrySwitchOriginalFirstReserveLoss"));
 const q=c.guard36_uninvoked[0],qr=ba.uninvoked[0],target=m.build_order.find(t=>t.module===q.module);
 const cases=[
 ["wrong_successor",()=>!uninvokedEligible(q,qr,m.build_order,c.excluded_source_ids,{...mapping,[q.source.git_blob]:q.source.git_blob})],
 ["wrong_module",()=>!uninvokedEligible({...q,module:"P196.NotSelected"},qr,m.build_order,c.excluded_source_ids,mapping)],
 ["old_consumed",()=>!uninvokedEligible(q,qr,m.build_order,c.excluded_source_ids.concat(q.source.git_blob),mapping)],
 ["current_consumed",()=>!uninvokedEligible(q,qr,m.build_order,c.excluded_source_ids.concat(target.source.git_blob),mapping)],
 ["empty_blockers",()=>!uninvokedEligible(q,{...qr,blocked_imports:[]},m.build_order,c.excluded_source_ids,mapping)]];
 cases.forEach(([n,fn])=>check("focused.mapping_rejection."+n,fn));
 const c35=D("snapshot35_closure"),f35=D("snapshot35_controller_failure");
 check("history35.zero_entry_scope",()=>c35.schema==="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1"&&c35.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY"&&c35.source_result_partition_complete===false&&eq(c35.findings,[])&&c35.checks.every(r=>r.ok===true));
 check("history35.exact_zero_execution",()=>eq(c35.execution_facts,{failed_in_validate_inputs_before_restoration:true,official_sdk_install_started:false,source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0}));
 check("history35.preserved_old960",()=>eq(c35.unchanged_consumption_context,old.current_consumption_context)&&eq(c35.controller_failure,m.guard35_pre_entry_snapshot.controller_failure)&&eq(old.guard35_pre_entry_snapshot,m.guard35_pre_entry_snapshot));
 check("history35.failure_zero_markers",()=>f35.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&eq(f35.confirmed_process_starts,[])&&eq(f35.consumed_markers,[])&&f35.automatic_retry_allowed===false&&f35.historical_registry_or_ledger_writes===0);
 check("history35.old_four_entry_failure_preserved",()=>f35.message==="Fourteen original blocked identities stay unentered; only the four exact reviewed proof-only successors replace their current owners");
 check("history35.nineteen_unentered",()=>c35.unentered_selected_sources.length===19&&c35.unentered_selected_sources.every((r,i)=>r.index===i&&r.module===old.build_order[i].module&&eq(r.source,old.build_order[i].source)&&eq(r.driver,old.build_order[i].public_type_audit.source)&&r.status==="NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE"));
 const b34=D("snapshot34_batch"),a34=D("snapshot34_adoption"),i34=D("snapshot34_inventory"),u34=D("snapshot34_custody"),ms34=new Map(i34.files.map(r=>[r.path,r.pin]));
 check("history34.old960_is_not_current962",()=>eq(old.current_consumption_context,P("context960"))&&!eq(old.current_consumption_context,m.current_consumption_context)&&p.schema==="P196_CURRENT_CONSUMPTION_CONTEXT_AFTER_GUARD34_V1"&&p.status==="CURRENT_AFTER_COMPLETE_ORIGINAL34_PARTITION");
 check("history34.append_order",()=>eq(p.prior_context,P("context955"))&&p.prior_count===955&&p955.count===955&&p.count===960&&eq(p.excluded_source_ids,p955.excluded_source_ids.concat(p.entered_guard34.map(r=>r.source.git_blob)))&&new Set(p.excluded_source_ids).size===960);
 check("history34.original_partition",()=>eq(p.entered_guard34,a34.consumed)&&eq(b34.results.map(r=>r.index),[0,1,2,15,16])&&eq(b34.results.map(r=>r.status),["PASS","PASS","REJECTED","PASS","PASS"])&&eq(a34.source_and_type_admissions.map(r=>r.index),[0,1,15,16])&&eq(p.guard34_uninvoked,a34.uninvoked));
 check("history34.historical_seven_map_preserved",()=>Object.keys(historicalMapping).length===7&&historicalMapping["93fac4b9379131f89e00c40992d3db40b9a29b15"]==="0fe24f7155cb7c8d437b743de35e658f7a7b1e1d");
 for(const r of p.entered_guard34){
  const marker=J(r.marker),start=J(ms34.get("source_"+r.index+"/PROCESS_STARTED.json"));
  check("history34.entered."+r.index,()=>eq(ms34.get("source_"+r.index+"/SOURCE_CONSUMED.json"),r.marker)&&eq(pin(marker.target.source),r.source)&&eq(pin(start.source),r.source)&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&start.module===r.module&&start.new_guard_source_compiler_invocations===1&&start.dependency_cache_compiler_invocations===0);
 }
 check("history34.fourteen_length",()=>p.guard34_uninvoked.length===14&&b34.uninvoked.length===14);
 p.guard34_uninvoked.forEach((r,i)=>{
  const folder="source_"+r.index;
  check("history34.uninvoked."+r.index,()=>eq(ms34.get(folder+"/UNINVOKED.json"),r.evidence.uninvoked)&&eq(J(r.evidence.uninvoked),b34.uninvoked[i])&&!ms34.has(folder+"/SOURCE_CONSUMED.json")&&!ms34.has(folder+"/PROCESS_STARTED.json")&&uninvokedEligible(r,b34.uninvoked[i],old.build_order,p.excluded_source_ids,historicalMapping));
 });
 check("history34.seven_changed_seven_literal",()=>p.guard34_uninvoked.filter(r=>Object.hasOwn(historicalMapping,r.source.git_blob)).length===7);
 check("history_binding.historical_old_targets_in_code",()=>v.includes('for t in historical36_manifest["build_order"]')&&v.includes('consumed=json.loads(get_blob(historical36_manifest["current_consumption_context"]))'));
 check("history_binding.current18_in_code",()=>v.includes('for t in m["build_order"]')&&v.includes('consumed=json.loads(get_blob(m["current_consumption_context"]))'));
}

function verifyIntake(C){
 const {H,check,eq,R,D,P,get,J,pin,project,select}=C;
 const m=D("manifest"),a=D("authority"),s=D("selection"),pm=D("data_prior_manifest"),v=R("validate"),g=D("data_current_graph"),o=D("data_current_owner"),b=D("data_current_bundle"),types=D("data_current_types"),root=D("root_targets"),rg=D("root_graph"),ro=D("root_owner"),pool=D("actual59"),targets=m.build_order;
 const expectedCounts={restored_qualified_objects:59,native_qualified_objects:34,external_original_objects:25,restored_object_bytes:38932776,native_object_bytes:29039440,external_object_bytes:9893336,saved_git_objects:59,saved_git_object_bytes:38932776,saved_git_payload_bytes:29633153,first_carrier_objects:0,first_carrier_object_bytes:0,new_external_archive_acquisitions:0,external_new_full_public_type_credit:0,dependency_cache_sources:0,new_guard_sources:18,source_processes_max:18,source_bytes:222415,total_source_ordered_axioms:57,new_public_types:70,imported_type_audits_max:18,driver_bytes:93577,bounded_computational_sources:0,quarantined_objects:0,quarantined_type_audits:0,old_source_or_type_replays:0};
 check("scope.counts",()=>eq(m.counts,expectedCounts)&&eq(a.counts,expectedCounts));
 check("scope.schema",()=>m.schema==="P196_ORIGINAL_GUARD37_NATIVE_MANIFEST_V1"&&a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1"&&a.status==="DISABLED_REVIEW_REQUIRED"&&a.execution_authorized===false&&m.task===a.task&&m.task==="root494839-original-guard37");
 const shared=[...v.match(/    shared=\(([\s\S]*?)\)\n    require/)[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
 shared.forEach(k=>check("shared.authority."+k,()=>eq(m[k],a[k])));
 check("shared.selection",()=>s.schema==="P196_ORIGINAL_GUARD37_EXACT_SELECTION_V1"&&s.status==="FIXED_EIGHTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY"&&eq(project(s,Object.keys(s).filter(k=>!["schema","status"].includes(k))),project(m,Object.keys(m).filter(k=>!["schema","selection"].includes(k)))));
 const changed=new Set(["schema","task","result_scope","build_order","counts","current_consumption_context","source_bundle","public_types","current_dependency_bindings","public_type_audits_by_module","source_reviews","workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze","current_owner_qualification","selection"]);
 for(const k of Object.keys(pm).filter(k=>!changed.has(k)))check("historical.manifest.literal."+k,()=>eq(m[k],pm[k]));
 check("scope.only_five_new_data_bindings",()=>eq(Object.keys(m).filter(k=>!Object.hasOwn(pm,k)).sort(),["adopted_guard36_helper","adopted_guard36_descriptor","adopted_guard36_retention","guard36_consumption_snapshot","historical_original36_manifest"].sort()));
 check("scope.limits",()=>eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 check("scope.runtime_literal",()=>eq(m.runtime,pm.runtime)&&m.runtime.archive.sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"&&m.runtime.executable.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 for(const k of ["root361_new_full_public_type_credit","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes","new_external_carrier_objects_copied","new_external_archive_acquisitions"])check("scope.zero."+k,()=>a[k]===0);
 check("scope.no_replay",()=>a.dependency_cache_rebuild_authorized===false&&eq(a.dependency_cache_source_ids,[])&&a.source_invocations_per_identity_in_this_run===1&&a.automatic_retry_allowed===false&&a.separate_official_object_checker===false&&a.run_attempt===1&&a.workflow_run_number===1);
 check("scope.provider_counts",()=>a.prior_qualified_objects_copied===59&&a.saved_git_qualified_objects_copied===59&&a.native_qualified_objects_copied===34&&a.root361_qualified_objects_copied===25);
 check("scope.source_ids",()=>targets.length===18&&new Set(targets.map(t=>t.module)).size===18&&new Set(targets.map(t=>t.source.git_blob)).size===18&&eq(a.source_ids,targets.map(t=>t.source.git_blob))&&eq(a.new_guard_source_ids,a.source_ids));
 check("scope.root_ownership",()=>a.source_owner_conflict_checked===true&&m.owner_freeze.root_rechecks_first_native_ownership_before_activation===true);
 check("scope.source_type_audit_totals",()=>targets.reduce((x,t)=>x+t.source.bytes,0)===222415&&targets.reduce((x,t)=>x+t.public_type_audit.source.bytes,0)===93577&&targets.reduce((x,t)=>x+t.public_type_count,0)===70&&targets.reduce((x,t)=>x+t.audits.length,0)===57);
 check("scope.exact_per_source_counts",()=>eq(targets.map(t=>t.public_type_count),[3,2,2,3,3,6,16,8,3,1,3,3,1,4,4,3,3,2])&&eq(targets.map(t=>t.audits.length),[3,2,2,3,3,3,7,7,3,1,3,3,1,4,4,3,3,2]));
 check("bundle.schema_count",()=>b.schema==="P196_ORIGINAL_GUARD37_COMPLETE_SOURCE_BUNDLE_V1"&&b.rows.length===18&&b.source_bytes===222415&&b.driver_bytes===93577);
 check("types.schema_count",()=>types.schema==="P196_ORIGINAL_GUARD37_70_COMPLETE_PUBLIC_TYPES_V1"&&types.status==="EIGHTEEN_FRESH_IDENTITIES_70_COMPLETE_TYPES"&&types.rows.length===70&&types.modules.length===18&&eq(types.counts,{sources:18,source_bytes:222415,driver_bytes:93577,public_types:70,ordered_audits:57}));
 check("graph.schema_count",()=>g.schema==="P196_ORIGINAL_GUARD37_EXACT_DEPENDENCIES_V1"&&eq(g.counts,{providers:59,native:34,external:25,saved_git_providers:59,first_carrier_providers:0,selected:18,modules:77,missing:0,cycles:0,unnecessary:0}));
 check("graph.prior58_literal",()=>eq(g.providers.slice(0,58),D("data_prior_graph").providers));
 const np=D("saved59_descriptor").providers[0];
 check("graph.provider59_exact",()=>eq(g.providers[58],{...project(np,["module","source","object","imports","kind"]),transport_kind:"ADOPTED_GUARD36_RAW_GIT_PROVIDER"}));
 check("graph.pool59_exact_sources_objects_imports",()=>g.providers.length===pool.providers.length&&g.providers.every((p,i)=>eq(project(p,["module","source","object","imports"]),project(pool.providers[i],["module","source","object","imports"]))));
 check("graph.object_bytes",()=>g.providers.reduce((s,r)=>s+r.object.bytes,0)===38932776&&g.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length===25&&g.providers.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length===34);
 check("graph.selected_exact",()=>eq(g.selected,targets.map(t=>project(t,["index","module","source","imports"]))));
 check("owner.schema_scope",()=>o.schema==="P196_GUARD37_CURRENT_SOURCE_OWNER_QUALIFICATION_V1"&&o.status==="CURRENT_59_QUALIFIED_PLUS_18_UNCOMPILED_ALL_AFFINE_CARRIERS_AVAILABLE"&&o.historical_documents_unchanged===true&&o.new_compiler_or_type_credit===0&&o.current_owners.length===77&&eq(o.counts,{prior_qualified:59,selected_uncompiled:18,whole_modules:77,additional_providers:0,affine_missing_carriers_required:0}));
 check("owner.prior59",()=>eq(o.current_owners.slice(0,59).map(r=>project(r,["module","source","object","imports","kind","transport_kind"])),g.providers)&&o.current_owners.slice(0,59).every(r=>r.status==="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY"&&r.new_full_type_credit===0));
 check("owner.selected18",()=>eq(o.current_owners.slice(59).map(r=>project(r,["module","source","imports"])),targets.map(r=>project(r,["module","source","imports"])))&&o.current_owners.slice(59).every(r=>r.status==="SELECTED_SOURCE_ONLY_UNCOMPILED"&&r.object===null&&r.new_native_credit===0));
 check("owner.root_qualification_pins",()=>eq(o.root_exact_targets,P("root_targets"))&&eq(o.current_source_qualification,P("root_owner"))&&eq(o.current77_source_graph,P("root_graph"))&&eq(g.root_current_graph,P("root_graph"))&&eq(g.root_current_qualification,P("root_owner")));
 check("owner.root_scope",()=>ro.findings.length===0&&ro.counts.modules===77&&ro.counts.qualified_providers===59&&ro.counts.uninvoked_sources===18&&ro.counts.source_bytes===222415&&ro.counts.driver_bytes===93577&&eq(ro.current962,P("context962"))&&eq(ro.adopted59,P("actual59")));
 const rootByModule=new Map(rg.modules.map(r=>[r.module,r]));
 for(const r of [...g.providers,...g.selected])check("root.graph."+r.module,()=>{const q=rootByModule.get(r.module);return q&&eq(r.source,q.source)&&eq(r.imports,q.imports)&&(!r.object||eq(r.object,q.object));});
 const seen=new Set(["Std","Lean"]);
 for(const p of g.providers){check("provider.topological."+p.module,()=>!seen.has(p.module)&&p.imports.every(n=>seen.has(n)));seen.add(p.module);}
 function lines(text,prefix){return text.split("\n").filter(x=>x.startsWith(prefix)).map(x=>x.slice(prefix.length));}
 function imports(text){return lines(text,"import ").flatMap(x=>x.trim().split(/\s+/));}
 function leanCode(text){let out="",depth=0,quoted=false,escaped=false;for(let i=0;i<text.length;){const c=text[i],pair=text.slice(i,i+2);if(depth){if(pair==="/-"){depth++;out+="  ";i+=2;}else if(pair==="-/"){depth--;out+="  ";i+=2;}else {out+=c==="\n"?"\n":" ";i++;}}else if(quoted){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;}else if(pair==="--"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}}else if(pair==="/-"){depth=1;out+="  ";i+=2;}else{out+=c;i++;if(c==='"')quoted=true;}}if(depth)throw Error("Unclosed Lean comment");return out;}
 const forbidden=/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m;
 const upper=[];
 targets.forEach((t,i)=>{
  const src=R("source_"+i),dr=R("driver_"+i),br=b.rows[i],driver=t.public_type_audit,api=J(t.author_api),peer=J(t.independent_peer),bind=t.source_authority_binding,db=t.driver_authority,ta=J(db.api),dp=J(db.independent_peer),tm=types.modules[i],rt=root[i];
  check("source."+i+".root_exact",()=>rt.index===i&&rt.module===t.module&&eq(rt.source,t.source)&&eq(rt.driver,driver.source)&&eq(rt.imports,t.imports)&&rt.public_types===t.public_type_count&&eq(rt.ordered_audits,t.audits)&&eq(rt.API,t.author_api)&&eq(rt.peer,t.independent_peer)&&eq(rt.source_authority_binding,bind)&&eq(rt.driver_authority,db));
  check("source."+i+".bundle_whole",()=>t.index===i&&t.new_subject_index===i&&br.index===i&&t.role===br.role&&t.role==="new_guard_source"&&br.module===t.module&&eq(br.source,t.source)&&br.full_source===src&&eq(br.driver,driver)&&br.full_driver===dr&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  check("source."+i+".imports_options",()=>!seen.has(t.module)&&eq(imports(src),t.imports)&&t.imports.every(n=>seen.has(n))&&eq(lines(src,"set_option ").map(x=>"set_option "+x),t.options));
  check("source."+i+".ordered_audits",()=>eq(lines(src,"#print axioms "),t.literal_ordered_audits)&&t.literal_ordered_audits.length===t.audits.length&&t.literal_ordered_audits.every((s,k)=>s===t.audits[k]||t.audit_namespace+"."+s===t.audits[k]));
  check("source."+i+".no_bypass",()=>!forbidden.test(leanCode(src))&&!forbidden.test(leanCode(dr)));
  check("source."+i+".api_peer_pin",()=>eq(pin(select(api,bind.api_source_path)),t.source)&&eq(pin(select(peer,bind.peer_source_path)),t.source)&&peer.status===bind.peer_status);
  if(bind.prior_whole_peer){
   const hp=bind.prior_whole_peer,h=J(hp.document);
   check("source."+i+".prior_whole_scope",()=>h.status===hp.status&&eq(pin(select(h,hp.source_path)),pin(select(peer,bind.delta_prior_source_path)))&&eq(pin(select(h,hp.driver_path)),driver.source));
  }
  check("source."+i+".driver_peer_pin",()=>dp.status===db.peer_status&&eq(pin(select(dp,db.peer_driver_path)),driver.source)&&eq(pin(select(ta,db.api_driver_path)),driver.source)&&(db.api_driver_text_path===null||select(ta,db.api_driver_text_path)===dr));
  check("source."+i+".review_descriptor",()=>eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:bind,driver_authority:db})&&t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
  check("driver."+i+".exact_complete_examples",()=>driver.relative_source===driver.module.replaceAll(".","/")+".lean"&&eq(imports(dr),[t.module])&&driver.public_type_count===t.public_type_count&&eq(driver.audits,t.audits)&&eq(lines(dr,"#print axioms "),driver.literal_ordered_audits)&&driver.literal_ordered_audits.length===driver.audits.length&&driver.literal_ordered_audits.every((n,k)=>n===driver.audits[k]||t.audit_namespace+"."+n===driver.audits[k])&&(dr.match(/^example\b/gm)||[]).length===t.public_type_count);
  const all=select(api,t.type_authority.declarations_path),predicate=t.type_authority.public_predicate;
  let declarations;
  if(predicate==="NOT_PRIVATE")declarations=all.filter(x=>!x.private);
  else if(predicate==="VISIBILITY_PUBLIC_UPPERCASE"){upper.push(i);check("types."+i+".upper_schema",()=>all.every(x=>["PUBLIC","PRIVATE"].includes(x.visibility)));declarations=all.filter(x=>x.visibility==="PUBLIC");}
  else {check("types."+i+".lower_schema",()=>predicate==="VISIBILITY_PUBLIC");declarations=all.filter(x=>x.visibility==="public");}
  const rows=types.rows.filter(x=>x.source_index===i);
  check("types."+i+".every_public_declaration",()=>rows.length===declarations.length&&rows.length===tm.public_type_count&&rows.length===t.public_type_count);
  check("types."+i+".module_identity",()=>tm.source_index===i&&tm.module===t.module&&tm.namespace===t.audit_namespace&&eq(tm.source,t.source)&&eq(tm.driver,driver.source)&&eq(tm.api,t.author_api)&&eq(tm.type_api,db.api)&&eq(tm.source_literal_audits,t.literal_ordered_audits)&&eq(tm.driver_literal_audits,driver.literal_ordered_audits)&&eq(tm.ordered_qualified_audits,t.audits));
  rows.forEach((r,j)=>{
   const declaration=declarations[j],typed=select(ta,r.type_contract_path),header=r.complete_source_header,ex=r.complete_imported_example;
   check("type."+i+"."+j+".declaration",()=>eq(select(api,r.source_declaration_path),declaration)&&declaration[r.source_declaration_text_key]===r.complete_source_declaration&&declaration[r.source_declaration_name_key]===r.source_declaration_name&&r.complete_source_declaration.startsWith(header)&&src.includes(r.complete_source_declaration));
   check("type."+i+"."+j+".identity",()=>r.type_index===j&&r.module===t.module&&eq(r.source,t.source)&&eq(r.driver,driver.source)&&eq(r.api,t.author_api)&&eq(r.type_api,db.api));
   check("type."+i+"."+j+".full_type",()=>typed[r.type_header_key]===header&&(typed.full_type??typed.complete_type??typed.complete_source_type)===r.complete_source_type&&(typed.qualified_name??typed.name)===r.qualified_name);
   check("type."+i+"."+j+".header_extent",()=>src.slice(r.source_header_start_utf16,r.source_header_end_utf16)===header&&eq(H.textPin(header),r.source_header_identity));
   check("type."+i+"."+j+".example_extent",()=>dr.slice(r.driver_example_start_utf16,r.driver_example_end_utf16)===ex&&eq(H.textPin(ex),r.imported_example_identity));
   check("type."+i+"."+j+".name_binding",()=>ex.startsWith("example")&&(ex.includes(r.qualified_name)||(r.qualified_name===r.namespace+"."+r.source_declaration_name&&ex.includes(r.source_declaration_name))));
   const authored=typed.imported_example??typed.complete_imported_example??typed.full_example??typed.full_imported_example;
   check("type."+i+"."+j+".reviewed_example",()=>authored!==undefined?ex===authored:ex==="example :\n  ("+(typed.full_type??typed.complete_type??typed.complete_source_type).replaceAll("\n","\n   ")+") :=\n  @"+r.qualified_name);
  });
  seen.add(t.module);
 });
 check("types.uppercase_only15",()=>eq(upper,[15]));
 check("types.public_audit_descriptor_map",()=>eq(m.public_type_audits_by_module,Object.fromEntries(targets.map(t=>[t.module,t.public_type_audit]))));
 const all=new Map([...g.providers,...g.selected].map(r=>[r.module,r])),reached=new Set(),active=new Set();let cycle=false,missing=false;
 function visit(n){if(["Std","Lean"].includes(n))return;if(active.has(n)){cycle=true;return;}if(reached.has(n))return;const r=all.get(n);if(!r){missing=true;return;}active.add(n);r.imports.forEach(visit);active.delete(n);reached.add(n);}
 targets.forEach(t=>visit(t.module));
 check("graph.all77_necessary_acyclic",()=>!cycle&&!missing&&reached.size===77&&all.size===77&&[...all.keys()].every(n=>reached.has(n)));
 check("graph.complete_order",()=>eq(g.module_order,g.providers.map(p=>p.module).concat(targets.map(t=>t.module))));
 check("scope.future_approach_not_selected",()=>!targets.some(t=>t.module==="P196.CarrySwitchOriginalActualContactApproach"));
}

function verifyIntegrationDelivery(C){
 const {check,eq,R,D,P,get,J,pin,project}=C;
 const m=D("manifest"),main=R("main"),pv=D("main_inverse").whole_before_utf8,fin=R("finalizer"),pf=D("finalizer_inverse").whole_before_utf8,code=R("controller"),sd=D("saved59_descriptor"),api=D("author_api"),ix=D("author_index"),mp=D("author_map"),append=D("author_append"),iface=D("interface");
 const suffix=s=>s.slice(s.indexOf('if __name__'));
 check("main.exception_finally_literal",()=>suffix(main)===suffix(pv)&&suffix(main).includes("finalize_prior_cloud_inventory()"));
 const loop=s=>s.slice(s.indexOf('    for index,target in enumerate(m["build_order"]):'),s.indexOf('    dependency_calls='));
 check("main.source_type_disposition_loop_literal",()=>loop(pv).replaceAll("ORIGINAL_GUARD36_SOURCE_BUILD","ORIGINAL_GUARD37_SOURCE_BUILD")===loop(main));
 check("main.new_copy_before_runtime",()=>main.indexOf("adopted36=restore_adopted_guard36")>main.indexOf("adopted34=restore_adopted_guard34")&&main.indexOf("adopted36=restore_adopted_guard36")<main.indexOf("lean=install_runtime(m)")&&main.indexOf("lean=install_runtime(m)")<main.indexOf('for index,target in enumerate(m["build_order"])'));
 check("main.new_copy_once",()=>(main.match(/adopted36=restore_adopted_guard36/g)||[]).length===1);
 check("main.no_rebuild_and_complete_partition",()=>main.includes('require(dependency_calls==0 and len(results)+len(uninvoked)==len(m["build_order"])')&&main.includes('new_calls==len(results)')&&main.includes('len(type_results)==sum(r["original"]["status"]=="PASS" for r in results)'));
 check("main.current_provider_count",()=>main.includes("len(ready)==len(restored)==59")&&main.includes("len(native_restored)==34")&&main.includes("len(external_restored)==25")&&main.includes('sum(r["object"]["bytes"] for r in restored)==38932776'));
 for(const k of ["guard36_consumption_snapshot","adopted_guard36_descriptor","adopted_guard36_copy_result"])check("main.output_binding."+k,()=>main.includes('"'+k+'":'));
 check("saved59.same_closed_component",()=>eq(m.adopted_guard36_helper,P("saved59_helper"))&&eq(m.adopted_guard36_descriptor,P("saved59_descriptor"))&&code.includes(R("saved59_helper"))&&D("saved59_peer").status==="CLOSED_UNCHANGED_COMPONENT_AND_DELIVERY_NO_EXECUTION");
 check("saved59.parent58_unchanged",()=>Object.entries(sd.parent_saved58.manifest_bindings).every(([k,p])=>eq(p,m[k]))&&eq(sd.authorities,m.guard36_consumption_snapshot));
 check("saved59.one_original_scope",()=>sd.providers.length===1&&sd.providers[0].index===58&&sd.providers[0].original_index===0&&sd.providers[0].module==="P196.CarrySwitchOriginalFirstReserveLoss"&&sd.providers[0].object.bytes===278872&&sd.providers[0].public_type_count===5&&sd.providers[0].ordered_audits.length===4);
 check("saved59.retention_exact_array",()=>eq(m.adopted_guard36_retention,sd.providers.map(p=>({path:p.retained_path,pin:p.object}))));
 check("finalizer.old38_and_previous_adopted_literal",()=>fin.slice(0,fin.indexOf("    adopted36=None"))===pf.slice(0,pf.indexOf('    missing=[r["path"]')));
 check("finalizer.old38_scope_retained",()=>fin.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"')&&fin.includes('"new_source_type_object_payloads_omitted":0')&&fin.includes('"new_external_archive_acquisitions":0'));
 check("finalizer.new_object_outside_omissions",()=>fin.includes('spec["path"] not in PRIOR_CARRIER_ALLOWLIST')&&fin.includes('spec["path"] not in OMITTED_PRIOR_CLOUD_FILES'));
 check("finalizer.one_object_full_emission",()=>fin.includes('adopted36={"objects":rows,"copy_result":result_pin,"complete":len(rows)==1 and')&&fin.includes('sum(r["pin"]["bytes"] for r in rows)==278872')&&fin.includes('all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None'));
 check("finalizer.new_copy_result_identity",()=>fin.includes('"P196_GUARD37_ADOPTED_GUARD36_COPY_RESULT_V1"')&&fin.includes('result["descriptor"]==CURRENT_MANIFEST["adopted_guard36_descriptor"]')&&fin.includes('result["retained_and_fully_emitted"]==specs'));
 check("finalizer.complete_includes_new",()=>fin.includes('adopted36 is not None and adopted36["complete"]')&&fin.includes('"adopted_guard36_saved_objects":adopted36'));
 check("interface.counts",()=>eq(iface.counts,m.counts));
 for(const [k,p]of Object.entries(iface.artifacts))check("interface.artifact."+k,()=>{const key={data_inverse:"data_inverse_index",bundle:"data_current_bundle",types:"data_current_types",graph:"data_current_graph",owner:"data_current_owner",manifest_data_inverse:"data_inverse_manifest",selection_data_inverse:"data_inverse_selection",authority_data_inverse:"data_inverse_authority",bundle_data_inverse:"data_inverse_bundle",types_data_inverse:"data_inverse_types",graph_data_inverse:"data_inverse_graph",owner_data_inverse:"data_inverse_owner"}[k]||k;return eq(p,P(key));});
 for(const [k,p]of Object.entries(api.artifacts))check("api.artifact."+k,()=>{const key={controller:"frozen_controller",authority:"frozen_authority",workflow:"frozen_workflow",data_inverse:"data_inverse_index",bundle:"data_current_bundle",types:"data_current_types",graph:"data_current_graph",owner:"data_current_owner",manifest_data_inverse:"data_inverse_manifest",selection_data_inverse:"data_inverse_selection",authority_data_inverse:"data_inverse_authority",bundle_data_inverse:"data_inverse_bundle",types_data_inverse:"data_inverse_types",graph_data_inverse:"data_inverse_graph",owner_data_inverse:"data_inverse_owner"}[k]||k;return eq(p,P(key));});
 check("api.interface_and_freeze",()=>eq(api.interface,P("interface"))&&eq(api.root_freeze.whole_freeze_inverse,P("freeze"))&&eq(api.root_freeze.frozen_controller,P("frozen_controller"))&&eq(api.root_freeze.frozen_authority,P("frozen_authority"))&&eq(api.root_freeze.frozen_workflow,P("frozen_workflow"))&&eq(api.counts,m.counts));
 check("api.types_bundle_graph_owner",()=>eq(api.complete_public_type_bindings,P("data_current_types"))&&eq(api.whole_source_driver_bundle,P("data_current_bundle"))&&eq(api.complete_dependency_graph,P("data_current_graph"))&&eq(api.current_source_owner_qualification,P("data_current_owner")));
 check("api.root_current",()=>eq(api.root_current_targets,P("root_targets"))&&eq(api.root_current_graph,P("root_graph"))&&eq(api.root_current_owner,P("root_owner")));
 check("api.full_output_contract",()=>eq(api.output_contract,iface.actual_result_contract));
 check("index.primary",()=>eq(ix.API,P("author_api"))&&eq(ix.MAP,P("author_map"))&&eq(ix.interface,P("interface"))&&eq(ix.primary,{controller:P("frozen_controller"),authority:P("frozen_authority"),workflow:P("frozen_workflow")})&&eq(ix.root_freeze,P("freeze"))&&eq(ix.counts,m.counts));
 const files=mp.files.concat(append.files),paths=files.map(r=>r.path);
 check("delivery.paths_unique",()=>new Set(paths).size===paths.length);
 files.forEach((r,i)=>check("delivery.leaf."+i,()=>eq(C.H.textPin(get(r.pin)),r.pin)));
 check("delivery.no_ACTIVATE",()=>files.every(r=>!r.path.endsWith("/ACTIVATE.json"))&&mp.activation_path_absent===true);
 for(const [n,p]of Object.entries({"CONTROLLER.py":P("frozen_controller"),"AUTHORITY.json":P("frozen_authority"),"MANIFEST.json":P("manifest"),"SELECTION.json":P("selection")}))check("delivery.canonical."+n,()=>eq(files.find(r=>r.path==="research/checkpoints/494839-original-guard37/"+n)?.pin,p));
 check("delivery.canonical_workflow",()=>eq(files.find(r=>r.path===".github/workflows/research-494839-original-guard37-once.yml")?.pin,P("frozen_workflow")));
 for(const [n,p]of Object.entries({"CONTROLLER.py":P("controller"),"AUTHORITY.json":P("authority"),"WORKFLOW.yml":P("workflow")}))check("delivery.disabled_history."+n,()=>files.some(r=>r.path.includes("/disabled/")&&eq(r.pin,p)));
 check("delivery.append_base",()=>eq(append.base_map,P("author_map")));
 check("bounded_bootstrap.reused",()=>D("bounded_bootstrap_peer").status==="CLOSED_UNCHANGED_BOUNDED_BOOTSTRAP_AND_EXACT_ROOT_FREEZE"&&D("bounded_bootstrap_peer").comparisons===96&&D("bounded_bootstrap_peer").findings.length===0);
}
for(const f of [verifyStructure,verifyHistory,verifyIntake,verifyIntegrationDelivery]){try{f(C);}catch(e){check("section.fatal."+f.name,()=>{throw e;});}}
return {schema:"P196_FRONTIER_GUARD37_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings,subject_execution:false,source_driver_provider_controller_helper_invocations:0,endpoint_or_ref_actions:0};
}
