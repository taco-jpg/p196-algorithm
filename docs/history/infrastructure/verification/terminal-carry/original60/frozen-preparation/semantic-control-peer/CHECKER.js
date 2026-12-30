// Independent Native60 static-review functions. These operate only on supplied immutable text and JSON. They do not execute the reviewed controller, helper, transport, workflow, Lean sources or providers.

function controlTextInventory(raw){const lines=raw.split("\n"),functions={},globals=[];for(let i=0;i<lines.length;i++){const m=lines[i].match(/^def ([A-Za-z0-9_]+)\(/);if(m){let j=i+1;while(j<lines.length&&(lines[j].trim()===""||/^[ \t]/.test(lines[j])))j++;functions[m[1]]=lines.slice(i,j).join("\n").trimEnd()+"\n";i=j-1;}else if(/^[A-Z][A-Z0-9_]*\s*=/.test(lines[i]))globals.push(lines[i]);}const values={};for(const line of globals){const m=line.match(/^(\w+)\s*=\s*(.*)$/);try{values[m[1]]=JSON.parse(m[2]);}catch{values[m[1]]=m[2]==="None"?null:{literal:m[2]};}}return{functions,globals,values};}

function reviewContracts(sources,repairs,H){
const checks=[];const eq=(id,a,b)=>checks.push({id,ok:JSON.stringify(a)===JSON.stringify(b)});
function contract(raw){const rx=/^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|elab|instance)\s+(?:"([^"]+)"|([A-Za-z0-9_'\.]+))/gm,ms=[...raw.matchAll(rx)],declarations=ms.map((m,i)=>{let s=raw.slice(m.index,i+1<ms.length?ms[i+1].index:raw.length);const a=s.indexOf("\n#print axioms");if(a>=0)s=s.slice(0,a);s=s.trimEnd();const p=s.indexOf(" := by"),v=s.indexOf(" := ");return{name:m[2]||m[3],kind:m[1],header:p>=0?s.slice(0,p):v>=0?s.slice(0,v):s};});const lines=raw.split(/\r?\n/);return{declarations,imports:lines.filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/)),options:lines.filter(x=>x.startsWith("set_option ")),audits:lines.filter(x=>x.startsWith("#print axioms "))};}
const byName=new Map(sources.map(x=>[x.module,x]));let headers=0,audits=0;
for(const r of repairs){const s=byName.get(r.module);eq(r.original_index+":source",s.source,r.successor_source);let old=s.full_source;
for(let j=r.operations.length-1;j>=0;j--){const p=r.operations[j],a=Array.from(old),len=Array.from(p.replacement).length;eq(r.original_index+":reverse:"+j,a.slice(p.offset_chars,p.offset_chars+len).join(""),p.replacement);old=a.slice(0,p.offset_chars).join("")+p.old+a.slice(p.offset_chars+len).join("");}
eq(r.original_index+":bytes",H.utf8ByteLength(old),r.original_source.bytes);eq(r.original_index+":sha",H.sha256Text(old),r.original_source.sha256);
const before=contract(old),after=contract(s.full_source);
for(const[label,got,want]of[["before",before,r.original_contract],["after",after,r.successor_contract]]){eq(r.original_index+label+":count",got.declarations.length,want.declarations.length);got.declarations.forEach((d,i)=>{for(const k of["name","kind","header"])eq(r.original_index+label+":"+i+":"+k,d[k],want.declarations[i]?.[k]);});for(const k of["imports","options","audits"])eq(r.original_index+label+":"+k,got[k],want[k]);}
eq(r.original_index+":unchanged",before,after);headers+=before.declarations.length;audits+=before.audits.length;}
const findings=checks.filter(x=>!x.ok);return{schema:"P196_NATIVE60_INDEPENDENT_CONTRACT_EXTRACTION_REVIEW_V1",checks,summary:{checks:checks.length,findings:findings.length,repairs:repairs.length,headers,audits},findings,reviewed_code_executed:false};}

function reviewNative60Data(F,G,H){
const checks=[],norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const eq=(id,a,b)=>checks.push({id,ok:JSON.stringify(norm(a))===JSON.stringify(norm(b))});
const yes=(id,ok)=>checks.push({id,ok:!!ok});
const m=F.manifest.parsed,old=F.old_manifest.parsed,p=F.continuation.parsed,oldp=F.old_continuation.parsed,a=F.authority.parsed,olda=F.old_authority.parsed,t=F.transport.parsed,oldt=F.old_transport.parsed,inv=F.inventory.parsed,sel=F.selection.parsed,r=F.record.parsed,ledger=F.ledger.parsed,providers=F.registry.parsed,iface=F.interface.parsed;
for(const[k,x]of Object.entries(F)){if(!x.raw)continue;eq("identity:"+k+":bytes",H.utf8ByteLength(x.raw),x.identity.bytes);eq("identity:"+k+":sha",H.sha256Text(x.raw),x.identity.sha256);eq("identity:"+k+":readback",x.readback,true);}
eq("manifest:schema",m.schema,"P196_NATIVE60_FROZEN_TERMINAL_CONTINUATION_MANIFEST_V1");eq("manifest:status",m.status,"FROZEN_SOURCE_ONLY_AWAITING_ROOT_ACTIVATION");eq("manifest:disabled_head",m.inspected_head,null);
for(const k of["repository","branch","native_owner","execution_order","activation_owner","runtime","partial_artifact","stdlib_provider","limits","retained_foundation","legacy_checkout_archive","source_revision_qualification"])eq("manifest:preserved:"+k,m[k],old[k]);
eq("manifest:limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
eq("manifest:providers",m.providers,providers);eq("manifest:provider_count",m.provider_count,1038);eq("manifest:provider_bytes",m.provider_raw_bytes,providers.reduce((s,x)=>s+x.object.bytes,0));eq("manifest:provider_bytes_literal",m.provider_raw_bytes,668678032);
eq("manifest:subjects_inventory",m.subjects,inv.subjects);eq("manifest:subjects_selection",m.subjects,sel.subjects);
eq("manifest:subject_count",m.subjects.length,72);eq("manifest:audits",m.subjects.reduce((s,x)=>s+x.audits.length,0),449);eq("manifest:source_bytes",m.subjects.reduce((s,x)=>s+x.source.bytes,0),891028);
eq("manifest:targets",m.subjects.map(x=>x.source.git_blob),G.NATIVE60_TARGETS);
eq("current:registry",G.NATIVE60_REGISTRY_PIN,F.registry.identity);eq("current:ledger",G.NATIVE60_CUMULATIVE_PIN,F.ledger.identity);eq("current:ledger_count",ledger.count,710);eq("current:ledger_unique",new Set(ledger.consumed_source_ids).size,710);
const consumed=new Set(ledger.consumed_source_ids),acceptedIds=new Set(providers.map(x=>x.source.git_blob)),known=new Set(providers.map(x=>x.module).concat(["Std","Lean"]));
for(const x of m.subjects){yes("target:"+x.index+":unconsumed",!consumed.has(x.source.git_blob));yes("target:"+x.index+":unaccepted_source",!acceptedIds.has(x.source.git_blob));yes("target:"+x.index+":new_module",!known.has(x.module));yes("target:"+x.index+":imports_closed",x.imports.every(n=>known.has(n)));eq("target:"+x.index+":path",x.relative_source,x.module.replaceAll(".","/")+".lean");known.add(x.module);}
const allowed=["schema","current_workflow_source","expected_run_number","historical_run_count","archive_input_transport","accepted_provider_count","cumulative_consumed_count","selection","continuation","candidate_inventory","selected_source_count","ordered_audit_count","qualification","accepted_registry","cumulative_consumption","current_source_selection_authority","source_selection_authority","measured_repairs"];
for(const k of Object.keys(olda))if(!allowed.includes(k))eq("authority:historical:"+k,a[k],olda[k]);
eq("authority:changed_fields",Object.keys(olda).filter(k=>JSON.stringify(norm(olda[k]))!==JSON.stringify(norm(a[k]))),allowed);
eq("authority:prior_authority",a.prior_native59_source_authority,olda.source_selection_authority);eq("authority:prior_contract_corrections",a.prior_native59_contract_corrections,olda.contract_corrections);eq("authority:current_contract_changes",a.current_contract_changes,[]);
eq("authority:intake_peer",a.source_intake_peer,F.intake_peer.identity);eq("authority:continuation",a.continuation,F.continuation.identity);eq("authority:selection",a.selection,F.selection.identity);eq("authority:transport",a.archive_input_transport,F.transport.identity);
const changedTransport=["schema","script_path","script","workflow_insertion","generation_change","qualification"];
for(const k of Object.keys(oldt))if(!changedTransport.includes(k))eq("transport:historical:"+k,t[k],oldt[k]);
eq("transport:changed_fields",Object.keys(oldt).filter(k=>JSON.stringify(norm(oldt[k]))!==JSON.stringify(norm(t[k]))),changedTransport);
eq("transport:prior_descriptor",t.original59_transport,F.old_transport.identity);eq("transport:prior_script",t.original59_script,F.old_script.identity);
eq("transport:new_script",t.script,F.script.identity);eq("transport:script_sites",t.generation_change.exact_script_sites,11);eq("transport:workflow_sites",t.generation_change.exact_workflow_sites,1);eq("transport:limits_unchanged",t.generation_change.resource_limits_changed,false);

const ti=F.transport_inverse.parsed;
for(const[k,before,after]of[["script",F.old_script.raw,F.script.raw],["workflow",F.old_workflow.raw,F.workflow.raw]]){let x=before;ti[k].operations.forEach((o,i)=>{eq("transport:"+k+":site:"+i,x.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);x=x.slice(0,o.offset_utf16)+o.after+x.slice(o.offset_utf16+o.before.length);});eq("transport:"+k+":forward",x,after);x=after;[...ti[k].operations].reverse().forEach((o,i)=>{eq("transport:"+k+":reverse_site:"+i,x.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);x=x.slice(0,o.offset_utf16)+o.before+x.slice(o.offset_utf16+o.after.length);});eq("transport:"+k+":reverse",x,before);}
eq("transport:inverse_script_count",ti.script.operations.length,11);eq("transport:inverse_workflow_count",ti.workflow.operations.length,1);
const rows=r.dispositions,pass=rows.filter(x=>x.raw_status==="PASS").map(x=>x.index),reject=rows.filter(x=>x.raw_status==="REJECTED").map(x=>x.index),blocked=rows.filter(x=>x.classification==="EXPLICIT_UNINVOKED").map(x=>x.index);
eq("plan:original_partition",[pass,reject,blocked.length],[[0,1,2,4,5,6,7,17,23,25,30,40,41,53,71,73],[3,8,14,20,24,26,28,57,63],49]);
eq("plan:original_count",p.original59_targets.length,74);const fileMap=new Map(F.file_index.parsed.files.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}])),repair=new Map(F.repairs.parsed.subjects.map(x=>[x.original_index,x]));
p.original59_targets.forEach((item,i)=>{const original=old.subjects[i],row=rows[i];for(const[k,v]of Object.entries({native:59,index:i,module:original.module,original_source:original.source,original_classification:row.classification,original_status:row.raw_status,source_invocations:blocked.includes(i)?0:1,evidence:F.record.identity}))eq("plan:original:"+i+":"+k,item[k],v);
yes("plan:original:"+i+":reason",typeof item.reason==="string"&&item.reason.trim().length>0);
if(pass.includes(i)){eq("plan:original:"+i+":pass",[item.disposition,item.current_source,item.revision_pin],["ADOPTED_PROVIDER",null,null]);}
else if(reject.includes(i)){const rr=repair.get(i);eq("plan:original:"+i+":repair",[item.disposition,item.current_source,item.revision_pin],["MEASURED_REPAIR",m.subjects[rr.current_index].source,F.repairs.identity]);}
else{eq("plan:original:"+i+":uninvoked",[item.disposition,item.current_source,item.revision_pin,item.original_uninvoked],["UNCHANGED_UNENTERED",original.source,null,fileMap.get("originals/source_"+i+"/UNINVOKED.json")]);}});
eq("plan:target_ids",p.target_git_blobs,G.NATIVE60_TARGETS);eq("plan:post59_targets",p.post59_targets,G.NATIVE60_TARGETS.slice(58));
eq("plan:disposition_counts",p.disposition_counts,{ADOPTED_PROVIDER:16,MEASURED_REPAIR:9,UNCHANGED_UNENTERED:49,POST59_NEW_MATH:14,HELD:0});
eq("plan:source_authorities",p.source_review_authorities,inv.source_review_authorities);eq("plan:peer_ids",p.source_peer_pins.map(x=>x.git_blob),G.NATIVE60_FROZEN_COHORT_FACTS.new_source_peer_ids);
eq("plan:inherited_plan",p.inherited_native59_continuation,F.old_continuation.identity);eq("plan:held44",p.inherited_original44_held_count,oldp.inherited_original44_held_count);eq("plan:exclusive_routing",p.exclusive_routing,oldp.exclusive_routing);
eq("plan:separate_std_ids",p.separate_std_consumed_ids,oldp.separate_std_consumed_ids);eq("plan:separate_stock_ids",p.separate_stock_consumed_ids,G.NATIVE60_STOCK_CONSUMED_IDS);
eq("plan:separate_additions",[p.separate_std_provider_additions,p.separate_stock_provider_additions],[0,0]);eq("plan:native_global",[p.native59_consumed_count,p.global_consumed_count],[708,710]);
const priorNames=["NATIVE50_HISTORICAL_INPUT_CUSTODY",...Array.from({length:9},(_,i)=>"NATIVE"+(51+i)+"_ADDITIONAL_HISTORICAL_INPUT_CUSTODY")],prior=priorNames.flatMap(n=>G[n]),fresh=G.NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,priorSet=new Set(prior.map(x=>x.git_blob)),all=new Map();
for(const x of prior.concat(fresh)){if(all.has(x.git_blob))eq("custody:duplicate_identity:"+x.git_blob,x,all.get(x.git_blob));else all.set(x.git_blob,x);}
eq("custody:counts",[priorSet.size,fresh.length,new Set(fresh.map(x=>x.git_blob)).size,all.size],[2062,615,615,2677]);eq("custody:new_overlap",fresh.filter(x=>priorSet.has(x.git_blob)).length,0);
fresh.forEach((x,i)=>yes("custody:new_pin_shape:"+i,/^[a-f0-9]{40}$/.test(x.git_blob)&&/^[a-f0-9]{64}$/.test(x.sha256)&&Number.isInteger(x.bytes)&&x.bytes>=0));
for(const name of["native59_input_custody"])for(const[scope,obj]of[["authority",a],["transport",t],["continuation",p]])eq("custody:"+scope+":"+name,obj[name],fresh);
const gvals={...G,NATIVE60_SELECTION_PIN:F.selection.identity,NATIVE60_CONTINUATION_PIN:F.continuation.identity};
for(const[varname,data,func]of[["authority",a,"current_main_execution_authority60"],["transport",t,"current_main_execution_authority60"],["plan",p,"continuation60_guard"]]){
const code=F.functions.parsed.functions[func],rx=new RegExp(varname+'\\["([^"]+)"\\]\\s*==\\s*([A-Z][A-Z0-9_]*\\b|"(?:[^"\\\\]|\\\\.)*"|[0-9]+)','g');
for(const match of code.matchAll(rx)){const expected=/^[A-Z]/.test(match[2])?gvals[match[2]]:JSON.parse(match[2]);if(expected!==undefined)eq("direct:"+varname+":"+match[1]+":"+match[2],data[match[1]],expected);}
const brx=new RegExp(varname+'\\["([^"]+)"\\]\\s+is\\s+(True|False)','g');for(const match of code.matchAll(brx))eq("direct:"+varname+":"+match[1]+":"+match[2],data[match[1]],match[2]==="True");}
const findings=checks.filter(x=>!x.ok);return{schema:"P196_NATIVE60_INDEPENDENT_BOUND_CONTROL_DATA_CHECKS_V1",checks,summary:{checks:checks.length,findings:findings.length},findings,qualification:"Independent text, inverse and JSON reconciliation only. No reviewed helper, controller, source, provider, workflow or ref was executed. Four Root freeze assignments and fresh capture remain separate.",execution_performed:false};}



function reviewNative60Packaging(F,G,H){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const checks=[];const check=(name,ok,details)=>checks.push({name,pass:!!ok,...(ok?{}:{details})});
 const api=F.api.parsed,idx=F.index.parsed,map=F.map.parsed,rows=map.entries;
 const pp=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha});
 const sorted=x=>x.slice().sort((a,b)=>a.path.localeCompare(b.path));
 check("author_api_pin",eq(idx.api,F.api.identity));
 for(const [field,k] of [["controller","controller"],["manifest","manifest"],["observation_template","observation"],["interface","interface"],["whole_inverse","inverse"],["authority","authority"],["continuation","continuation"],["selection","selection"],["transport_descriptor","transport"],["transport_script","script"],["workflow","workflow"],["transport_inverse","transport_inverse"],["physical_map","map"],["noncustody_git_entries","noncustody"]])check("index."+field,eq(idx[field],F[k].identity),{actual:idx[field],expected:F[k].identity});
 for(const [field,k] of [["exact_parent","parent"],["exact_author_controller","controller"],["whole_controller_inverse","inverse"],["structural_intermediate","structural"],["structural_to_bound_delta","delta"],["complete_new_function_sources","functions"],["complete_added_globals","globals"],["interface","interface"],["manifest","manifest"],["observation_template","observation"],["authority","authority"],["continuation","continuation"],["selection","selection"],["source_bundle","sources"],["source_inventory","inventory"],["current_disposition_overlay","overlay"],["nine_proof_revisions","repairs"],["source_admission","admission"],["independent_source_intake_peer","intake_peer"]])check("api."+field,eq(api[field],F[k].identity),{actual:api[field],expected:F[k].identity});
 const assignments=F.globals.parsed.assignments;
 check("global_count",Object.keys(assignments).length===52&&F.globals.parsed.assignment_count===52);
 for(const [name,value] of Object.entries(assignments))check("global_artifact."+name,eq(value,G.values[name]));
 check("function_inventory_count",api.new_functions.length===7);
 for(const row of api.new_functions){const raw=F.functions.parsed.functions[row.name];check("function_exists."+row.name,typeof raw==="string");check("function_signature."+row.name,raw.split("\n")[0]===row.signature);check("function_hash."+row.name,H.utf8ByteLength(raw)===row.full_text_identity.bytes&&H.sha256Text(raw)===row.full_text_identity.sha256);check("function_body_embedded_once."+row.name,F.controller.raw.split(raw).length===2);}
 check("map_count",rows.length===2802&&map.counts.paths===2802);
 check("unique_paths",new Set(rows.map(x=>x.path)).size===rows.length);
 check("unique_ids",new Set(rows.map(x=>x.sha)).size===map.counts.unique_blob_ids);
 check("sum_bytes",rows.reduce((s,x)=>s+x.bytes,0)===map.counts.total_referenced_bytes);
 const identities=new Map();
 for(const [i,r] of rows.entries()){
  check("placement."+i,r.mode==="100644"&&r.type==="blob"&&/^[0-9a-f]{40}$/.test(r.sha)&&/^[0-9a-f]{64}$/.test(r.sha256)&&Number.isInteger(r.bytes)&&r.bytes>=0&&!r.path.startsWith("/")&&!r.path.split("/").includes(".."));
  const old=identities.get(r.sha);if(old)check("duplicate_identity."+i,old.bytes===r.bytes&&old.sha256===r.sha256);else identities.set(r.sha,r);
 }
 const cp=map.git_tree_construction.custody_relative_root;
 const flat=[];
 for(let i=0;i<7;i++){
  const item=F["chunk"+i], part=api.physical_custody.chunked_git_entries[i];
  check("chunk_pin."+i,eq(item.identity,part.pin));check("chunk_length."+i,item.parsed.length===part.count&&item.parsed.length<=400);
  for(const r of item.parsed){check("custody_leaf."+r.path,r.path===r.sha&&/^[0-9a-f]{40}$/.test(r.path));flat.push({...r,path:cp+"/"+r.path});}
 }
 const all=[...flat,...F.noncustody.parsed];
 check("chunk_custody_count",flat.length===2677);
 check("chunk_noncustody_count",F.noncustody.parsed.length===125);
 check("whole_tree_entry_inverse",eq(sorted(all),sorted(rows.map(pp))));
 check("chunks_unique_paths",new Set(all.map(x=>x.path)).size===all.length);
 const custody=new Map(rows.filter(r=>r.path.startsWith(cp+"/")).map(r=>[r.sha,r]));
 check("declared_custody_count",custody.size===2677&&map.counts.declared_input_custody===2677);
 const declared=[];
 for(const [name,value] of Object.entries(G.values))if(name.includes("INPUT_CUSTODY")&&Array.isArray(value))declared.push(...value);
 const uniq=new Map(declared.map(x=>[x.git_blob,x]));
 check("declared_global_union",uniq.size===2677);
 for(const [sha,pin] of uniq){const r=custody.get(sha);check("declared_custody."+sha,!!r&&r.bytes===pin.bytes&&r.sha256===pin.sha256);}
 check("selected_source_count",F.inventory.parsed.subjects.length===72&&map.counts.selected_source_paths===72);
 for(const s of F.inventory.parsed.subjects){const path=api.logical_root+"/sources/"+s.relative_source;const r=rows.find(x=>x.path===path);check("source_placement."+s.index,!!r&&r.sha===s.source.git_blob&&r.bytes===s.source.bytes&&r.sha256===s.source.sha256);}
 check("no_activation_path",rows.every(r=>!r.path.endsWith("/ACTIVATE.json"))&&map.activation_selector_included===false);
 check("no_tree_creation_claim",map.tree_created===false&&map.commit_created===false&&map.ref_updated===false);
 check("physical_readback_not_claimed",api.physical_custody.physical_tree_readback_performed_by_author===false);
 check("current_counts",api.current_source_scope.subjects===72&&api.current_source_scope.ordered_audits===449&&api.current_source_scope.source_bytes===891028&&api.current_baseline.provider_count===1038&&api.current_baseline.global_count===710);
 check("closed_helper_binding",eq(api.terminal59_helper.independent_peer,F.helper_peer.identity));
 check("historical_preservation_metadata",api.preserved_history.function_count===154&&api.preserved_history.assigned_global_count===709&&api.preserved_history.added_functions===7&&api.preserved_history.added_globals===52&&api.preserved_history.functions_modified.length===0&&api.preserved_history.globals_modified.length===0);
 return {schema:"P196_NATIVE60_INDEPENDENT_PACKAGING_CHECKS_V1",checks,summary:{checks:checks.length,findings:checks.filter(x=>!x.pass).length},findings:checks.filter(x=>!x.pass),qualification:"Static exact text, identity, dictionary and intended placement comparisons only. No Git tree, controller, helper, transport, Lean source or provider was executed."};
}



function reviewNative60FinalCapture(F,G){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[];const check=(name,ok,details)=>checks.push({name,pass:!!ok,...(ok?{}:{details})});
 const a=F.ancestry.parsed,old=F.old_ancestry.parsed,suffix=F.suffix.parsed,iface=F.interface.parsed.ancestry,obs=F.observation.parsed,template=F.template.parsed,history=F.history.parsed,prior=F.old_history.parsed,rawrun=F.original_run.parsed;
 const prefix=a.records,tail=suffix.records,all=[...prefix,...tail];
 check("ancestry_schema",a.schema===iface.schema&&a.status===iface.status);
 check("ancestry_repository",a.repository==="taco-jpg/p196-algorithm"&&a.branch==="main");
 check("ancestry_authority",eq(a.current_execution_authority,F.authority.identity));
 check("ancestry_previous_pin",eq(a.prior_native59_ancestry,F.old_ancestry.identity));
 check("ancestry_prior_count",old.records.length===442&&a.preserved_prior59_prefix_count===442);
 check("ancestry_whole_prior_tail",same(prefix.slice(-442),old.records));
 check("ancestry_new_count",prefix.length===496&&prefix.length-old.records.length===54);
 check("ancestry_counts",a.prefix_record_count===496&&a.suffix_record_count===119&&a.full_record_count===615);
 check("ancestry_bounds",prefix.length<=iface.prefix_limit&&tail.length<=iface.suffix_limit&&all.length<=iface.total_limit);
 check("suffix_pin",eq(a.original47_ancestry,F.suffix.identity)&&eq(a.original47_ancestry,old.original47_ancestry));
 check("suffix_count",tail.length===119);
 check("suffix_join",prefix.at(-1).parents.includes(tail[0].commit)&&tail[0].commit===a.suffix_join_commit&&a.suffix_join_commit===old.suffix_join_commit);
 check("chain_uniqueness",new Set(all.map(r=>r.commit)).size===all.length);
 for(let i=0;i<all.length;i++){
  const r=all[i];
  check("record_shape."+i,/^[0-9a-f]{40}$/.test(r.commit)&&/^[0-9a-f]{40}$/.test(r.tree)&&Array.isArray(r.parents)&&r.parents.every(p=>/^[0-9a-f]{40}$/.test(p))&&r.authenticated_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+r.commit);
  if(i+1<all.length)check("complete_link."+i,r.parents.includes(all[i+1].commit));
 }
 const changedOld=new Set(["schema","current_execution_authority","checkpoint_parent","records","prefix_record_count","full_record_count","captured_main_ref","capture_retrieval_qualification"]);
 for(const [k,v] of Object.entries(old))if(!changedOld.has(k))check("prior_field."+k,same(v,a[k]));
 const newKeys=Object.keys(a).filter(k=>!(k in old));
 check("exact_new_ancestry_fields",eq(newKeys.slice().sort(),["native59_record","native59_evidence_commit","prior_native59_ancestry","preserved_prior59_prefix_count","prior_native59_captured_main_ref","native60_capture"].sort()));
 for(const [k,v] of Object.entries(iface.required_current_fields))check("ancestry_required."+k,eq(a[k],v));
 for(const sha of iface.required_current_anchors)check("ancestry_anchor."+sha,all.some(r=>r.commit===sha));
 check("previous_ref_preserved",eq(a.prior_native59_captured_main_ref,old.captured_main_ref));
 check("capture_count",a.native60_capture.new_record_count===54&&a.native60_capture.metadata_pins.length===54);
 check("capture_metadata_pin_order",same(a.native60_capture.metadata_pins,prefix.slice(0,54).map(r=>r.metadata_pin)));
 check("capture_retries",a.native60_capture.metadata_retry_count===0&&a.native60_capture.history_collection_count===0);
 for(let i=0;i<54;i++){
  const r=prefix[i],m=F["commit"+i],j=m.parsed;
  check("new_metadata_pin."+i,eq(m.identity,r.metadata_pin));
  check("new_metadata_commit."+i,j.sha===r.commit);
  check("new_metadata_tree."+i,j.tree.sha===r.tree);
  check("new_metadata_parents."+i,same(j.parents.map(p=>p.sha),r.parents));
  check("new_metadata_url."+i,j.url===r.authenticated_url);
  check("new_first_parent."+i,r.parents[0]===prefix[i+1].commit);
 }
 check("capture_ref_identity",eq(a.captured_main_ref,F.current_ref.identity));
 check("capture_ref_request",F.current_ref.parsed.ref==="refs/heads/main"&&F.current_ref.parsed.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/refs/heads/main");
 check("capture_ref_head",F.current_ref.parsed.object.type==="commit"&&F.current_ref.parsed.object.sha===a.checkpoint_parent&&prefix[0].commit===a.checkpoint_parent);
 check("manifest_head",F.manifest.parsed.inspected_head===a.checkpoint_parent);
 const oldm=F.old_manifest.parsed;const clone={...oldm,inspected_head:a.checkpoint_parent};
 check("manifest_only_inspected_head",same(clone,F.manifest.parsed));
 const patched=F.old_manifest.raw.replace(/("inspected_head"\s*:\s*)null/,"$1"+JSON.stringify(a.checkpoint_parent));
 check("manifest_whole_exact_single_replacement",patched===F.manifest.raw);
 check("history_count",history.total_count===59&&history.workflow_runs.length===59&&prior.total_count===58&&prior.workflow_runs.length===58);
 check("history_whole_previous_order",same(history.workflow_runs.slice(0,58),prior.workflow_runs));
 check("history_exact_original59",same(history.workflow_runs[58],rawrun));
 check("history_provenance_previous",eq(history.provenance.previous_snapshot,F.old_history.identity)&&same(history.provenance.previous_provenance,prior.provenance));
 check("history_provenance_original",eq(history.provenance.appended_original_metadata,F.original_run.identity));
 check("history_scope",history.provenance.collection_attempted===false&&history.provenance.collection_retry_count===0&&history.provenance.live_history_equivalence_claimed===false);
 check("history_unique",new Set(history.workflow_runs.map(r=>r.id)).size===59&&new Set(history.workflow_runs.map(r=>r.run_number)).size===59);
 for(const run of history.workflow_runs)check("terminal_history."+run.id,run.workflow_id===472486473&&run.status==="completed"&&run.run_number>=1&&run.run_number<=59);
 check("original59_identity",rawrun.id===52832473395&&rawrun.run_number===59&&rawrun.run_attempt===1&&rawrun.head_sha==="66f2aefce4885e0bd674a0f2b76a9b18b0fbd947"&&rawrun.status==="completed"&&rawrun.conclusion==="failure");
 const binding=F.interface.parsed.root_observation_binding;
 check("observation_schema",obs.schema===binding.expected_schema&&obs.status===binding.status);
 check("observation_root_freeze",obs.root_authorized_control_observation===true&&obs.root_freeze_required===false);
 check("observation_controller",eq(obs.controller,F.controller.identity)&&eq(obs.preparation.controller,F.controller.identity));
 check("observation_manifest",obs.manifest_sha256===F.manifest.identity.sha256&&eq(obs.preparation.manifest,F.manifest.identity));
 check("observation_history",eq(obs.authenticated_history_snapshot,F.history.identity));
 check("observation_ancestry",eq(obs.evidence_ancestry_pin,F.ancestry.identity));
 check("observation_confirmation",eq(obs.history_commit_confirmation,F.confirmation.identity)&&eq(obs.history_commit_confirmation,G.values.NATIVE60_HISTORY_COMMIT_CONFIRMATION_PIN));
 check("observation_no_collection",obs.history_collection_attempted===false&&obs.history_collection_attempt_count===0&&obs.history_collection_succeeded===false&&obs.history_collection_retry_count===0&&obs.history_collection_failure===null);
 check("observation_retry_equation",obs.history_api_retry_performed===false&&obs.ancestry_metadata_retry_performed===false&&obs.api_retry_performed===(obs.history_api_retry_performed||obs.ancestry_metadata_retry_performed));
 check("observation_no_live_claim",obs.live_history_claimed===false);
 check("observation_next_number",obs.expected_next_run_number===60);
 check("observation_history_ids",eq(obs.historical_run_ids.slice().sort((a,b)=>a-b),history.workflow_runs.map(r=>r.id).sort((a,b)=>a-b)));
 check("observation_preparation",obs.preparation_status==="ROOT_FROZEN_NATIVE60_TERMINAL_CONTINUATION"&&obs.preparation.status===obs.preparation_status&&obs.preparation.checkpoint==="research/checkpoints/494839-native60");
 const allowed=binding.required_updates;
 function diffs(a,b,p="",out=[]){if(same(a,b))return out;if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){for(const k of new Set([...Object.keys(a),...Object.keys(b)]))diffs(a[k],b[k],p?p+"."+k:k,out);}else out.push(p);return out;}
 const paths=diffs(template,obs);
 for(const p of paths)check("allowed_observation_update."+p,allowed.some(k=>p===k||p.startsWith(k+".")));
 for(const p of allowed)check("required_observation_update."+p,paths.some(k=>k===p||k.startsWith(p+".")));
 return {schema:"P196_NATIVE60_INDEPENDENT_FINAL_CAPTURE_CHECKS_V1",checks,summary:{checks:checks.length,findings:checks.filter(x=>!x.pass).length,new_metadata:54,preserved_prefix:442,prefix:496,suffix:119,total:615,history_rows:59},findings:checks.filter(x=>!x.pass),manifest_changes:["inspected_head"],observation_changed_leaf_paths:paths,qualification:"Immutable Git text/JSON and original metadata projections only. No workflow collection, original-log fetch, artifact download, controller, helper, Lean, provider or ref execution. Any later parent extension requires a separately qualified append; this review covers exactly1747b8c1ef17a25057c562b7d0628111401792ff."};
}
