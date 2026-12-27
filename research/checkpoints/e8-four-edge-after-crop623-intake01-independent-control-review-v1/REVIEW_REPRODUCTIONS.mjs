/** Independent static control review reproductions. No invocation occurs on import.
 * Context supplies ordinary immutable Git readers, hash helpers and exact verified input slots.
 * No original artifacts, opaque bodies, compiler, workflow, intake or refs are accessed.
 */
export function buildReviewVerifiers(context) {
 const { N, H, G, load, store, tools } = context;
 const read = async function read(sha){
 const cached=load(N+"body_"+sha);if(cached!==undefined)return cached;
 const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:sha});
 if(r.isError)throw Error("Git blob error "+sha);
 const t=r.structuredContent?.content;if(typeof t!=="string"||G.textPin(t).git_blob!==sha)throw Error("Blob mismatch "+sha);
 store(N+"body_"+sha,t);store(N+"pin_"+sha,G.textPin(t));return t;
};
 const readTree = async function readTree(sha){
 const cached=load(N+"TREE_"+sha);if(cached)return cached;
 const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha});
 if(r.isError)throw Error("Tree API error "+sha);
 const o=H.unwrap(r);if(o.sha!==sha||o.truncated===true||!Array.isArray(o.tree))throw Error("Incomplete tree "+sha);
 const entries=o.tree.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})}));
 if(G.treeHash(entries)!==sha)throw Error("Canonical tree mismatch "+sha);
 const obj={sha,entries,entry_count:entries.length,truncated:false,canonical_hash_verified:true};
 store(N+"TREE_"+sha,obj);const ids=load(N+"tree_ids")||[];if(!ids.includes(sha))ids.push(sha);store(N+"tree_ids",ids);return obj;
};
 const resolve = async function resolve(root,path){
 const parts=path.replace(/^\//,"").split("/");let sha=root;const chain=[];
 for(let i=0;i<parts.length;i++){
  const node=await readTree(sha),e=node.entries.find(x=>x.path===parts[i]);chain.push({tree:sha,component:parts[i],entry:e??null});
  if(!e)return {path,exists:false,chain};
  if(i===parts.length-1)return {...e,path,exists:true,chain};
  if(e.type!=="tree")throw Error("Non-directory "+path);sha=e.sha;
 }throw Error("Empty path");
};
async function verifyInverses(){
 const checks=load(N+"checks")||[];
 function check(name,ok,detail){if(!ok)throw Error("Independent check failed: "+name);checks.push({check:name,result:"PASS",detail});}
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const match=(t,p)=>eq(G.textPin(t),p);
 const inv=load(N+"inverse"),transformed=[];
 for(const kind of ["wrapper","workflow","assembler"]){
  const d=inv[kind],old=await read(d.old.git_blob),cur=await read(d.current.git_blob);
  check(kind+":old-full-pin",match(old,d.old),d.old);
  check(kind+":current-full-pin",match(cur,d.current),d.current);
  let text=old;const records=[];
  for(const group of d.groups){
   check(kind+":"+group.index+":pre-pin",match(text,group.before_pin),group.before_pin);
   const positions=[];for(let p=text.indexOf(group.before);p!==-1;p=text.indexOf(group.before,p+group.before.length))positions.push(p);
   check(kind+":"+group.index+":exact-occurrences",eq(positions,group.positions_before_utf16)&&positions.length===group.count,{label:group.label,count:positions.length,positions});
   let after=text;
   for(const p of [...positions].reverse())after=after.slice(0,p)+group.after+after.slice(p+group.before.length);
   check(kind+":"+group.index+":post-pin",match(after,group.after_pin),group.after_pin);
   const delta=group.after.length-group.before.length,afterPositions=positions.map((p,i)=>p+i*delta);
   check(kind+":"+group.index+":post-positions",eq(afterPositions,group.positions_after_utf16)&&afterPositions.every(p=>after.slice(p,p+group.after.length)===group.after),afterPositions);
   records.push({index:group.index,label:group.label,count:group.count,before:group.before_pin,after:group.after_pin,positions,after_positions:afterPositions});
   text=after;
  }
  check(kind+":complete-forward",text===cur,{groups:d.groups.length,regions:d.groups.reduce((n,g)=>n+g.count,0),pin:d.current});
  let inverse=cur;
  for(const group of [...d.groups].reverse()){
   check(kind+":"+group.index+":reverse-input",match(inverse,group.after_pin),group.after_pin);
   for(const p of [...group.positions_after_utf16].reverse()){
    check(kind+":"+group.index+":reverse-region:"+p,inverse.slice(p,p+group.after.length)===group.after,{position:p,new_length:group.after.length});
    inverse=inverse.slice(0,p)+group.before+inverse.slice(p+group.after.length);
   }
   check(kind+":"+group.index+":reverse-output",match(inverse,group.before_pin),group.before_pin);
  }
  check(kind+":complete-inverse",inverse===old,d.old);
  transformed.push({kind,old:d.old,current:d.current,groups:records,full_forward:true,full_reverse:true});
 }
 for(const [kind,d]of Object.entries(inv.json)){
  const oldText=await read(d.old.git_blob),newText=await read(d.current.git_blob),old=JSON.parse(oldText),cur=JSON.parse(newText);
  check(kind+":json-before-pin",match(oldText,d.old),d.old);check(kind+":json-after-pin",match(newText,d.current),d.current);
  let forward=JSON.parse(oldText),reverse=JSON.parse(newText);
  const keys=d.changes.map(c=>c.pointer.slice(1));
  check(kind+":root-pointer-partition",keys.length===d.groups&&new Set(keys).size===keys.length&&d.changes.every(c=>/^\/[^/]+$/.test(c.pointer)),keys);
  for(const c of d.changes){
   const k=c.pointer.slice(1);
   check(kind+":json:"+k+":before",Object.hasOwn(old,k)===c.old_present&&eq(old[k],c.before),{present:c.old_present});
   check(kind+":json:"+k+":after",Object.hasOwn(cur,k)===c.new_present&&eq(cur[k],c.after),{present:c.new_present});
   if(c.new_present)forward[k]=c.after;else delete forward[k];
   if(c.old_present)reverse[k]=c.before;else delete reverse[k];
  }
  check(kind+":json-complete-forward",eq(forward,cur),{groups:d.groups});
  check(kind+":json-complete-inverse",eq(reverse,old),{groups:d.groups});
  const format=o=>JSON.stringify(o,null,2)+"\n";
  check(kind+":json-full-text-forward",format(forward)===newText,d.current);
  check(kind+":json-full-text-inverse",format(reverse)===oldText,d.old);
 }
 store(N+"checks",checks);
 const evidence={schema:"e8-four-edge-crop624-independent-exact-inverse-review-v1",subject:load(N+"subject"),text:transformed,json:Object.fromEntries(Object.entries(inv.json).map(([k,d])=>[k,{old:d.old,current:d.current,root_groups:d.groups,full_forward:true,full_inverse:true}])),checks:checks.length};
 store(N+"inverse_reproduction",evidence);return evidence;
}

async function verifyAPI(){
 const checks=load(N+"checks")||[];
 function check(name,ok,detail){if(!ok)throw Error("Independent check failed: "+name);checks.push({check:name,result:"PASS",detail});}
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),match=(t,p)=>eq(G.textPin(t),p);
 const inv=load(N+"inverse"),api=load(N+"api"),declarations=[];
 for(const role of api.complete_declarations){
  const text=await read(role.source.git_blob);check("API:"+role.role+":source",match(text,role.source),role.source);
  const scanned=[...text.matchAll(/^([ \t]*)def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[2],indent:m[1].length,start:m.index}));
  check("API:"+role.role+":complete-function-enumeration",scanned.length===role.declarations.length&&scanned.every((m,i)=>m.name===role.declarations[i].name&&m.indent===role.declarations[i].indent&&m.start===role.declarations[i].start_utf16),{count:scanned.length});
  for(const d of role.declarations){
   check("API:"+role.role+":"+d.name+":"+d.start_utf16,text.slice(d.start_utf16,d.end_utf16)===d.text&&match(d.text,d.pin),{start:d.start_utf16,end:d.end_utf16,pin:d.pin});
   check("API:"+role.role+":"+d.name+":header",text.slice(d.start_utf16,d.header_end_utf16)===d.header,{header:d.header});
  }
  if(role.entrypoint){const e=role.entrypoint;check("API:"+role.role+":entrypoint",text.slice(e.start_utf16,e.end_utf16)===e.text&&match(e.text,e.pin),e.pin);}
  declarations.push({role:role.role,source:role.source,functions:role.declarations.length,complete:true});
 }
 const oldWrapper=await read(inv.wrapper.old.git_blob),newWrapper=await read(inv.wrapper.current.git_blob);
 const topOld=[...oldWrapper.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],topNew=[...newWrapper.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
 check("wrapper:top-level-functions-complete",topOld.length===31&&topNew.length===31&&api.wrapper_comparison.length===31,{old:topOld.length,current:topNew.length});
 const changed=[];
 for(let i=0;i<api.wrapper_comparison.length;i++){
  const d=api.wrapper_comparison[i],old=oldWrapper.slice(d.old_start,d.old_end),cur=newWrapper.slice(d.new_start,d.new_end);
  check("wrapper:function:"+d.name+":exact-regions",topOld[i].index===d.old_start&&topNew[i].index===d.new_start&&topOld[i][1]===d.name&&topNew[i][1]===d.name&&match(old,d.old_pin)&&match(cur,d.new_pin),{old:d.old_pin,current:d.new_pin});
  check("wrapper:function:"+d.name+":change-classification",(old===cur)===d.unchanged,{unchanged:d.unchanged});
  const oh=old.slice(0,old.indexOf("\n")),nh=cur.slice(0,cur.indexOf("\n"));check("wrapper:function:"+d.name+":signature",oh===nh,{signature:nh});
  if(!d.unchanged)changed.push(d.name);
 }
 check("wrapper:exact-changed-set",eq(changed,["common","result_contract","exact_native_bundle","intake_plan","actual_intake","intake","pack"]),changed);
 const wf=await read(inv.workflow.current.git_blob);
 for(const b of api.workflow_python_blocks)check("workflow:python-block:"+b.index,wf.slice(b.start_utf16,b.end_utf16)===b.text&&match(b.text,b.pin),{start:b.start_utf16,end:b.end_utf16,pin:b.pin});
 const adapter=api.source_api_semantics.approval_schema_adapter;
 check("API:exact-acceptance-adapter",eq(adapter,inv.wrapper.groups.find(g=>g.label==="root exact FourEdge acceptance schema adapter")),adapter.label);
 store(N+"checks",checks);
 const result={schema:"e8-four-edge-crop624-independent-complete-api-review-v1",subject:load(N+"subject"),complete_declarations:declarations,changed_wrapper_functions:changed,checks:checks.length};
 store(N+"api_reproduction",result);return result;
}

async function verifyMetadata(){
 const checks=load(N+"checks")||[];
 function check(name,ok,detail){if(!ok)throw Error("Independent check failed: "+name);checks.push({check:name,result:"PASS",detail});}
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const map=load(N+"map"),master=load(N+"master"),plan=load(N+"plan"),op=load(N+"original_plan"),gate=load(N+"gate_manifest"),pub=load(N+"publication"),approval=load(N+"approval"),target=load(N+"target"),outer=load(N+"outer"),scope=load(N+"scope"),ctx=load(N+"original_context"),parts=load(N+"parts"),directory=load(N+"directory");
 const name="P196.NeutralNineCap.EightBulkFourEdgeLocalCycles",a=plan.transport_artifact;
 const prefix=load(N+"packet").original_subtree.path+"/original_output/history/"+a.native_run_id+"/";
 const fileMap=Object.fromEntries(pub.files.map(f=>[f.path,f]));
 check("original:publication-complete-file-count",pub.files.length===2000&&Object.keys(fileMap).length===2000,{count:pub.files.length});
 check("original:transport-whole-dictionary",eq(a,load(N+"transport")),G.textPin(await read("6ef902988d5c68b75a4e1aa1e6aa591cf9ff35ed")));
 check("original:failed-master",master.status==="failed"&&a.master_status==="failed"&&outer.expected_result.parent_master_status==="failed",{status:master.status});
 check("original:accepted-prefix",eq(master.completed_targets,[name])&&eq(a.accepted_target_order,[name])&&eq(Object.keys(a.accepted_targets),[name]),{completed:master.completed_targets});
 check("original:started-prefix",eq(Object.keys(master.targets),op.target_order.slice(0,2)),Object.keys(master.targets));
 check("original:failed-left-and-four-unreached",master.targets[op.target_order[1]].status==="failed"&&eq(master.blocked_targets,op.target_order.slice(2))&&eq(outer.expected_result.excluded_target_order,op.target_order.slice(1)),outer.expected_result.excluded_target_order);
 check("original:six-target-31-endpoint-plan",op.target_order.length===6&&Object.keys(op.modules).length===6&&op.target_order.reduce((n,k)=>n+op.modules[k].endpoints.length,0)===31&&eq(op.target_counts,master.proposed_target_counts),op.target_counts);
 check("original:all-source-bindings",eq(master.new_source_bindings,op.modules),{count:Object.keys(op.modules).length});
 check("original:source-context",master.source_commit===outer.source.commit&&master.source_tree===outer.source.tree&&a.source_commit===outer.source.commit&&a.source_tree===outer.source.tree&&eq(master.native_context,ctx),{commit:outer.source.commit,tree:outer.source.tree,remote_local_source_queries:0});
 for(const [filename,sha]of Object.entries({"execution.json":"6a35133f7be29f431da02ae3299835bdf2e6a44e","source_pins.json":"63605571f592b7c6ff710d9fe85d9a53d44747d2","native_context.json":"0d2f250d90c3c47dad80bc5fc0c60d9896a1d34e","target-0.json":"720cb4c88e66268ea668a35a44986dd5d6c0a8aa","target-1.json":"f5be10e46bbdeccf101834a816d4a410fe8a35c0","accepted_input_modules.json":"7381d875a11e393d1f8d9784acedc30916167d6c","accepted_input_intake_receipt.json":"465929d999faebe01931b4ca1d3a54c60d921a82","accepted_input_source_pins.json":"e8eb5bd406704b32bcbdd7e6d86b4d3a2c20f5d7"})){
  const pin=G.textPin(await read(sha)),f=fileMap[prefix+filename];
  check("original:exact-gate-and-publication:"+filename,gate[filename]===pin.sha256&&f?.git_blob_sha===pin.git_blob&&f.sha256===pin.sha256&&f.bytes===pin.bytes,pin);
 }
 check("original:gate-cardinality",Object.keys(gate).length===a.gate_manifest_entries&&Object.keys(gate).length===1829,{count:Object.keys(gate).length});
 check("input:exact-Crop623",eq(master.native_input_contract,outer.accepted_parent)&&eq(op.native_input,outer.accepted_parent)&&master.reused_source_object_pairs===623&&Object.keys(map).length===623,{contract:outer.accepted_parent});
 check("input:original-parent-record-key-set",eq(Object.keys(map).sort(),Object.keys(master.verified_import_bindings).sort()),{count:623});
 const mapChecks=[];
 for(const [module,record]of Object.entries(map)){
  check("input:complete-record:"+module,eq(record,master.verified_import_bindings[module]),{source_sha256:record.source_sha256,object_sha256:record.object_sha256,record_pin:G.textPin(JSON.stringify(record))});
  for(const k of ["source","object"]){
   const rel=record[k],wanted=record[k+"_sha256"],f=fileMap[prefix+"payload/"+rel];
   check("input:published-"+k+":"+module,gate["payload/"+rel]===wanted&&f?.sha256===wanted,{path:prefix+"payload/"+rel,pin:f&&{git_blob:f.git_blob_sha,sha256:f.sha256,bytes:f.bytes},opaque_body_read:false});
  }
  check("input:import-closure:"+module,record.imports.every(d=>!d.startsWith("P196.")||Object.hasOwn(map,d)),{imports:record.imports});
  mapChecks.push({module,source_sha256:record.source_sha256,object_sha256:record.object_sha256,complete_record_equal:true});
 }
 const required=new Set();
 function visit(module){if(!module.startsWith("P196.")||required.has(module))return;check("dependency:exists:"+module,Object.hasOwn(map,module),{module});required.add(module);for(const d of map[module].imports)visit(d);}
 for(const d of op.modules[name].imports)visit(d);
 check("dependency:FourEdge-exact-100",required.size===100&&op.scope.per_source_dependency_counts[name]===100,{count:required.size,names:[...required].sort()});
 check("dependency:original-six-union-101-retained",op.boundary_six_crop623_staging.accepted_dependency_names.length===101&&op.boundary_six_crop623_staging.accepted_dependency_names.every(n=>Object.hasOwn(map,n)),{count:101});
 check("target:exact-complete-receipt",eq(master.targets[name],target)&&target.status==="passed"&&target.stage==="complete"&&eq(target.endpoints,approval.endpoints)&&eq(target.endpoints,op.modules[name].endpoints),{module:name,endpoints:target.endpoints});
 check("target:exact-triple",a.accepted_targets[name].source_sha256===approval.source.sha256&&a.accepted_targets[name].object_sha256===approval.object.sha256&&a.accepted_targets[name].receipt_sha256===approval.target_receipt.sha256&&target.source_sha256===approval.source.sha256&&target.object_sha256===approval.object.sha256,{source:approval.source,object:approval.object,receipt:approval.target_receipt});
 for(const [k,suffix]of [["source","sources/"+name.replaceAll(".","/")+".lean"],["object","lib/"+name.replaceAll(".","/")+".olean"]]){
  const pin=approval[k],f=fileMap[prefix+"payload/"+suffix];
  check("target:published-"+k,!!f&&f.git_blob_sha===pin.git_blob&&f.sha256===pin.sha256&&f.bytes===pin.bytes&&gate["payload/"+suffix]===pin.sha256,{pin,opaque_body_read:false});
 }
 for(const stage of ["build","replay","endpoint_audit"]){
  const s=target[stage];check("target:accepted-"+stage,s.exit_code===0&&s.status==="passed"&&s.wall_timeout===false,{exit:s.exit_code,log_sha256:s.log_sha256,cpu_limit:s.cpu_limit_seconds,wall_limit:s.wall_limit_seconds});
 }
 check("target:standard-axioms-and-same-object",target.strict_object_and_replayed_object_identical===true&&target.source_unchanged===true&&target.object_unchanged===true&&Object.values(target.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&eq(target.axioms,target.build_axioms),{axioms:target.axioms});
 check("approval:exact-current-schema",approval.schema==="e8-boundary03-four-edge-actual-native-acceptance-v1"&&approval.status==="ACCEPTED_EXACT_FIRST_MODULE_ONLY"&&approval.repository==="taco-jpg/p196-algorithm"&&approval.module===name&&approval.new_accepted_modules===1&&approval.new_accepted_endpoints===2,{schema:approval.schema,status:approval.status});
 check("approval:fixed-producer",approval.producer.commit==="adf6d1103ca156ef5c6b2357f3146e17ac026d87"&&approval.producer.run_id===52156462208&&approval.producer.job_id===161279167155&&approval.producer.attempt===1&&approval.producer.conclusion==="failure",approval.producer);
 check("approval:fixed-accepted-input",approval.accepted_input.name==="Crop623"&&approval.accepted_input.pairs===623&&approval.accepted_input.map.sha256===outer.accepted_parent.modules_sha256&&approval.accepted_input.all_records_and_actual_restored_source_object_hashes_verified===true&&approval.accepted_input.compiled_existing_pairs===false&&approval.accepted_input.replayed_existing_pairs===false,approval.accepted_input);
 check("approval:three-successful-proof-gates",["compiler_sha256","checker_sha256","checker_commit"].every(k=>approval.proof[k]===plan.runtime[k]&&master[k]===plan.runtime[k]&&op.runtime[k]===plan.runtime[k])&&eq(approval.proof.exit_codes,[0,0,0])&&approval.proof.same_object===true&&approval.proof.standard_axioms_only===true,{runtime:plan.runtime,exit_codes:approval.proof.exit_codes});
 check("input:parent-forest-exact",eq(load(N+"parent_receipt").ancestry,JSON.parse((await read("3e6220993fb67bd9af2a396f2a8e2dbb5f01fe4a")).match(/^PARENT_ANCESTRY = (.*)$/m)[1]))&&load(N+"parent_receipt").ancestry.root_input.pairs===622&&load(N+"parent_receipt").ancestry.serial_native_edges===1,{ancestry:load(N+"parent_receipt").ancestry});
 check("output:scope-and-future-null",outer.expected_result.pairs===624&&outer.expected_result.accepted_target_count===1&&outer.expected_result.reused_existing_pair_count===623&&eq(outer.expected_result.unaccepted_objects,{})&&Object.values(scope.actual_output).every(x=>x===null),scope.actual_output);
 const observation=directory.historical_first_collector_directory_observation;
 check("archive:full-original-directory-exact",eq(observation,pub.archive_directories.find(x=>x.artifact_id===17995018342)),{artifact_id:17995018342,entries:observation.members.length});
 const paths=new Set();let expanded=0,max=0;
 for(let i=0;i<observation.members.length;i++){
  const e=observation.members[i],path=e.name,canon=path.endsWith("/")?path.slice(0,-1):path;
  check("archive:directory-entry:"+i,!paths.has(path)&&canon.length>0&&!canon.startsWith("/")&&!/[\\\x00]/.test(path)&&canon.split("/").every(x=>x!==""&&x!=="."&&x!=="..")&&Number.isInteger(e.bytes)&&e.bytes>=0&&Number.isInteger(e.compressed_bytes)&&e.compressed_bytes>=0&&(e.directory?e.bytes===0&&(parseInt(e.original_zip_mode.slice(2),8)&61440)===16384:e.bytes<=67108864&&(parseInt(e.original_zip_mode.slice(2),8)&61440)===32768),e);
  paths.add(path);expanded+=e.bytes;if(!e.directory)max=Math.max(max,e.bytes);
 }
 check("archive:unchanged-exact-limits",observation.member_count===1967&&paths.size===1967&&expanded===297670069&&max===39635184&&paths.size<=10000&&expanded<=536870912&&max<=67108864,{entries:paths.size,expanded,max});
 const selected=observation.members.filter(x=>x.name==="result_packet/native_result.zip");
 check("archive:single-fixed-selected-member",selected.length===1&&selected[0].bytes===a.bytes&&selected[0].crc32===915102304&&selected[0].compressed_bytes===27125327&&directory.selected_member.sha256===a.sha256,{selected:directory.selected_member});
 check("archive:parts-header",parts.artifact_id===17995018342&&parts.archive_bytes===113054732&&parts.archive_sha256===observation.archive_sha256&&parts.recompression===false&&parts.parts.length===27,{count:27,archive_bytes:parts.archive_bytes,sha256:parts.archive_sha256});
 for(let i=0;i<parts.parts.length;i++){
  const p=parts.parts[i],f=fileMap[p.path];
  check("archive:part-binding:"+i,p.offset===i*4194304&&p.bytes===Math.min(4194304,parts.archive_bytes-p.offset)&&f?.git_blob_sha===p.git_blob_sha&&f.sha256===p.sha256&&f.bytes===p.bytes,{index:i,pin:{git_blob:p.git_blob_sha,sha256:p.sha256,bytes:p.bytes},opaque_body_read:false});
 }
 check("archive:original-inner-object-retained",fileMap[directory.selected_member.published_path]?.git_blob_sha===directory.selected_member.git_blob&&a.sha256===directory.selected_member.sha256,{pin:directory.selected_member.git_blob,opaque_body_read:false});
 store(N+"checks",checks);
 const out={schema:"e8-four-edge-crop624-independent-original-metadata-review-v1",subject:load(N+"subject"),input_contract:outer.accepted_parent,complete_parent_records:mapChecks,required_FourEdge_dependencies:[...required].sort(),original_cohort:op.target_order,accepted_order:[name],excluded_order:op.target_order.slice(1),original_master_status:master.status,source:outer.source,selected:scope.selected,archive:{entries:paths.size,expanded,max,parts:27,whole_bytes:parts.archive_bytes,whole_sha256:parts.archive_sha256,selected_member:directory.selected_member},future:scope.actual_output,checks:checks.length,actions:{original_acquisition:0,opaque_body_reads:0,runtime:0,ref_mutation:0}};
 store(N+"semantic_reproduction",out);return out;
}

async function verifyGuards(){
 const checks=load(N+"checks")||[];
 function check(name,ok,detail){if(!ok)throw Error("Independent check failed: "+name);checks.push({check:name,result:"PASS",detail});}
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),p=load(N+"outer"),plan=load(N+"plan"),oldPlan=JSON.parse(await read(load(N+"inverse").json.result_plan.old.git_blob)),w=await read(load(N+"packet").current_wrapper.git_blob),wf=await read(load(N+"packet").current_workflow.git_blob),api=load(N+"api"),co=load(N+"checkout"),s=load(N+"subject");
 function literal(name){
  const m=w.match(new RegExp("^"+name+" = (.+)$","m"));if(!m)throw Error("Missing fixed constant "+name);
  const json=m[1].replace(/"(?:\\.|[^"\\])*"|\b(?:True|False|None)\b/g,x=>({True:"true",False:"false",None:"null"}[x]||x));return JSON.parse(json);
 }
 const constants={};for(const name of ["REPO","BRANCH","WORKFLOW","SCHEMA","BASE","BASE_TREE","SOURCE","SOURCE_TREE","SOURCE_PLAN_PATH","SOURCE_PLAN_SHA","SOURCE_PLAN_BYTES","BUNDLE_SHA","BUNDLE_BYTES","NATIVE_GATE","PARENT_INTAKE","PARENT_INTAKE_PATH","RESULT_INTAKE","RESULT_INTAKE_PATH","CURRENT_RESULT_INTAKE","CURRENT_RESULT_INTAKE_PATH","INPUT_TRANSPORT","OUTPUT_TRANSPORT","ORIGINAL_RESULT_FILE","LIMITS","PARENT","BASE_ZIP","DELTA_ZIP","DELTA_ARCHIVE_PATH","BASE_MANIFEST","DELTA_MANIFEST","HELPERS","ARTIFACTS","SOURCE_BINDING","ORIGINAL_INTAKE","RESULT_CONTROL","RESULT_PLAN_CONTROL","TARGET_COUNTS","EXPECTED_RESULT","RESULT_ARTIFACT","APPROVALS","TARGET_ORDER","ACCEPTED_TARGET_ORDER","PARENT_ANCESTRY"])constants[name]=literal(name);
 for(const [field,name]of Object.entries({schema:"SCHEMA",repository:"REPO",branch:"BRANCH",workflow_path:"WORKFLOW",helpers:"HELPERS",source:"SOURCE_BINDING",original_intake:"ORIGINAL_INTAKE",accepted_parent:"PARENT",approvals:"APPROVALS",limits:"LIMITS",expected_result:"EXPECTED_RESULT"}))
  check("guard:fixed-outer:"+field,eq(p[field],constants[name]),{constant:name});
 check("guard:outer-key-set",eq(Object.keys(p).sort(),["schema","binding_status","repository","branch","workflow_path","runner","helpers","artifacts","source","original_intake","result_intake","accepted_parent","expected_result","approvals","limits"].sort())&&p.binding_status==="FROZEN_READY",{keys:Object.keys(p)});
 check("guard:fixed-result-control",eq(Object.fromEntries(Object.entries(p.result_intake).filter(([k])=>k!=="plan")),constants.RESULT_CONTROL),constants.RESULT_CONTROL);
 check("guard:fixed-result-plan-control",eq(Object.fromEntries(Object.entries(plan).filter(([k])=>!["status","transport_artifact"].includes(k))),constants.RESULT_PLAN_CONTROL),constants.RESULT_PLAN_CONTROL);
 check("guard:exact-original-target-order",eq(constants.TARGET_ORDER,load(N+"original_plan").target_order)&&eq(constants.TARGET_COUNTS,load(N+"original_plan").target_counts)&&eq(constants.ACCEPTED_TARGET_ORDER,plan.transport_artifact.accepted_target_order),{counts:constants.TARGET_COUNTS});
 check("guard:fixed-result-artifact",eq(p.artifacts.original_result,constants.RESULT_ARTIFACT)&&eq(constants.ORIGINAL_RESULT_FILE,p.artifacts.original_result.file),constants.ORIGINAL_RESULT_FILE);
 for(const key of ["base","delta"])check("guard:fixed-parent-artifact:"+key,eq(p.artifacts[key],constants.ARTIFACTS[key]),p.artifacts[key]);
 check("guard:source-control-context",constants.SOURCE===p.source.commit&&constants.SOURCE_TREE===p.source.tree&&constants.SOURCE_PLAN_PATH===p.source.proof_plan_path&&constants.SOURCE_PLAN_SHA===p.source.proof_plan_sha256&&constants.SOURCE_PLAN_BYTES===p.source.proof_plan_bytes&&constants.BUNDLE_SHA===p.source.bundle.sha256&&constants.BUNDLE_BYTES===p.source.bundle.bytes,p.source);
 check("guard:historical-current-role-separation",constants.RESULT_INTAKE===load(N+"packet").mandatory_adjacent_historical_intake.sha256&&constants.PARENT_INTAKE===constants.RESULT_INTAKE&&constants.CURRENT_RESULT_INTAKE===load(N+"packet").current_intake.sha256&&constants.CURRENT_RESULT_INTAKE!==constants.RESULT_INTAKE&&plan.intake_sha256===constants.CURRENT_RESULT_INTAKE&&load(N+"original_plan").required_result_intake.sha256===constants.RESULT_INTAKE,{original:constants.RESULT_INTAKE,current:constants.CURRENT_RESULT_INTAKE});
 check("guard:unchanged-runtime-storage-and-proof-ceilings",eq(plan.runtime,oldPlan.runtime)&&eq(plan.limits,oldPlan.limits)&&eq(plan.storage,oldPlan.storage)&&eq(p.limits,JSON.parse(await read(load(N+"inverse").json.outer.old.git_blob)).limits),{runtime:plan.runtime,limits:p.limits,storage:plan.storage});
 const descriptors=[];
 function walk(v,path){if(!v||typeof v!=="object")return;if(!Array.isArray(v)&&Object.hasOwn(v,"path")&&Object.hasOwn(v,"sha256")&&Object.hasOwn(v,"bytes"))descriptors.push({pointer:path,value:v});if(!Array.isArray(v))for(const[k,x]of Object.entries(v))walk(x,path+"/"+k);}
 walk(p,"");
 const strict=descriptors.filter(d=>eq(Object.keys(d.value).sort(),["bytes","path","sha256"]));
 check("guard:complete-runtime-descriptor-population",strict.length===17&&descriptors.length===18&&eq(strict.map(d=>d.pointer).sort(),co.runtime_descriptors.map(d=>d.pointer).sort()),{strict:strict.length,exact_generated_four_key:descriptors.filter(d=>d.value.git_blob).map(d=>d.pointer)});
 const leaves=new Map(load(N+"tree_reproduction").checkout.map(x=>[x.path,x]));
 for(const d of strict){
  const v=d.value,b=co.runtime_descriptors.find(x=>x.pointer===d.pointer),leaf=leaves.get(v.path);
  check("guard:strict-descriptor:"+d.pointer,Number.isInteger(v.bytes)&&v.bytes>=0&&/^[0-9a-f]{64}$/.test(v.sha256)&&/^[A-Za-z0-9_.\/-]+$/.test(v.path)&&v.path.split("/").every(x=>x!==""&&x!=="."&&x!=="..")&&eq(v,Object.fromEntries(Object.entries(b).filter(([k])=>k!=="pointer")))&&!!leaf&&leaf.bytes===v.bytes,{descriptor:v,leaf:leaf&&{sha:leaf.sha,bytes:leaf.bytes}});
  if(d.pointer!=="/source/bundle")check("guard:ordinary-descriptor-body:"+d.pointer,G.textPin(await read(leaf.sha)).sha256===v.sha256,{git_blob:leaf.sha,sha256:v.sha256,bytes:v.bytes});
  else check("guard:opaque-source-bundle-metadata-only",load(N+"publication").files.some(f=>f.path===v.path&&f.git_blob_sha===leaf.sha&&f.sha256===v.sha256&&f.bytes===v.bytes),{path:v.path,sha:leaf.sha,bytes:v.bytes,opaque_body_read:false});
 }
 check("guard:external-current-controller-leaf",leaves.has(p.result_intake.controller_path)&&leaves.get(p.result_intake.controller_path).sha===load(N+"packet").current_intake.git_blob&&leaves.get(p.result_intake.controller_path).bytes===p.result_intake.controller_bytes,{path:p.result_intake.controller_path});
 const generated=descriptors.find(d=>d.pointer==="/artifacts/original_result/file");
 check("guard:generated-exact-four-key-result",eq(Object.keys(generated.value).sort(),["bytes","git_blob","path","sha256"])&&!leaves.has(generated.value.path)&&co.generated_not_sparse_selected.includes(generated.value.path)&&w.includes('result["file"] == ORIGINAL_RESULT_FILE'),generated);
 check("guard:both-generated-archives-excluded-from-checkout",co.generated_not_sparse_selected.length===2&&co.generated_not_sparse_selected.every(p=>!leaves.has(p))&&co.generated_not_sparse_selected.includes(constants.DELTA_ARCHIVE_PATH),co.generated_not_sparse_selected);
 const helpers=api.complete_declarations.find(x=>x.role==="unchanged_selected_intake").declarations,fn=name=>helpers.find(x=>x.name===name).text;
 const profile=await read(load(N+"packet").current_intake.git_blob);
 for(const [label,digest]of [["plan",p.accepted_parent.source_plan_sha256],["map",p.accepted_parent.modules_sha256],["receipt",p.accepted_parent.intake_receipt_sha256]])
  check("guard:unchanged-df79-exact-Crop-profile:"+label,profile.includes(digest),{digest});
 check("guard:reuse-origin-snapshot-before-validation",fn("_recover_original_parent_context").indexOf("before = helper.tree_snapshot(root)")<fn("_recover_original_parent_context").indexOf("result = parent_recovered(root, old_plan, util, depth)")&&fn("_recover_original_parent_context").includes('old_plan["intake_sha256"] != HISTORICAL_AFTER622_SHA'),{function:"_recover_original_parent_context"});
 check("guard:reuse-full-clone-and-result-binding",fn("_cloned_parent_context").includes('json.dumps(expected_snapshot, sort_keys=True) == context["snapshot_json"]')&&fn("_cloned_parent_context").includes('_parent_result_identity(restored) == context["result_identity"]')&&fn("_cloned_parent_context").includes('_parent_result_or_recover(root, old_plan, util, depth, validated) is result'),{function:"_cloned_parent_context",relocated:["payload","receipt_path"]});
 check("guard:unknown-profile-full-recovery",fn("_recover_original_parent_context").includes('return parent_recovered(directory, old_plan, util, depth), None')&&fn("_parent_result_or_recover").includes('if validated_parent is None:\n        return parent_recovered(directory, old_plan, util, depth)'),{no_exported_cache:true});
 check("guard:failed-master-supported-exact-completed-prefix",fn("batch_context").includes('master["status"] in ("passed", "failed")')&&fn("bind_recursive").includes('assert master["completed_targets"] == accepted_order')&&fn("bind_recursive").includes('assert [name for name in started if master["targets"][name]["status"] == "passed"] == accepted_order')&&fn("bind_recursive").includes('if master["status"] == "passed":\n        assert accepted_order == order and started == order'),{function:"bind_recursive"});
 check("guard:unchanged-public-full-recovery",fn("recovered").includes("verify_result")&&!fn("recovered").includes("validated_parent="),{function:"recovered"});
 const wfExpected={timeout:"timeout-minutes: 140",permission:"permissions:\n  contents: read\n  actions: read",exclusive:"cancel-in-progress: false",first_attempt:"assert os.environ['GITHUB_RUN_ATTEMPT']=='1'",event:"assert os.environ['GITHUB_EVENT_NAME']=='push'",integrity:"assert head==os.environ['GITHUB_SHA']",no_creds:"persist-credentials: false",no_optimization:"PYTHONOPTIMIZE: '0'",plan_pin:"PREFIX_PLAN_SHA256: '"+G.textPin(await read(load(N+"packet").current_outer_plan.git_blob)).sha256+"'"};
 for(const [key,value]of Object.entries(wfExpected))check("workflow:preserved-guard:"+key,wf.includes(value),{literal:value});
 const assembler=await read(load(N+"packet").current_result_assembler.git_blob);
 check("archive:bounded-reconstruction-retains-whole-before-selection",assembler.indexOf("partial.replace(archive)")<assembler.indexOf("with zipfile.ZipFile(archive)")&&assembler.includes("record(receipt,rec)\n        with zipfile.ZipFile(archive)")&&assembler.includes("observed==observation['members']"),{whole_original_preserved_before_member_read:true});
 check("archive:unchanged-read-resource-limits",assembler.includes("MEMBER_CAP=64*1024**2")&&assembler.includes("EXPANDED_CAP=512*1024**2")&&assembler.includes("ENTRY_CAP=10000")&&assembler.includes("resource.setrlimit(resource.RLIMIT_CPU,(90,90))")&&assembler.includes("resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))")&&assembler.includes("inner_archive_expanded=False"),{cpu_seconds:90,address_space_bytes:536870912,inner_expansion:false});
 check("workflow:phase-order",wf.indexOf("id: reconstruct")<wf.indexOf("id: restore")&&wf.indexOf("id: restore")<wf.indexOf("id: intake")&&wf.indexOf("id: intake")<wf.indexOf("id: pack"),{phases:["reconstruct","restore","intake","pack"]});
 check("workflow:always-preserve-and-require-complete",wf.includes("if: always()")&&wf.includes('test "$RECONSTRUCT_OUTCOME" = success')&&wf.includes('test "$RESTORE_OUTCOME" = success')&&wf.includes('test "$INTAKE_OUTCOME" = success')&&wf.includes('test "$PACK_OUTCOME" = success')&&wf.includes('test "$ARCHIVE_OUTCOME" = success')&&wf.includes('test "$RECEIPT_OUTCOME" = success'),{all_six_success_conditions:true});
 check("scope:no-actual-output-inferred",Object.values(load(N+"scope").actual_output).every(x=>x===null)&&load(N+"custody").status==="AUTHOR_FULL_CLOSED_PENDING_INDEPENDENT_REVIEW_UNACTIVATED",{future:load(N+"scope").actual_output});
 store(N+"checks",checks);const out={schema:"e8-four-edge-crop624-independent-runtime-contract-review-v1",subject:s,constants,strict_descriptors:strict,generated_descriptors:descriptors.filter(d=>d.value.git_blob),methods:"Static complete source and metadata review; no Python or workflow execution.",checks:checks.length};store(N+"guard_reproduction",out);return out;
}

async function verifyWholeTree(){
 const checks=load(N+"checks")||[];
 function check(name,ok,detail){if(!ok)throw Error("Independent check failed: "+name);checks.push({check:name,result:"PASS",detail});}
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const subject=load(N+"subject"),whole=load(N+"whole"),co=load(N+"checkout"),packet=load(N+"packet");
 const candidate=load(N+"COMMIT_"+subject.candidate),parent=load(N+"COMMIT_"+subject.parent),baseline=load(N+"COMMIT_"+load(N+"baseline").selected_execution.commit);
 check("candidate:commit-tree-and-sole-parent",candidate.tree.sha===subject.tree&&eq(candidate.parents.map(p=>p.sha),[subject.parent]),{commit:subject.candidate,tree:candidate.tree.sha,parents:candidate.parents.map(p=>p.sha)});
 check("parent:exact-root142",parent.tree.sha===subject.parent_tree,{commit:subject.parent,tree:parent.tree.sha});
 check("baseline:executed-commit-tree",baseline.tree.sha===load(N+"baseline").selected_execution.tree,{commit:baseline.sha,tree:baseline.tree.sha});
 const additions=[],nodes=[];
 async function diff(oldSha,newSha,path){
  if(oldSha===newSha)return;
  const old=oldSha?await readTree(oldSha):{entries:[]},cur=await readTree(newSha);
  const om=Object.fromEntries(old.entries.map(e=>[e.path,e])),nm=Object.fromEntries(cur.entries.map(e=>[e.path,e]));
  for(const [n,e]of Object.entries(om)){
   const f=nm[n];if(!f)throw Error("Unexpected deletion "+path+"/"+n);
   if(e.type!==f.type||e.mode!==f.mode)throw Error("Mode/type mutation "+path+"/"+n);
   if(e.type!=="tree"&&e.sha!==f.sha)throw Error("Unexpected overwrite "+path+"/"+n);
  }
  check("tree:preserved-parent-node:"+path,Object.keys(om).every(n=>Object.hasOwn(nm,n)),{old:oldSha,current:newSha,old_entries:old.entries.length,new_entries:cur.entries.length});
  nodes.push({path,before:oldSha,after:newSha,before_entries:old.entries,after_entries:cur.entries});
  for(const e of cur.entries){
   const prev=om[e.path],p=path?path+"/"+e.path:e.path;
   if(e.type==="tree"){if(!prev||prev.sha!==e.sha)await diff(prev?.sha||null,e.sha,p);}
   else if(!prev)additions.push({path:p,mode:e.mode,type:e.type,sha:e.sha,size:e.size});
  }
 }
 await diff(subject.parent_tree,subject.tree,"");
 const expected=[...packet.members,{path:packet.checkpoint+"/SOURCE_PACKET.json",...load(N+"packet_pin")}];
 check("tree:exact-new-file-count",additions.length===58&&expected.length===58,{additions:additions.length,expected:expected.length});
 check("tree:exact-addition-path-set",eq(additions.map(x=>x.path).sort(),expected.map(x=>x.path).sort()),{count:58});
 for(const e of expected){
  const a=additions.find(x=>x.path===e.path);
  check("tree:exact-new-file:"+e.path,a?.mode==="100644"&&a.type==="blob"&&a.sha===e.git_blob&&a.size===e.bytes,{pin:{git_blob:e.git_blob,sha256:e.sha256,bytes:e.bytes}});
 }
 check("tree:exact-14-complete-changed-nodes",nodes.length===14&&eq(nodes.map(n=>n.path).sort(),whole.nodes.map(n=>n.path).sort()),{count:nodes.length});
 for(const n of nodes){const a=whole.nodes.find(x=>x.path===n.path);check("tree:author-node-match:"+n.path,n.before===a.before_sha&&n.after===a.after_sha,{before:n.before,after:n.after});}
 const w=load(N+"body_"+packet.current_workflow.git_blob);
 const sparse=w.split("          sparse-checkout: |\n")[1]?.split("          sparse-checkout-cone-mode:")[0]?.trim().split("\n").map(l=>l.trim().replace(/^\//,""));
 check("checkout:literal-119-selector-set",sparse?.length===119&&new Set(sparse).size===119&&eq([...sparse].sort(),[...co.paths].sort())&&w.includes("sparse-checkout-cone-mode: false"),{count:sparse?.length});
 const checkout=[];
 for(const path of sparse){
  const r=await resolve(subject.tree,path),b=co.bindings[path],pin=b.pin||{git_blob:b.git_blob,bytes:b.bytes};
  check("checkout:actual-leaf:"+path,r.exists&&r.type==="blob"&&r.mode==="100644"&&r.sha===pin.git_blob&&r.size===pin.bytes,{pin,chain:r.chain});
  checkout.push({path,mode:r.mode,type:r.type,sha:r.sha,bytes:r.size,chain:r.chain});
 }
 const original=packet.original_subtree;
 for(const [label,tree]of [["parent",subject.parent_tree],["candidate",subject.tree]]){
  const r=await resolve(tree,original.path);
  check("original-subtree:"+label,r.exists&&r.type==="tree"&&r.sha===original.tree,{path:original.path,sha:r.sha,files:original.files,chain:r.chain});
 }
 const oldDir="research/ci/e8_core02_after_crop623_intake03_v1";
 const baselineFiles=[
  [oldDir+"/hosted_prefix_intake.py",load(N+"inverse").wrapper.old],
  [oldDir+"/plan.json",load(N+"inverse").json.outer.old],
  [".github/workflows/research-e8-core02-after-crop623-intake03.yml",load(N+"inverse").workflow.old],
  [oldDir+"/reassemble_core_original.py",load(N+"inverse").assembler.old],
  [oldDir+"/actual_result/source_pins.json",load(N+"inverse").json.result_plan.old],
  [oldDir+"/intake_after_scalar_moving622_reuse.py",packet.current_intake],
  [oldDir+"/intake_after_scalar_moving622_c458_history.py",packet.mandatory_adjacent_historical_intake],
  [oldDir+"/restore_crop623.py",packet.input_restore],
  [oldDir+"/intake_delta_content_transport_after622_v1.py",packet.output_transport]
 ];
 const baselineBindings=[];
 for(const [path,p]of baselineFiles){
  const r=await resolve(baseline.tree.sha,path);
  check("baseline:actual-executed-path:"+path,r.exists&&r.type==="blob"&&r.mode==="100644"&&r.sha===p.git_blob&&r.size===p.bytes,{pin:p,chain:r.chain});
  baselineBindings.push({path,pin:p,actual:r});
 }
 store(N+"checks",checks);
 const result={schema:"e8-four-edge-crop624-independent-fresh-whole-tree-review-v1",subject,candidate_metadata:candidate,parent_metadata:parent,baseline_metadata:baseline,additions,complete_changed_nodes:nodes,checkout,baseline_bindings:baselineBindings,original_subtree:original,overwrites:0,deletions:0,unlisted_changes:0,opaque_body_reads:0,checks:checks.length};
 store(N+"tree_reproduction",result);return result;
}
 return { verifyInverses, verifyAPI, verifyMetadata, verifyGuards, verifyWholeTree };
}
