function verifyReceivedSixCustody(I,H) {
 const checks=[];const C=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>JSON.stringify(x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(v=>JSON.parse(canon(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])));
 const eq=(a,b)=>canon(a)===canon(b),pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),compact=x=>x.replace(/\s+/g," ").trim();
 const {descriptor:d,base141:b,base144:g,caseData:ca,tree,texts,descriptorOrigin}=I;
 C("descriptor_verified",d.status==="VERIFIED");
 C("exact_context_counts",b.providers.length===141&&g.providers.length===144&&d.module_order.length===6);
 C("global_base141_rows_literal",JSON.stringify(g.providers.slice(0,141))===JSON.stringify(b.providers));
 C("actual_tree_not_truncated",tree.truncated===false);
 C("exact_receiver_case",eq(d.case_origin,I.caseOrigin));
 const treeMap=new Map(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const casePrefix=d.case_origin.path.slice(0,-"CASE.json".length);
 const members=d.carrier.members;
 for(const [key,r]of Object.entries(members)){
  const leaf=treeMap.get(r.path.slice(casePrefix.length));
  C("actual_git_leaf:"+key,leaf?.sha===r.git_blob&&leaf.size===r.bytes&&r.commit===d.carrier.commit);
  if(!key.endsWith("/object"))C("whole_received_text:"+key,typeof texts[key]==="string"&&eq(H(texts[key]),pin(r)));
 }
 const oldMap=new Map(b.providers.map(p=>[p.module,p]));
 C("old_object_context_literal",eq(d.expected_old_objects,Object.fromEntries(b.providers.map(p=>[p.module,pair(p.object)]))));
 const rows=[];let deps=0,internal=0,endpoints=0;
 for(let i=0;i<d.module_order.length;i++){
  const m=d.module_order[i],p=ca.providers.find(x=>x.module===m),dp=d.providers[m],ft=d.full_public_types[m];
  const get=role=>members[m+"/"+role],r=JSON.parse(texts[m+"/accepted_record"]);
  C("new_provider_absent:"+m,!oldMap.has(m));
  C("same_original_record:"+m,eq(r,d.accepted_records[i])&&eq(r,p.accepted_record));
  C("same_current_source:"+m,eq(pin(get("source")),pin(p.source))&&eq(pair(get("source")),dp.source)&&r.source_sha256===get("source").sha256);
  C("same_original_object:"+m,eq(pair(get("object")),r.object)&&eq(r.object,p.object)&&eq(r.object,dp.object));
  C("full_type_inventory_literal:"+m,eq(ft,p.full_type)&&eq(ft.endpoints,r.endpoints));
  const src=texts[m+"/source"],audit=texts[m+"/audit"];
  const imports=[...src.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(x=>x[1]);
  C("imports_literal:"+m,eq(imports,p.imports)&&eq(imports,dp.imports));
  C("accepted_kind:"+m,r.status==="STANDALONE_ACCEPTED_MODULE"&&r.trace===null&&r.canonical_replay_key===null&&!r.ledger_written);
  for(const name of ft.endpoints){
   const short=name.slice(m.length+1),signature=ft.raw_public_types[name];
   C("complete_lean_type:"+name,src.includes("theorem "+short+signature+":= by")&&audit.includes("example"+ft.raw_expanded_types[name]+":= by"));
   C("ordered_imported_caller:"+name,compact(audit).includes("exact "+name+" "+ft.argument_order[name].join(" ")));
   C("permitted_axioms:"+name,Array.isArray(r.observed_axioms[name])&&r.observed_axioms[name].every(a=>["Classical.choice","Quot.sound","propext"].includes(a)));
   endpoints++;
  }
  for(const dep of imports){
   const provider=oldMap.get(dep);
   C("dependency_previously_available:"+m+":"+dep,!!provider);
   if(provider)C("complete_dependency_pair:"+m+":"+dep,eq(p.direct_dependency_pins[dep],{source:pair(provider.source),object:pair(provider.object)}));
   deps++;if(rows.some(x=>x.module===dep))internal++;
  }
  for(const kind of ["compile","replay","audit"]){
   const rr=get(kind+"_receipt"),st=JSON.parse(texts[m+"/"+kind+"_receipt"]),receiptName=rr.original_member.split("/").pop().replace(/\.json$/, ""),mark=r.stage_receipts.find(x=>x.name===receiptName);
   C("original_stage_receipt:"+m+":"+kind,st.status==="PASS"&&st.returncode===0&&!st.timed_out&&!st.interrupted&&!st.warning_seen&&st.kind===kind&&st.module===m&&receiptName===String(p.original_target_index).padStart(2,"0")+"-"+kind&&mark?.sha256===rr.sha256);
   C("same_source_object_after:"+m+":"+kind,st.source_hashes_after[m]===get("source").sha256&&eq(st.object_hashes_after[m],r.object));
   if(kind!=="compile")C("same_object_before:"+m+":"+kind,eq(st.object_hashes_before[m],r.object));
   C("all_direct_object_bindings:"+m+":"+kind,eq(st.direct_dependency_bindings,Object.fromEntries(imports.map(dep=>[dep,p.direct_dependency_pins[dep].object]))));
  }
  const mo=Object.fromEntries(["accepted_record","audit","audit_receipt","compile_receipt","object","replay_receipt","source"].map(role=>[role,get(role)]));
  const sr=get("source");
  const row={module:m,imports:p.imports,source:{...pin(sr),original_source_authority:p.source_authority,received_commit:sr.commit,received_path:sr.path,received_git_blob:sr.git_blob},object:get("object"),trace:null,accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",acceptance:{accepted_record_origin:get("accepted_record"),descriptor_origin:descriptorOrigin,identity:{run_id:d.original.run_id,job_id:d.original.job_id,run_attempt:d.original.run_attempt,head:d.original.head},record:r,documentary_case_origin:d.case_origin},transport_status:"VERIFIED_ACTUAL_RECEIVED_GIT_MEMBERS",descriptor_origin:descriptorOrigin,member_origins:mo,restoration:"received_selected_history_six_original",source_file:"accepted-source-inputs/"+m.split(".").pop()+".lean.txt",original_target_index:p.original_target_index,accepted_proof_replay_allowed:false};
  rows.push(row);oldMap.set(m,row);
 }
 C("exact_six_endpoint_dependency_counts",rows.length===6&&endpoints===11&&deps===12&&internal===5);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196-selected-history-six-root-custody-v1",status:failed.length?"CUSTODY_REJECTED":"ROOT_CUSTODY_CONFIRMED",checks,passed:checks.length-failed.length,failed:failed.length,rows,counts:{received_providers:6,endpoints,direct_dependencies:deps,internal_dependencies:internal,original_context:141,append_context:147,separate_global_base:144,separate_global_append:150},accepted_proof_replays:0,native_invocations:0,original_archive_requests:0,binary_body_reads:0,qualification:"Metadata and complete ordinary received texts are checked here. Binary byte hashing is inherited from the previously reviewed executed receiver; actual immutable Git leaves are checked without reacquiring original binary bodies."};
}
module.exports={verifyReceivedSixCustody};
