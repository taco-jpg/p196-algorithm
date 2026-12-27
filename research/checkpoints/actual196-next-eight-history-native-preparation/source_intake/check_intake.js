function checkNextHistoryIntake(input,built,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const check=(id,pass)=>checks.push({id,pass:!!pass});
 const f=built.files,c=JSON.parse(f["CANDIDATES.json"]),u=JSON.parse(f["PROSPECTIVE_PROVIDER_UNION.json"]),g=JSON.parse(f["PROSPECTIVE_CLOSURE.json"]),types=JSON.parse(f["FULL_TYPE_INVENTORY.json"]);
 check("fixed8_full11_stages24",c.source_module_count===8&&c.full_endpoint_count===11&&c.new_native_stages===24);
 check("literal114_union",f["PROSPECTIVE_PROVIDER_UNION.json"]===input.intake["PROSPECTIVE_PROVIDER_UNION.json"].text);
 check("ordered122_DAG",g.project_order.length===122&&new Set(g.project_order).size===122&&g.unresolved_imports.length===0);
 check("accepted114_prefix",eq(g.project_order.slice(0,114),u.providers.map(x=>x.module)));
 const seen=new Set();for(const m of g.project_order){check("DAG:"+m,g.project_edges[m].every(x=>seen.has(x)));seen.add(m);}
 for(const t of JSON.parse(input.intake["CANDIDATES.json"].text).targets){
  const n=built.targets.find(x=>x.module===t.module);
  for(const k of ["source","audit","genuine_review","imports"])check("inherited:"+t.module+":"+k,eq(n[k],t[k]));
 }
 for(const t of built.targets){
  for(const k of ["source","audit"])check("whole:"+t.module+":"+k,eq(H(f[t[k+"_file"]]),p(t[k])));
  const r=JSON.parse(f[t.review_file]),v=types.modules.find(x=>x.module===t.module);
  check("whole:"+t.module+":genuine",eq(H(f[t.review_file]),p(t.genuine_review)));
  check("pending:"+t.module,t.native_acceptance===false&&r.native_acceptance===false);
  check("prints:"+t.module,eq(t.source_axiom_resolved_endpoints,t.endpoints)&&eq(t.audit_axiom_commands,t.endpoints));
  for(const n of t.endpoints){
   const raw=v.raw_public_types[n];check("raw:"+n,raw===v.raw_expanded_types[n]&&v.full_public_types[n]===raw.trim()&&v.full_expanded_types[n]===raw.trim());
   let pos=0,names=[],valid=true;
   while(true){
    while(pos<raw.length&&/\s/.test(raw[pos]))pos++;
    if(raw[pos]!=="(")break;
    const begin=pos;let d=0;
    do{if(raw[pos]==="(")d++;if(raw[pos]===")")d--;pos++;}while(d>0&&pos<raw.length);
    const part=raw.slice(begin+1,pos-1),colon=part.indexOf(":");if(d!==0||colon<1){valid=false;break;}
    names.push(...part.slice(0,colon).trim().split(/\s+/));
   }
   check("source_callers:"+n,valid&&eq(names,v.argument_order[n])&&names.length===v.explicit_argument_counts[n]);
   const text=f[t.audit_file],at=text.indexOf(n),assign=at<0?-1:text.lastIndexOf(":=",at);
   const prefix=assign<0?"INVALID":text.slice(assign+2,at).trim().replace(/\s+/g," ");
   const rest=at<0||!["","by exact"].includes(prefix)?"":text.slice(at+n.length).trimStart();
   const args=(rest.match(/^[A-Za-z_][A-Za-z0-9_]*(?:\s+[A-Za-z_][A-Za-z0-9_]*)*/)?.[0]??"").split(/\s+/).slice(0,names.length);
   check("audit_callers:"+n,at>=0&&eq(args,names));
  }
 }
 for(const r of input.original_six_paths)check("actual_origin:"+r.origin.module+":"+r.origin.role,r.metadata.sha===r.origin.commit&&r.binding.entry.sha===r.origin.git_blob&&r.binding.entry.size===r.origin.bytes&&r.binding.entry.type==="blob"&&r.binding.entry.mode==="100644");
 for(const [k,r]of Object.entries(input.added_source_paths))check("actual_added_origin:"+k,r.metadata.sha===r.commit&&r.binding.entry.sha===r.pin.git_blob&&r.binding.entry.size===r.pin.bytes);
 const v0=built.targets.find(t=>t.role==="zero-branch-fourth-selection"),a=v0.source_print_correction;
 check("v0_exact_append",f[v0.source_file]===input.sources["v0:source"].text+a.appended_literal_text);
 check("v0_source_audit_authority",v0.source.commit==="81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b"&&v0.audit.commit==="eddb3b8dfcc7004a0b9c8c253ab1491905cf2479");
 check("v0_original_genuine",v0.genuine_review.commit==="17741db3bee93b7c9dde6509b60c65cf0b3bc6ce");
 const old=built.targets.at(-1);check("oldest_current_origin",old.source.commit==="022d85857048f262d44f2b8a0b7b8725d32cbab0"&&old.audit.commit==="ad5db125199cc76cdb6b39a98677882a50ea2f46");
 check("accepted_exclusions",built.targets.every(t=>!u.order.includes(t.module)));
 check("six_pending_carriers",g.pending_received_object_transports.length===6);
 const ready=JSON.parse(f["READINESS.json"]),rx=JSON.parse(f["RECEIVER_INTERFACE.json"]);
 check("receiver2_6_8_48",rx.fixed_bundles===2&&rx.fixed_providers===6&&rx.original_full_endpoints===8&&rx.original_members===48);
 check("receiver_unbound",rx.actual_group_descriptors===null&&rx.actual_member_origins===null);
 for(const k of ["actual_receiver_carriers","current_runtime_core","root_control_review","independent_control_review","activation_base","activation_commit"])check("unbound:"+k,ready[k]===null);
 for(const k of ["native_processes","original_requests","accepted_proof_replays","ref_mutations"])check("zero:"+k,ready[k]===0);
 check("workflow_absent",ready.workflow_installed===false&&!Object.keys(f).some(n=>n.startsWith(".github/")));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-next-eight-source-intake-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Complete text/type/identity/dependency checks only; no compiler, proof replay, original parser or opaque payload execution."};
}
