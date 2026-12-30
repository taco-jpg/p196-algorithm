function readPythonJsonConstant(text,name) {
  const line=text.split("\n").find(x=>x.startsWith(name+" = "));
  if(!line)throw Error("missing constant "+name);
  const raw=line.slice(name.length+3);let out="",quote=false,escaped=false;
  for(let i=0;i<raw.length;){
    const ch=raw[i];
    if(quote){out+=ch;i++;if(escaped){escaped=false;continue;}if(ch==="\\"){escaped=true;continue;}if(ch==='"')quote=false;continue;}
    if(ch==='"'){quote=true;out+=ch;i++;continue;}
    if(/[A-Za-z_]/.test(ch)){const m=/^[A-Za-z_][A-Za-z0-9_]*/.exec(raw.slice(i));const t=m[0];const translated={None:"null",True:"true",False:"false"};if(!Object.hasOwn(translated,t))throw Error("non-Python-JSON bare token "+t);out+=translated[t];i+=t.length;continue;}
    out+=ch;i++;
  }
  if(quote||escaped)throw Error("unterminated constant");
  return JSON.parse(out);
}

function review241ExecutableAndProviders(c,H){
 const rows=[],same=(x,y)=>H.canon(x)===H.canon(y),eq=(id,x,y)=>rows.push({id,pass:same(x,y),...(same(x,y)?{}:{actual:x,expected:y})}),ok=(id,v)=>rows.push({id,pass:!!v});
 const b=c.bodies,J=p=>JSON.parse(b[p]),fp=p=>H.fingerprint(b[p]),r=b["HOSTED_RUNNER.py"],w=b["HOSTED_WORKFLOW.yml.txt"],br=b["reference/baseline242/HOSTED_RUNNER.py"],bw=b["reference/baseline242/HOSTED_WORKFLOW.yml.txt"],d=J("EXACT_CONTROLLER_DELTA.json");
 const count=(s,t)=>s.split(t).length-1;
 eq("runner_group_count",d.runner_groups.length,15);eq("workflow_group_count",d.workflow_groups.length,10);
 for(const[label,base,current,groups]of[["runner",br,r,d.runner_groups],["workflow",bw,w,d.workflow_groups]]){
  let f=base;
  for(let k=0;k<groups.length;k++){const g=groups[k];eq(label+"_forward_anchor_"+k,count(f,g.before),g.occurrences??1);f=f.split(g.before).join(g.after);}
  eq(label+"_whole_forward",f,current);let v=current;
  for(let k=groups.length-1;k>=0;k--){const g=groups[k];eq(label+"_inverse_anchor_"+k,count(v,g.after),g.occurrences??1);v=v.split(g.after).join(g.before);}
  eq(label+"_whole_inverse",v,base);
 }
 for(const[key,path]of[["current_runner","HOSTED_RUNNER.py"],["current_workflow","HOSTED_WORKFLOW.yml.txt"],["baseline_runner","reference/baseline242/HOSTED_RUNNER.py"],["baseline_workflow","reference/baseline242/HOSTED_WORKFLOW.yml.txt"]])eq("delta_pin_"+key,d[key],fp(path));
 eq("actual_original_failed242_head",d.baseline_head,"a3f8f5f48b821b93f422e0b7fb6698e18e2248e7");
 const ts=readPythonJsonConstant(r,"TARGETS"),t=ts[0],selected=readPythonJsonConstant(r,"SELECTED_PROVIDERS"),old=readPythonJsonConstant(br,"SELECTED_PROVIDERS");
 eq("single241_target",ts.map(x=>x.module),["OneEightLow111FourCompleteSuccessor"]);
 eq("selected_only_actual232_and231_additions",selected,[...old,"OneEightLow111SmallSevenLowerFour","OneEightLow111SmallFourFiniteExit"]);
 eq("unique39",new Set(selected).size,39);ok("neither_current_target_nor242_selected",!selected.includes(t.module)&&!selected.includes("OneEightLow111FourLowerFiniteExit"));
 const source=b["source/"+t.module+".lean.txt"],audit=b["source/"+t.module+"Audit.lean.txt"],peer=J("source_peer/CURRENT_SOURCE_REVIEW.json");
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),commands=s=>s.split("\n").filter(x=>x.startsWith("#"));
 const ns=s=>{const a=[...s.matchAll(/^namespace\s+([A-Za-z0-9_.]+)\s*$/gm)];if(a.length!==1)throw Error("namespace count");return a[0][1];};
 const queries=s=>commands(s).map(line=>{const m=/^#(check|print axioms) (\w+)$/.exec(line);if(!m)throw Error("unrecognized query");return[m[1]==="check"?"check":"axioms",ns(s)+"."+m[2]];});
 const sf=H.fingerprint(source),af=H.fingerprint(audit);
 eq("exact_source_pin",[t.source_pin,t.source_git_sha1],[[sf.bytes,sf.sha256],sf.git_blob_sha1]);
 eq("exact_full_audit_pin",[t.audit_pin,t.audit_git_sha1],[[af.bytes,af.sha256],af.git_blob_sha1]);
 eq("source_actual_three_imports",imports(source),["OneEightLow111SmallSevenLowerFour","OneEightLow111SmallFourFiniteExit","OneEightLow111FourMiddleSuccessor"]);
 eq("target_imports_source",t.source_imports,imports(source));eq("audit_sole_target",imports(audit),[t.module]);eq("target_audit_imports",t.audit_imports,imports(audit));
 eq("source_commands",t.source_commands,commands(source));eq("audit_commands",t.audit_commands,commands(audit));
 eq("source_qualified_queries",t.source_queries,queries(source));eq("audit_qualified_queries",t.audit_queries,queries(audit));
 eq("two_plus_two_commands",[commands(source).length,commands(audit).length],[2,2]);eq("one_full_literal",t.literal_declarations,1);
 eq("audit_actual_literal_count",[...audit.matchAll(/^theorem literal_\w+/gm)].length,1);
 eq("source52_peer_pair",[peer.source,peer.full_literal_audit],[sf,af]);
 eq("source52_peer_counts",[peer.current_comparisons,peer.current_passed,peer.current_failed,peer.manual_assessments],[52,52,0,16]);
 eq("source52_full17",[peer.public_arities,peer.full_literal_arities],[[17],[17]]);
 eq("source_peer_target_join",t.source_review_blob,fp("source_peer/CURRENT_SOURCE_REVIEW.json").git_blob_sha1);
 eq("target_native_pending",t.source_status,"SOURCE_ONLY_GENUINELY_REVIEWED_NATIVE_PENDING");
 const span=(s,a,z)=>{const i=s.indexOf(a),j=s.indexOf(z,i+a.length);if(i<0||j<0)throw Error("protected span absent");return s.slice(i,j);};
 for(const[label,a,z]of[
 ["runtime_pins","STANDARD_PINS =","\nclass VerificationError"],
 ["strict_query_parser","def parse_queries(","\nclass Run"],
 ["bounded_download","    def download(","\n    def native_environment"],
 ["native_environment","    def native_environment(","\n    def stop_group"],
 ["process_stage_engine","    def stage(","\n    def fetch_source"],
 ["three_ordered_gates","    def execute(","\n    def finalize"],
 ["failure_public_export","def emit_leaf_failure_excerpt(","\ndef main()"]
 ])eq("unchanged_protected_"+label,span(r,a,z),span(br,a,z));
 const gates=[
 ["historical55",'require(len(recorded) == 55 and len({row["module"] for row in recorded}) == 55,'],
 ["selected39",'require(len(SELECTED_PROVIDERS) == 39 and len(set(SELECTED_PROVIDERS)) == 39 and'],
 ["carrier39",'require(len(carriers) == 39 and len({row["module"] for row in carriers}) == 39 and'],
 ["restored39",'require(len(self.provider_paths) == 39, "Selected accepted providers did not all restore")'],
 ["final39",'len(self.report["restored_accepted_objects"]) == 39)'],
 ["grant39",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 39,']];
 for(const[label,s]of gates)eq("live_count_"+label,count(r,s),1);
 eq("one_admitted_target",count(r,"return len(admitted) == 1"),1);eq("one_authorized_target",count(r,'activation["maximum_new_targets"] == 1'),1);
 ok("exact797_task_guard",r.includes('task["agentNumber"] == 797'));
 ok("nonempty_task_validation",r.includes('task.get("taskId")')&&r.includes(".strip()"));
 ok("original_resource_constants",['"cpu_seconds": 600','"wall_seconds": 600','"memory_bytes": 8 * 1024**3',"RUNNER_BUDGET_NS = 750 * 10**9","FINAL_RESERVE_NS = 30 * 10**9"].every(x=>r.includes(x)));
 eq("workflow_two_runner_hashes",count(w,fp("HOSTED_RUNNER.py").sha256),2);eq("workflow_identity_filename",count(w,"ACCEPTED_OBJECT_IDENTITIES_55.json"),2);
 ok("workflow_exact_identity_bytes_hash",w.includes("len(custody)==59767")&&w.includes(fp("ACCEPTED_OBJECT_IDENTITIES_55.json").sha256));
 ok("workflow_exact_peer_alias",w.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
 ok("workflow_permission_branch_outer_limits",w.includes("permissions: {}")&&w.includes("p196-custody/f86-v163-recovery")&&w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13")&&w.includes("timeout-minutes: 1"));
 const m=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ids=J("ACCEPTED_OBJECT_IDENTITIES_55.json"),g=J("SOURCE_IMPORT_CLOSURE.json"),bm=J("reference/baseline242/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),bi=J("reference/baseline242/ACCEPTED_OBJECT_IDENTITIES_53.json");
 eq("manifest_engine_schema",m.schema,"p196-closed-accepted-object-carriers-v1");eq("manifest_closed",[m.complete,m.unresolved],[true,[]]);
 eq("manifest_target",[...m.target_order],[t.module]);eq("physical_custody_manifest",m.physical_custody_sha256,fp("ACCEPTED_OBJECT_IDENTITIES_55.json").sha256);
 eq("old37_carrier_rows_exact",m.objects.slice(0,37),bm.objects);eq("old53_identity_rows_exact",ids.objects.slice(0,53),bi.objects);
 eq("current39_and55_counts",[m.objects.length,ids.objects.length],[39,55]);eq("manifest_selection_order",m.objects.map(x=>x.module),selected);eq("graph_topological_order",g.topological_order,selected);
 eq("manifest_graph_exact",m.accepted_imports,g.accepted_imports);eq("old_graph_rows_exact",Object.fromEntries(old.map(x=>[x,g.accepted_imports[x]])),bm.accepted_imports);
 eq("source_graph_direct_imports",g.direct_imports,t.source_imports);
 for(const name of ["OneEightLow111SmallSevenLowerFour","OneEightLow111SmallFourFiniteExit"])eq("new_graph_import_"+name,g.accepted_imports[name],["OneEightLow111SmallSurvivorSuccessor"]);
 const seen=new Set(),active=new Set(),external=new Set();let bad=false;
 const visit=x=>{if(x==="Std"){external.add(x);return;}if(active.has(x)){bad=true;return;}if(seen.has(x))return;if(!Object.hasOwn(g.accepted_imports,x)){bad=true;return;}active.add(x);g.accepted_imports[x].forEach(visit);active.delete(x);seen.add(x);};
 t.source_imports.forEach(visit);eq("independent_minimal_reachable_closure",[...seen].sort(),[...selected].sort());ok("no_graph_gap_or_cycle",!bad);eq("sole_external_Std",[...external],["Std"]);
 ok("topological_order_valid",selected.every((x,i)=>g.accepted_imports[x].every(y=>y==="Std"||selected.indexOf(y)<i)));
 const byId=Object.fromEntries(ids.objects.map(x=>[x.module,x])),parts=m.objects.reduce((n,x)=>n+x.parts.length,0),bytes=selected.reduce((n,x)=>n+byId[x].bytes,0);
 eq("carrier_parts",parts,96);eq("provider_raw_bytes",bytes,90561416);eq("closure_summary",[g.selected_total,g.historical_identity_count,g.encoded_parts,g.total_object_bytes],[39,55,96,90561416]);
 const joins=J("ACTUAL_SUPPLIER_JOINS.json"),object=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,permissions:x.permissions});
 const known={231:{module:"OneEightLow111SmallFourFiniteExit",publication:"9fd139ef3d57f98f9abfc828fc2afa2e3754cb5e",run:52589263696,job:162726174399,head:"a69dbab485ac96e4a7938e35b93909844e05d409",parts:8,source:"f7d2a14756aa87a37946a174e4c14365c760da56",audit:"65c19c0485990942bab6c94a4d57dda036647a63"},232:{module:"OneEightLow111SmallSevenLowerFour",publication:"7b02775a252d652ea7323060e55f426aac107304",run:52542121823,job:162562340813,head:"0559cc8a046c3492c141a94ec321f6372827bae3",parts:6,source:"7c1bd11bc41ec5dfd63e5e7e73283edd30d8deae",audit:"2b9006f996bd88f4be93daa50a5af565a0298ada"},240:{module:"OneEightLow111FourMiddleSuccessor",publication:"419d936bfe2b34e6926d02819218d22304c09ec0",run:52629998433,job:162865611920,head:"33c3f3e50ea0dbf1853f762e2564df1f003cdbf0",parts:10,source:"cf4a3a98d520cb357f31ffef2784287d8bb98839",audit:"fc750bfe4e75a970124aa9688e42231a51908825"}};
 for(const [scope,k]of Object.entries(known)){
  const prefix="reference/actual"+scope+"/",ad=J(prefix+"ROOT_COMPONENT_ADMISSION.json"),tr=J(prefix+"OBJECT_TRANSPORT.json"),supplier=joins.suppliers.find(x=>x.module===k.module),carrier=m.objects.find(x=>x.module===k.module),identity=byId[k.module];
  eq(scope+"_actual_admission_status",ad.component_status,"ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
  eq(scope+"_actual_run_tuple",[ad.native.run_id,ad.native.job_id,ad.native.head],[k.run,k.job,k.head]);eq(scope+"_exact_source_audit",[ad.exact_source,ad.exact_audit],[k.source,k.audit]);
  eq(scope+"_selected_object_identity",object(identity),ad.actual_generated_object);eq(scope+"_carrier_original_object",object(carrier.expected_object),ad.actual_generated_object);eq(scope+"_transport_original_object",tr.original_object,ad.actual_generated_object);
  eq(scope+"_supplier_object",supplier.object,ad.actual_generated_object);eq(scope+"_supplier_publication",supplier.publication,k.publication);
  eq(scope+"_supplier_actual_tuple",[supplier.actual_run_id,supplier.actual_job_id,supplier.actual_head],[k.run,k.job,k.head]);
  eq(scope+"_ordered_original_parts",carrier.parts,tr.parts.map(x=>({...x,commit:k.publication})));
  eq(scope+"_part_count",carrier.parts.length,k.parts);
  eq(scope+"_canonical_part_order",carrier.parts.map(x=>x.order),Array.from({length:k.parts},(_,i)=>i+1));
  eq(scope+"_base64_encoding",carrier.encoding,"base64");
  for(const [name,pin,path]of [["admission",carrier.admission,prefix+"ROOT_COMPONENT_ADMISSION.json"],["transport",carrier.provenance.transport,prefix+"OBJECT_TRANSPORT.json"],["opaque_receipt",carrier.admission.actual_receipt,prefix+"LEAN_VERIFICATION.redacted.json"]])
   eq(scope+"_"+name+"_whole_pin",{bytes:pin.bytes,sha256:pin.sha256,git_blob_sha1:pin.git_blob_sha1,mode:pin.mode},fp(path));
  eq(scope+"_no_fresh_physical_cache_claim",[identity.exists,identity.resolved_path,identity.baseline_path],[null,null,null]);
  eq(scope+"_whole_cost_unchanged",supplier.whole_wrapper_seconds,ad.cost.actual_whole_wrapper_seconds);
  if(scope!=="240"){
    const sourcePath=prefix+k.module+".lean";eq(scope+"_actual_source_blob",fp(sourcePath).git_blob_sha1,k.source);
    eq(scope+"_source_imports_match_graph",imports(b[sourcePath]),g.accepted_imports[k.module]);
  }
 }
 eq("two_added_providers_only",g.actual_added_suppliers.map(x=>x.module),["OneEightLow111SmallSevenLowerFour","OneEightLow111SmallFourFiniteExit"]);
 return{schema:"p196-sole241-independent-current-executable-provider-review-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_EXECUTABLE_PROVIDER_AND_QUERY_BINDINGS":"CURRENT_REVIEW_FINDING",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,old_source_or_control_suite_runs:0,native:0,provider:0,ref:0};
}
