function verifySevenRepairRecovery(files, M, H) {
 const checks=[];const C=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(files[p]);
 const rows=[...M.rows].sort((a,b)=>a.path.localeCompare(b.path)),targets=J("TARGETS.json"),inputs=J("INPUT_BINDINGS.json"),closure=J("EXACT_SOURCE_CLOSURE.json");
 const actual=Object.fromEntries(rows.map(r=>[r.path,r])),normalByPath=Object.fromEntries([...M.original_normal.files,...M.normal.files].map(r=>[r.filename.slice(M.config.root.length+1),r]));
 C("current_raw_commit",M.raw.sha===M.config.candidate&&M.raw.tree.sha===M.config.tree&&M.raw.parents.length===1&&M.raw.parents[0].sha===M.config.parent);
 C("original_raw_failure_parent",M.original_raw.parents.length===1&&M.original_raw.parents[0].sha===M.config.failure);
 C("original120_additions",M.original_normal.files.length===120&&M.original_normal.files.every(r=>r.status==="added"));
 C("current6_metadata_changes",M.normal.files.length===6&&M.normal.files.filter(r=>r.status==="modified").length===5&&M.normal.files.filter(r=>r.status==="added").length===1);
 C("current121_bodies",rows.length===121&&Object.keys(files).length===121);
 let bytes=0;
 for(const r of rows){const p=H.pins(files[r.path]),b=M.bindings.find(b=>b.path===r.path);bytes+=p.bytes;
  C("body_bytes/"+r.path,p.bytes===r.bytes);C("body_Git/"+r.path,p.git_blob_sha1===r.git_blob_sha1);C("body_mode/"+r.path,r.mode==="100644");
  C("body_complete_read/"+r.path,!!b&&b.sha256===p.sha256&&b.bytes===p.bytes&&b.git_blob_sha1===p.git_blob_sha1);
  C("body_actual_delta/"+r.path,normalByPath[r.path]?.sha===p.git_blob_sha1);
 }
 C("exact_total_bytes",bytes===4488057);const built=H.treeFromFiles(rows);C("raw_packet_hash",built.sha===M.config.packet_tree&&M.packet.sha===built.sha&&!M.packet.truncated);
 const rec=Object.entries(built.trees).flatMap(([p,t])=>t.tree.map(e=>({path:(p?p+"/":"")+e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})})));
 const sort=a=>a.slice().sort((x,y)=>x.path.localeCompare(y.path));
 C("all143_recursive_entries",rec.length===143&&eq(sort(rec),sort(M.packet.tree.map(({path,mode,type,sha,size})=>({path,mode,type,sha,...(type==="blob"?{size}:{})})))));
 for(const [map,skip]of[["SOURCE_MANIFEST.json",["SOURCE_MANIFEST.json"]],["BODY_BINDINGS.json",["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]]]){
  const mr=J(map).rows;C(map+"/exact_paths",eq(mr.map(r=>r.path).sort(),rows.filter(r=>!skip.includes(r.path)).map(r=>r.path).sort()));
  for(const r of mr){const p=H.pins(files[r.path]);C(map+"/"+r.path,r.mode==="100644"&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);}
 }
 const zero="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail",old=JSON.parse(M.old_closure),fixed=JSON.parse(M.old_closure);
 C("old_locator_preserved",old.accepted_source_bindings[zero].file==="reference/zero_tail/Source.lean.txt");
 fixed.accepted_source_bindings[zero].file="reference/accepted_sources/"+zero.replaceAll(".","/")+".lean";C("only_closure_path_changed",eq(fixed,closure));
 const changed=M.normal.files.map(r=>r.filename.slice(M.config.root.length+1)).sort();
 C("exact_changed_paths",eq(changed,["BODY_BINDINGS.json","DATA_INPUT_BINDINGS.json","EXACT_SOURCE_CLOSURE.json","FINAL_STATUS.json","METADATA_CORRECTION.json","SOURCE_MANIFEST.json"]));
 for(const r of M.original_packet.tree.filter(r=>r.type==="blob"&&!changed.includes(r.path)))C("unchanged_original/"+r.path,actual[r.path]?.git_blob_sha1===r.sha&&actual[r.path].bytes===r.size&&actual[r.path].mode===r.mode);
 const count=[4,4,0,3,3],shorts=["seven","zero","thirteenth","exclusion","joint"],binders=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
 C("exact_target_order",eq(targets.map(t=>t.name),shorts));let groups=0;const declarations={};
 const decl=s=>{const a=[...s.matchAll(/^(?:private\s+)?(?:theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)];return a.map((m,i)=>{const body=s.slice(m.index,i+1<a.length?a[i+1].index:s.length),j=body.indexOf(" := ");return{name:m[1],body,header:j<0?body:body.slice(0,j)};});};
 for(const [i,t]of targets.entries()){
  const p="target/"+t.name,source=files[t.source.file],audit=files[t.audit.file],before=files["original/"+t.name+"/Source.lean.txt"],d=J("deltas/"+t.name+".json"),types=J("contracts/"+t.name+".json"),pt=J("original/"+t.name+"/PUBLIC_TYPES.json"),pr=J("original/"+t.name+"/INDEPENDENT_SOURCE_REVIEW.json");
  for(const [role,s,pin]of[["source",source,t.source],["audit",audit,t.audit],["original",before,t.original_source],["review",files["original/"+t.name+"/INDEPENDENT_SOURCE_REVIEW.json"],t.original_source_review]]){const x=H.pins(s);C(p+"/"+role+"_pins",["bytes","sha256","git_blob_sha1"].every(k=>x[k]===pin[k])&&pin.mode==="100644");}
  C(p+"/group_count",d.groups.length===count[i]);groups+=d.groups.length;let fwd=before,inv=source;
  for(const g of d.groups){
   C(p+"/"+g.name+"/unique_old",fwd.split(g.old).length===2);fwd=fwd.replace(g.old,g.new);
   const common=J("deltas/seven.json").groups.find(x=>x.name===g.name);C(p+"/"+g.name+"/exact_shared_copy",common&&common.old===g.old&&common.new===g.new&&g.occurrences===1);
   if(g.name==="weighted_seven_one")C(p+"/"+g.name+"/only_label",g.new===g.old.replace("(hb :","(_hb :"));
   else{C(p+"/"+g.name+"/same_header",g.new.split(" := by")[0]===g.old.split(" := by")[0]);
    C(p+"/"+g.name+"/bounded_shared_quotient",g.new.includes("have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega")&&g.new.includes("(hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)"));
    const values={a10_cases:[3,12],a11_cases:[6,15],a12_cases:[4,13]}[g.name];
    for(let k=0;k<2;k++)C(p+"/"+g.name+"/low_quotient"+k,g.new.includes("have hlow : ("+values[k]+" + l) / 10 = "+k+" := by omega"));
    C(p+"/"+g.name+"/exact_rewrites",g.new.split("rw [hlow] at h").length===3&&g.new.split("rcases hquot with hquot | hquot <;> rw [hquot] at h <;> omega").length===3);
   }
  }
  for(const g of [...d.groups].reverse()){C(p+"/"+g.name+"/unique_new",inv.split(g.new).length===2);inv=inv.replace(g.new,g.old);}
  C(p+"/whole_forward",fwd===source);C(p+"/whole_inverse",inv===before);
  const ds=decl(source),bs=decl(before);declarations[t.name]=ds.length;C(p+"/declaration_names",eq(ds.map(d=>d.name),bs.map(d=>d.name)));
  for(let j=0;j<bs.length;j++){const b=bs[j],n=ds[j],changed=d.groups.some(g=>g.name===b.name);C(p+"/header/"+b.name,n.header===(changed&&b.name==="weighted_seven_one"?b.header.replace("(hb :","(_hb :"):b.header));if(!changed)C(p+"/unchanged_declaration/"+b.name,n.body===b.body);}
  const marker="theorem "+t.endpoint.split(".").at(-1);C(p+"/single_endpoint",source.split(marker).length===2);C(p+"/complete_public_suffix",source.slice(source.indexOf(marker))===before.slice(before.indexOf(marker)));
  C(p+"/whole_audit",audit===files["original/"+t.name+"/FullTypeAudit.lean.txt"]);
  C(p+"/actual_full_types",source.includes(marker+types.complete_source_type+" := by")&&audit.includes("example"+types.complete_literal_audit_type+" := by"));
  for(const k of ["module","endpoint","public_telescope","complete_source_type","complete_literal_audit_type","retained_source_type","retained_literal_type","original_binders","original_premises","conclusion_implications","new_premises"])C(p+"/unchanged_contract/"+k,eq(types[k],pt[k]));
  C(p+"/17_14_five",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5&&types.new_premises===0);
  C(p+"/actual_telescope",eq([...types.public_telescope.matchAll(/\(([A-Za-z0-9_']+)\s*:/g)].map(x=>x[1]),binders));
  C(p+"/five_implications",types.complete_source_type.startsWith(types.public_telescope+" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"));
  C(p+"/leading_LF",types.complete_source_type.startsWith("\n")&&types.complete_literal_audit_type.startsWith("\n"));
  C(p+"/target_contract",t.full_public_type===types.complete_source_type&&t.full_literal_audit_type===types.complete_literal_audit_type&&t.public_telescope===types.public_telescope);
  C(p+"/prior_genuine_status",pr.schema===1&&pr.status==="PASS_UNCOMPILED"&&pr.native_acceptance===null&&pr.candidate.commit===t.original_candidate);
  C(p+"/prior_source_audit",pr.source.sha256===H.pins(before).sha256&&pr.audit.sha256===H.pins(audit).sha256);
  C(p+"/prior_exact_types",pr.module===t.module&&pr.endpoint===t.endpoint&&pr.complete_source_type===types.complete_source_type&&pr.complete_literal_audit_type===types.complete_literal_audit_type&&pr.public_telescope===types.public_telescope);
  C(p+"/prior_heterogeneous_schema",eq(pr.exact_source_scope,t.name==="thirteenth"?{modules:1,endpoints:1}:{new_modules:1,endpoints:1}));
  for(const x of ["import","set_option"])C(p+"/unchanged_"+x,eq(source.match(new RegExp("^"+x+" .+$","gm")),before.match(new RegExp("^"+x+" .+$","gm"))));
  C(p+"/no_admitted_terms",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s)/m.test(source));
  C(p+"/print_counts",(source.match(/^#print axioms /gm)||[]).length===t.compile_print_axioms&&(audit.match(/^#print axioms /gm)||[]).length===t.audit_print_axioms);
  C(p+"/source_only",t.current_source_review===null&&t.native_receipt===null&&t.object===null);
  C(p+"/observed_or_static_only",d.unattempted_successor===(i>0));
 }
 C("exact14_spans",groups===14);C("Thirteenth_unchanged",files[targets[2].source.file]===files["original/thirteenth/Source.lean.txt"]);
 const native=JSON.parse(M.native_manifest),original=J("reference/OriginalAccepted47Inputs.json");
 C("exact47_accepted",inputs.accepted_inputs===47&&inputs.accepted_records.length===47&&native.imports.length===47);
 C("source_intake_preserved",eq(inputs.accepted_records,original.accepted_records)&&eq(inputs.accepted_provider_maps,original.accepted_provider_maps));
 C("operative_first46_complete",eq(inputs.accepted_records.slice(0,46),native.imports.slice(0,46)));
 const graph={};
 for(const r of inputs.accepted_records){
  const path="reference/accepted_sources/"+r.module.replaceAll(".","/")+".lean",pin=H.pins(files[path]),b=closure.accepted_source_bindings[r.module],n=native.imports.find(n=>n.module===r.module),im=[...files[path].matchAll(/^import (.+)$/gm)].map(m=>m[1]);graph[r.module]=im;
  C("accepted/"+r.module+"/whole_source",pin.bytes===r.source.bytes&&pin.sha256===r.source.sha256);
  C("accepted/"+r.module+"/current_locator",b.file===path&&b.bytes===pin.bytes&&b.sha256===pin.sha256&&b.git_blob_sha1===pin.git_blob_sha1&&b.mode==="100644");
  C("accepted/"+r.module+"/operative_descriptors",n&&eq(r.source,n.source)&&eq(r.object,n.object)&&eq(r.imports,n.imports));
  C("accepted/"+r.module+"/imports",eq(im,r.imports)&&eq(im,closure.graph[r.module]));
 }
 C("ZeroTail_admission",H.pins(files["authority/ZEROTAIL_ROOT_ACCEPTANCE.json"]).sha256==="cd14973922b0f89bf481a73502e0e8cc7daab8ebfc10dca4582d43777eac6f61"&&J("authority/ZEROTAIL_ROOT_ACCEPTANCE.json").status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
 const z=inputs.accepted_records[46],nz=native.imports[46];
 C("ZeroTail_nulls",z.trace_sha256===null&&z.canonical_replay_key===null&&nz.original_acceptance.trace_sha256===null&&nz.original_acceptance.canonical_replay_key===null);
 C("ZeroTail_object",z.object.bytes===1635744&&z.object.sha256==="29125a8eacf44f3e8efb471d0bca297843612ab4e88692421fbcaeae3d28ae6d");
 C("ZeroTail_representation_difference",eq(Object.keys({...z,...nz}).filter(k=>!eq(z[k],nz[k])).sort(),["original_acceptance","original_target_record","trace_sha256","canonical_replay_key"].sort()));
 for(const [i,t]of targets.entries()){const im=[...files[t.source.file].matchAll(/^import (.+)$/gm)].map(m=>m[1]);graph[t.module]=im;C("new_graph/"+t.name,eq(im,closure.graph[t.module]));C("ordered_dependency/"+t.name,im.every(m=>inputs.accepted_records.some(r=>r.module===m)||targets.slice(0,i).some(t=>t.module===m)));C("closure_target/"+t.name,eq(closure.targets[i].source,t.source)&&eq(closure.targets[i].audit,t.audit)&&closure.targets[i].status==="UNCOMPILED");}
 const edges=Object.entries(graph).flatMap(([from,im])=>im.map(to=>({from,to,kind:to.startsWith("P196.")?"project":"standard"})));
 C("exact52_88_5",closure.nodes===52&&Object.keys(graph).length===52&&closure.project_edges===88&&closure.standard_edges===5&&edges.length===93);
 C("whole_graph_and_edges",eq(graph,closure.graph)&&eq(edges,closure.edges));C("no_hidden_nodes",edges.filter(e=>e.kind==="project").every(e=>graph[e.to]!==undefined));
 const failure=J("original_failure/ROOT_NATIVE_FAILURE.json"),run=J("original_failure/run.json"),log=files["original_failure/compile.log"];
 C("original_failure_identity",failure.run===51985392957&&failure.job===160731166023&&failure.head==="8e772d9cadf33ced1125d004e9493e6477396a9d"&&failure.attempt===1);
 C("only_Seven_compile",run.status==="failed"&&run.native_processes_started===1&&run.native_launch_attempts===1&&run.stages.length===1&&run.stages[0].module===targets[0].module&&run.stages[0].stage==="compile"&&run.stages[0].returncode===1);
 C("no_new_acceptance",run.targets.length===0&&failure.new_object_count===0&&failure.new_accepted_targets.length===0&&failure.endpoint_replays===0&&failure.full_type_audits===0);
 C("successors_unattempted",eq(failure.unattempted_targets,targets.slice(1).map(t=>t.module)));
 C("old47_runtime5151_guards",run.latest_postcheck.status==="passed"&&run.latest_postcheck.accepted_import_count===47&&run.latest_postcheck.runtime.actual_entries===5151);
 C("native_scope",eq(run.scope,{accepted_inputs:47,new_modules:5,new_endpoints:5,native_stages:15}));
 C("original_counters",failure.provider_counters.original_job_log_attempts===1&&failure.provider_counters.original_artifact_attempts===0&&failure.provider_counters.artifact_id===17926457716);
 C("no_old_proof_work",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
 C("original_log_identity",H.pins(log).sha256==="80566b63d710fa5db813c754d4c55325861b965207d81202e4fe3b34375540f7");
 for(const line of ["198:48","216:41","222:41","228:41"])C("observed_diagnostic/"+line,log.includes(".lean:"+line+": error:"));
 C("recovered_sorry_rejected",log.includes("sorryAx")&&failure.new_object_count===0);
 for(const b of J("ORIGINAL_FAILURE_LOCATOR.json").source_audit_bindings){const t=targets.find(t=>t.module===b.module),p=H.pins(files["original/"+t.name+"/"+(b.kind==="source"?"Source.lean.txt":"FullTypeAudit.lean.txt")]);C("original_selected/"+t.name+"/"+b.kind,p.bytes===b.bytes&&p.sha256===b.sha256&&p.git_blob_sha1===b.git_blob_sha1);}
 for(const r of J("DATA_INPUT_BINDINGS.json").rows){const p=H.pins(files[r.path]);C("author_recipe/"+r.path,r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);}
 C("author_reproduction",M.author_reproduction.check_count===994&&M.author_reproduction.exact===true);
 const failed=checks.filter(c=>!c.passed);return{schema:1,status:failed.length?"FAIL_INDEPENDENT_DATA_CHECKS":"PASS_INDEPENDENT_DATA_CHECKS",check_count:checks.length,failed,checks,body_count:rows.length,body_bytes:bytes,declaration_counts:declarations,exact_group_count:groups,execution:{Lean:0,model:0,project_helper:0,controller:0,original_provider:0,ref:0}};
}
