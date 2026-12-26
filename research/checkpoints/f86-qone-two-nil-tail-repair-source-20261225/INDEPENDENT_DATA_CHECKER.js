"use strict";
// Independent pure DATA verifier. No project-code execution, model evaluation,
// filesystem, network, process, original endpoint, or ref operation is performed.
function verifyQOneTwoRepairIndependent(input, fingerprint, utf8) {
  const checks = [], files = input.files;
  const ck = (name, ok, detail) => { checks.push({name, passed:!!ok, ...(detail===undefined?{}:{detail})}); };
  const canon = v => Array.isArray(v) ? "["+v.map(canon).join(",")+"]" : v && typeof v==="object" ? "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}" : JSON.stringify(v);
  const eq = (name,a,b) => ck(name,canon(a)===canon(b));
  const json = p => JSON.parse(files[p]);
  const fp = Object.fromEntries(Object.entries(files).map(([p,s])=>[p,fingerprint(s)]));
  const root = "research/checkpoints/f86-qone-two-nil-tail-repair-source-20261225";
  const candidate = "020606ede52c6c8c00de9de31faad5ba5f5dce0e";
  const tree = "5bc4863622c723cd2ed378eb667a668ff09f6db6";
  const parent = "2c674c710a5ba3b2222854d79f2aa5d0fab9e88a";
  const packetTree = "a09c826f91a10e71c0c2e534be9cc59848fde060";
  const sourcePath = "draft/OuterElevenTenEightSeventeenQOneTwoSupport.lean.txt";
  const auditPath = "draft/FullTypeAudit.lean.txt";
  const source = files[sourcePath], old = files["original/Source.lean.txt"], audit = files[auditPath];
  const module = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport";
  const endpoint = module+".actual196_0001000_ten_eight_seventeen_q_one_two_support";
  const qfour = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport";
  eq("actual candidate commit",input.commit.sha,candidate);
  eq("actual candidate tree",input.commit.tree.sha,tree);
  eq("actual sole parent",input.commit.parents.map(p=>p.sha),[parent]);
  eq("actual packet tree",input.packet_tree.sha,packetTree);
  ck("actual packet untruncated",input.packet_tree.truncated===false);
  const actualRows = input.packet_tree.tree.filter(r=>r.type==="blob");
  eq("actual file count",actualRows.length,31);
  eq("complete body key set",Object.keys(files).sort(),actualRows.map(r=>r.path).sort());
  for (const r of actualRows) {
    const p=fp[r.path]; eq("mode "+r.path,r.mode,"100644");
    eq("bytes "+r.path,p.bytes,r.size); eq("Git blob "+r.path,p.git_blob_sha1,r.sha);
    const cov=input.coverage.find(c=>c.path===r.path);
    ck("complete body coverage "+r.path,!!cov && ["fresh_complete_git_blob_read","authenticated_complete_body_reuse"].includes(cov.method));
    eq("SHA256 coverage "+r.path,p.sha256,cov?.sha256);
  }
  eq("actual exact additive scope",input.changes.files.map(r=>[r.filename,r.status,r.sha]).sort(),actualRows.map(r=>[root+"/"+r.path,"added",r.sha]).sort());
  ck("no active workflow change",input.changes.files.every(r=>!r.filename.startsWith(".github/")));
  const manifest=json("SOURCE_MANIFEST.json");
  eq("manifest root",manifest.source_root,root);
  eq("manifest files",manifest.files.length,30);
  eq("manifest exact key set",manifest.files.map(r=>r.path).sort(),Object.keys(files).filter(p=>p!=="SOURCE_MANIFEST.json").sort());
  for(const r of manifest.files) for(const field of ["bytes","sha256","git_blob_sha1","mode"])
    eq("manifest "+r.path+" "+field,r[field],fp[r.path][field]);
  eq("source bytes",fp[sourcePath].bytes,20455);
  eq("source SHA256",fp[sourcePath].sha256,"6e1533617fdde45ab063b27a0307284f8fa0032adf0ddfa12b7e892c10d37e64");
  eq("audit bytes",fp[auditPath].bytes,4105);
  eq("audit SHA256",fp[auditPath].sha256,"cf0ac2f032bc4585388d393ab605ad6af615267611aeacb9c63493859b8bc202");
  const delta=json("PROOF_DELTA.json");
  eq("two declared changes",delta.groups.length,2);
  let forward=old,reverse=source;
  for(let j=0;j<2;j++) {
    const g=delta.groups[j];
    eq("unique old span "+j,old.split(g.before).length-1,1);
    eq("unique new span "+j,source.split(g.after).length-1,1);
    eq("old span hash "+j,fingerprint(g.before).sha256,g.before_sha256);
    eq("new span hash "+j,fingerprint(g.after).sha256,g.after_sha256);
    eq("old span byte offset "+j,utf8(old.slice(0,old.indexOf(g.before))).length,g.original_utf8_offset);
    eq("new span byte offset "+j,utf8(source.slice(0,source.indexOf(g.after))).length,g.repaired_utf8_offset);
    eq("only added nil-tail simp lemmas "+j,g.after.replace("List.not_mem_nil, or_false, ",""),g.before);
    forward=forward.replace(g.before,g.after);
  }
  for(const g of [...delta.groups].reverse())reverse=reverse.replace(g.after,g.before);
  eq("complete exact forward source reconstruction",forward,source);
  eq("complete exact original inverse",reverse,old);
  for(const field of ["bytes","sha256","git_blob_sha1"]) {
    eq("delta original "+field,delta.original[field],fp["original/Source.lean.txt"][field]);
    eq("delta current "+field,delta.repaired[field],fp[sourcePath][field]);
  }
  const headers = s => [...s.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)[\s\S]*?:= by/gm)].map(m=>({name:m[1],text:m[0]}));
  const oldHeaders=headers(old),newHeaders=headers(source);
  eq("all theorem headers exact",newHeaders,oldHeaders); eq("sixteen theorem headers",newHeaders.length,16);
  const defs=s=>[...s.matchAll(/^def ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  eq("two unchanged definitions",defs(source),["seventeenRows","SeventeenSupport"]);
  eq("original definition names",defs(source),defs(old));
  const publicMark="theorem actual196_0001000_ten_eight_seventeen_q_one_two_support";
  const ps=source.slice(source.indexOf(publicMark)),os=old.slice(old.indexOf(publicMark));
  eq("complete public suffix exact",ps,os);
  eq("public suffix bytes",fingerprint(ps).bytes,3121);
  eq("public suffix SHA256",fingerprint(ps).sha256,"237c945da3c4a0e077566e5b774afe628556aab2d860c78aa3e8f8033eca7323");
  const typ=ps.slice(publicMark.length,ps.indexOf(" := by"));
  const auditType=audit.slice(audit.indexOf("\nexample")+"\nexample".length,audit.indexOf(" :=\n"));
  const telescope=typ.slice(0,typ.indexOf(" :\n")+2);
  const pt=json("PUBLIC_TYPES.json"),priorPT=json("original/PUBLIC_TYPES.json"),prior=json("original/INDEPENDENT_SOURCE_REVIEW.json");
  eq("literal current source type",typ,pt.literal_type);
  eq("literal current audit type",auditType,pt.full_literal_type);
  eq("complete public declaration",publicMark+typ,pt.full_declaration);
  eq("complete original telescope",telescope,pt.public_telescope);
  ck("source and audit preserve initial LF",typ.startsWith("\n")&&auditType.startsWith("\n"));
  eq("prior genuine full source type",typ,prior.complete_source_type);
  eq("prior genuine full literal audit type",auditType,prior.complete_literal_audit_type);
  eq("prior genuine telescope",telescope,prior.public_telescope);
  for(const key of Object.keys(priorPT).filter(k=>!["source","status"].includes(k))) eq("unchanged type field "+key,pt[key],priorPT[key]);
  const binderNames=[...telescope.matchAll(/\(([A-Za-z][A-Za-z0-9_]*)\s*:/g)].map(m=>m[1]);
  eq("original seventeen binders",binderNames,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]);
  eq("original fourteen premises",binderNames.filter(x=>!["t","d","L"].includes(x)).length,14);
  const branch=typ.slice(telescope.length);
  ck("five unchanged conclusion implications",branch.startsWith("\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"));
  ck("no extra time width or witness premise",pt.new_public_width_or_witness_premises===0);
  eq("imports and options unchanged",source.match(/^(?:import|set_option) .*$/gm),old.match(/^(?:import|set_option) .*$/gm));
  ck("no new unsafe proof construct",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  eq("source import exactly pending QFour",source.match(/^import (.+)$/m)?.[1],qfour);
  const rowsText=source.slice(source.indexOf("def seventeenRows"),source.indexOf("def SeventeenSupport"));
  const tuples=[...rowsText.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));
  eq("literal seventeen rows",tuples,pt.literal_rows);eq("seventeen rows count",tuples.length,17);
  ck("seventeen unique rows",new Set(tuples.map(canon)).size===17);
  ck("all rows retain Q9 one or two",tuples.every(r=>r[1]===1||r[1]===2));
  const qfs=files["pending_qfour/Source.lean.txt"],qfRows=qfs.slice(qfs.indexOf("def qFourTwelfthRows"),qfs.indexOf("def QFourTwelfthSupport"));
  const qtuples=[...qfRows.matchAll(/\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));
  eq("eight existing QFour rows count",qtuples.length,8);
  for(const [j,r]of qtuples.entries())ck("existing QFour row contradicts bound "+j,r[0]>r[1]+9);
  const boundBody=source.slice(source.indexOf("private theorem zero_reflected_growth_bound"),source.indexOf("private theorem same_incoming_seventeen_step"));
  eq("whole SAME-P growth bound unchanged",boundBody,old.slice(old.indexOf("private theorem zero_reflected_growth_bound"),old.indexOf("private theorem same_incoming_seventeen_step")));
  const nilAPI=json("API_BINDINGS.json");
  for(const api of nilAPI.APIs) {
    const text=files[api.provider.file],p=fingerprint(text);
    ck("exact primary declaration "+api.name,text.includes(api.exact_header));
    for(const field of ["bytes","sha256","git_blob_sha1"])eq("primary provider "+api.name+" "+field,p[field],api.provider[field]);
  }
  eq("official Lean 4.19 ListLemmas entire body",files["reference/core/ListLemmas.lean.txt"],input.primary_list);
  eq("official Lean 4.19 SimpLemmas entire body",files["reference/core/SimpLemmas.lean.txt"],input.primary_simp);
  ck("negative empty-list lemma exact",input.primary_list.includes("@[simp] theorem not_mem_nil {a : α} : ¬ a ∈ [] := nofun"));
  ck("or_false equality lemma exact",input.primary_simp.includes("@[simp] theorem or_false (p : Prop) : (p ∨ False) = p := propext ⟨fun (.inl h) => h, .inl⟩"));

  const ib=json("INPUT_BINDINGS.json"),oldIB=json("original/INPUT_BINDINGS.json"),accepted=json("authority/accepted_imports46.json");
  eq("accepted input count",ib.accepted_input_count,46);eq("pending input count",ib.pending_input_count,1);
  eq("all46 exact accepted records",ib.inputs,accepted.imports);
  eq("all provider identities preserved",ib.providers,accepted.providers);
  eq("all runtime provenance exact",ib.runtime,oldIB.runtime);
  eq("accepted46 manifest exactly independently authenticated QFour manifest",files["authority/accepted_imports46.json"],input.qfour_accepted_manifest);
  eq("genuine0385 admission exact authenticated body",files["authority/ROOT_NATIVE_ACCEPTANCE.json"],input.qfour_root_admission);
  eq("failure receipt exact authenticated body",files["authority/QFOUR_ORIGINAL_FAILURE_RECEIPT.json"],input.qfour_failure_receipt);
  const currentByModule=new Map(ib.inputs.map(r=>[r.module,r]));
  eq("unique accepted46 modules",currentByModule.size,46);
  for(const oldRecord of oldIB.inputs)eq("original44 entire row preserved "+oldRecord.module,currentByModule.get(oldRecord.module),oldRecord);
  eq("old accepted44 count",oldIB.inputs.length,44);
  for(const r of ib.inputs) {
    const a=accepted.imports.find(x=>x.module===r.module);
    for(const key of ["imports","source","object","original_acceptance"])eq("accepted row "+r.module+" "+key,r[key],a[key]);
  }
  for(const key of ["old_source_compilations","old_replays","canonical_key_updates"])eq("no accepted proof or canonical work "+key,ib[key],0);
  const dep=ib.pending_dependencies[0];
  eq("one pending dependency only",ib.pending_dependencies.length,1);
  eq("exact pending module",dep.module,qfour);
  eq("exact pending repair commit",dep.source.commit,"bd84a7669d1a5887a5b4640ffde40acb320b2538");
  for(const [desc,path] of [[dep.source,"pending_qfour/Source.lean.txt"],[dep.audit,"pending_qfour/FullTypeAudit.lean.txt"]]) {
    for(const field of ["bytes","sha256","git_blob_sha1"])eq("pending "+path+" "+field,desc[field],fp[path][field]);
    eq("pending source mode "+path,desc.git_mode,"100644");
  }
  eq("pending QFour source exact independently reviewed body",qfs,input.qfour_source);
  eq("pending QFour audit exact independently reviewed body",files["pending_qfour/FullTypeAudit.lean.txt"],input.qfour_audit);
  ck("pending QFour no invented object",dep.object===null&&dep.native_acceptance===null&&dep.trace===null&&dep.canonical_replay_key===null);
  ck("historical pending source approval preserved",dep.genuine_source_review===null&&dep.status==="CURRENT_REPAIR_UNCOMPILED_INDEPENDENT_REVIEW_PENDING");
  const qr=JSON.parse(input.qfour_current_source_review);
  eq("separate genuine QFour review actual candidate",qr.candidate.commit,dep.source.commit);
  eq("separate genuine QFour review actual source",qr.source.sha256,dep.source.sha256);
  eq("separate genuine QFour review actual audit",qr.audit.sha256,dep.audit.sha256);
  eq("separate genuine QFour remains uncompiled",qr.status,"PASS_UNCOMPILED");
  const cl=json("EXACT_SOURCE_CLOSURE.json"),oldCL=json("original/EXACT_SOURCE_CLOSURE.json");
  for(const [field,value] of Object.entries({accepted_inputs:46,pending_inputs:1,required_inputs:47,new_modules:1,endpoints:1,total_nodes:48,project_edges:84,standard_edges:5}))eq("closure "+field,cl[field],value);
  const expectedGraph=Object.fromEntries(ib.inputs.map(r=>[r.module,r.imports]));
  expectedGraph[qfour]=dep.imports;expectedGraph[module]=[qfour];
  eq("whole graph matches exact source input imports",cl.graph,expectedGraph);
  eq("whole dependency graph unchanged from genuine original review",cl.graph,oldCL.graph);
  eq("accepted graph exact",cl.accepted_graph,Object.fromEntries(ib.inputs.map(r=>[r.module,r.imports])));
  eq("pending graph exact",cl.pending_graph,{[qfour]:dep.imports});
  eq("target graph exact",cl.target_graph,{[module]:[qfour]});
  const keys=Object.keys(expectedGraph),allProject=[],allStd=[];
  for(const [from,toList]of Object.entries(expectedGraph)) {
    ck("no duplicate import edge "+from,new Set(toList).size===toList.length);
    for(const to of toList)(to.startsWith("P196.")?allProject:allStd).push([from,to]);
  }
  eq("project edge count calculated",allProject.length,84);eq("standard edge count calculated",allStd.length,5);
  eq("only Std external",Array.from(new Set(allStd.map(e=>e[1]))),["Std"]);
  eq("topological order exact node set",[...cl.topological_order].sort(),keys.sort());
  for(const [from,to]of allProject) {
    ck("edge supplier present "+from+" -> "+to,keys.includes(to));
    ck("topological source order "+from+" -> "+to,cl.topological_order.indexOf(to)<cl.topological_order.indexOf(from));
  }
  const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of expectedGraph[m]||[])if(d.startsWith("P196."))visit(d);}visit(module);
  eq("all48 source nodes reachable",seen.size,48);
  eq("current target in closure exact",cl.current_target,ib.current_target);
  eq("pending descriptor in closure exact",cl.pending_dependencies,ib.pending_dependencies);
  ck("current target no object acceptance",ib.current_target.object===null&&ib.current_target.native_acceptance===null);
  const reuse=json("SOURCE_REUSE.json"),priorBindings=json("original/INDEPENDENT_BINDINGS.json"),priorManifest=json("original/SOURCE_MANIFEST.json");
  eq("actual historical review sole parent",input.prior_review_commit.parents.map(p=>p.sha),["6cd6d9a06036fc21591122b53e6609562ee5ae8e"]);
  eq("actual historical review commit",input.prior_review_commit.sha,"d88e5c510681f09a83ce58211508704fa5ffccdc");
  for(const [p,originalName]of [["original/INDEPENDENT_SOURCE_REVIEW.json","INDEPENDENT_SOURCE_REVIEW.json"],["original/INDEPENDENT_BINDINGS.json","INDEPENDENT_BINDINGS.json"]]) {
    const row=input.prior_review_changes.files.find(r=>r.filename.endsWith("/"+originalName));
    ck("genuine prior addition "+originalName,!!row&&row.status==="added");
    eq("actual prior body Git "+originalName,row?.sha,fp[p].git_blob_sha1);
  }
  eq("complete prior approval retained",prior.status,"PASS_UNCOMPILED");
  eq("prior approved original source",prior.source.sha256,fp["original/Source.lean.txt"].sha256);
  eq("prior approved audit remains exact",prior.audit.sha256,fp[auditPath].sha256);
  eq("historical full117 bindings",reuse.historical_full_117_body_bindings.length,117);
  const priorMap=new Map(priorBindings.whole_body_coverage.rows.map(r=>[r.path,r]));
  for(const r of reuse.historical_full_117_body_bindings) {
    const p=priorMap.get(r.path);
    ck("prior complete body remains bound "+r.path,!!p&&["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===r[k]));
  }
  eq("whole prior manifest116 data rows",Object.keys(priorManifest.files).length,116);
  for(const [path,p]of Object.entries(priorManifest.files)) {
    const r=priorMap.get(path);
    ck("original manifest against genuine full binding "+path,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===p[k]));
  }
  const run=json("authority/ORIGINAL_RUN.json"),failure=json("authority/QFOUR_ORIGINAL_FAILURE_RECEIPT.json");
  const failureRows=input.failure_changes.files;
  for(const [p,suffix]of [["authority/ORIGINAL_RUN.json","/evidence/run.json"],["original/Source.lean.txt","/lean/"+module.replaceAll(".","/")+".lean"],[auditPath,"/lean/Audits/OuterElevenTenEightSeventeenQOneTwoSupport.lean"],["authority/QFOUR_ORIGINAL_FAILURE_RECEIPT.json","/ORIGINAL_FAILURE_RECEIPT.json"]]) {
    const r=failureRows.find(r=>r.filename.endsWith(suffix));
    ck("original failed-run body exists "+p,!!r);
    eq("original failed-run exact Git body "+p,r?.sha,fp[p].git_blob_sha1);
  }
  eq("original aggregate failed",run.status,"failed");
  eq("original native stage count",run.stages.length,1);
  eq("only QFour compile observed",run.stages.map(s=>[s.module,s.stage,s.returncode]),[[qfour,"compile",1]]);
  eq("no completed original target",run.targets,[]);
  eq("no original QOneTwo stage",run.stages.filter(s=>s.module===module).length,0);
  eq("original run native scope",run.scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6});
  ck("all46 native postchecks originally passed",run.latest_postcheck.status==="passed"&&run.latest_postcheck.accepted_import_count===46&&run.latest_postcheck.actual_link_count===46);
  eq("no native-produced object",run.latest_postcheck.new_object_hashes,{});
  ck("native original runtime guard passed",run.latest_postcheck.runtime.status==="passed"&&run.latest_postcheck.runtime.actual_entries===5151&&run.latest_postcheck.runtime.declared_records===5145);
  const scope=json("ROOT_SCOPE.json");
  eq("repair classification","STATIC_ONLY_PREVENTATIVE_SOURCE_REPAIR_UNCOMPILED",scope.status);
  eq("no invented module failure",scope.observed_Lean_failure_for_this_module,null);
  eq("no observed module stage",scope.native_stages_observed_for_this_module,0);
  ck("disabled source-only",scope.enabled===false&&scope.source_only===true);
  eq("exact module scope",scope.exact_source_scope,{new_modules:1,endpoints:1});
  eq("exact endpoint",scope.endpoint,endpoint);
  eq("accepted count in scope",scope.accepted_inputs,46);
  for(const [name,count]of Object.entries(scope.actions))eq("author declared zero "+name,count,0);
  const abr=input.author_readback;
  eq("actual author readback candidate",abr.candidate.commit,candidate);
  eq("actual author readback full count",abr.complete_read_count,31);
  for(const r of abr.complete_body_readbacks) {
    const p=fp[r.path];
    ck("author readback independent body match "+r.path,!!p&&r.complete_body&&r.passed&&["bytes","sha256","git_blob_sha1"].every(k=>p[k]===r[k]));
  }
  eq("review DATA permitted actions",input.actions,{Lean:0,model:0,project_controller:0,project_helper:0,original_endpoint:0,native:0,refs:0});
  const failed=checks.filter(c=>!c.passed);
  return {schema:1,status:failed.length?"FAIL_DATA_CHECKS":"PASS_DATA_AND_STATIC_SOURCE_CHECKS",check_count:checks.length,failed,checks,
    measured:{files:31,bytes:Object.values(fp).reduce((n,p)=>n+p.bytes,0),fresh_complete_body_reads:input.coverage.filter(c=>c.method==="fresh_complete_git_blob_read").length,authenticated_complete_body_reuses:input.coverage.filter(c=>c.method==="authenticated_complete_body_reuse").length,theorem_headers:newHeaders.length,definitions:defs(source).length,public_suffix:fingerprint(ps),source:fingerprint(source),audit:fingerprint(audit),original_binders:binderNames.length,original_premises:14,accepted_inputs:46,pending_inputs:1,total_nodes:48,project_edges:84,standard_edges:5,structural_rows:tuples.length,exact_inverse_groups:2},
    full_types:{complete_source_type:typ,complete_literal_audit_type:auditType,public_telescope:telescope},
    execution:input.actions,
    qualification:"Static source and pure DATA review; no Lean or model execution. Complete prior source review is reused for unchanged mathematical text. The source is uncompiled; QFour remains a pending native dependency. This repair is preventive and has no observed QOneTwo compiler failure."};
}
