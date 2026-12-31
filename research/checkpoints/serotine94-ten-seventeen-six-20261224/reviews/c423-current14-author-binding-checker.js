function checkCurrentFourteenControls(I,U){
 const checks=[];function c(name,pass){checks.push({name,pass:!!pass});}
 const J=k=>JSON.parse(I.boxes[k].raw);
 for(const [k,b]of Object.entries(I.boxes))c("whole current input "+k,U.git(b.raw)===b.pin.blob&&U.bytes(b.raw)===b.pin.bytes&&U.sha256(b.raw)===b.pin.sha256);
 const M=J("manifest"),P=J("plan"),C=J("context"),R=J("routes"),D=J("dispatch"),SP=J("source_plan"),T=J("tree_readback"),O=J("owner"),Parent=J("parent");
 const run=I.boxes.runner.raw,pub=I.boxes.publisher.raw,w=I.boxes.workflow.raw,scope={target_modules:14,theorem_endpoints:32,full_explicit_inputs:179,import_only_originals:156};
 c("exact current14 scope",U.eq(M.scope,scope)&&U.eq(D.scope,scope)&&U.eq(J("registry").scope,scope));
 c("whole targets literal",U.eq(M.targets,P.targets)&&U.eq(M.targets,J("registry").targets)&&U.eq(M.targets,J("union").selected_target_rows));
 c("initial14 count repaired",run.includes('assert len(PLAN["targets"])==len(MANIFEST["targets"])==14'));
 c("initial full explicit input key repaired",run.includes('assert a["full_explicit_inputs"]==b["full_explicit_inputs"]')&&!run.includes('a["full_inputs"]'));
 c("runner and publisher exact current schema",run.includes('MANIFEST["schema"]=="'+M.schema+'"')&&pub.includes('manifest["schema"]=="'+M.schema+'"')&&M.schema==="P196_C423_RESIDUAL_FOURTEEN_ORIGINAL156_ACTUAL_V1");
 c("publisher current evidence prefix",pub.includes('PREFIX="'+M.evidence_prefix+'"'));
 c("manifest and workflow joined",w.includes("P196_EXPECTED_MANIFEST_SHA256: "+I.boxes.manifest.pin.sha256));
 c("exact156 rows and170 nodes",P.accepted_members.length===156&&C.nodes.length===170&&R.rows.length===156&&U.eq(P.accepted_members,R.rows));
 c("literal historical155 members",U.eq(O.module_members.slice(0,155),Parent.module_members)&&U.eq(O.historical_original155_members,Parent.module_members));
 c("only actual newly admitted original",U.eq(C.nodes[155],O.new_original_node)&&U.eq(D.audit_only_completion.acceptance,O.original_acceptances[D.audit_only_completion.module].pin));
 const sources=new Set(P.original_order),targets=new Set(P.target_order),nodes=new Map(C.nodes.map(n=>[n.module,n]));
 c("no accepted proof selected",P.target_order.every(m=>!sources.has(m))&&D.completed_acceptances.every(r=>!targets.has(r.module))&&!targets.has(D.audit_only_completion.module));
 c("two repairs eight zero-invocation four new",D.consumed_failures.length===2&&D.retained_unentered.length===8&&D.new_native_sources.length===4);
 let ep=0,full=0,aq=0,pc=0;for(let i=0;i<M.targets.length;i++){
  const r=M.targets[i],s=SP.selected_targets[i],n=nodes.get(r.module);ep+=r.endpoints.length;full+=r.full_explicit_inputs;aq+=r.audit_queries;pc+=r.audit_check_directives;
  c("current selected source contract "+r.module,["module","source","audit","imports"].every(k=>U.eq(r[k],s[k])&&U.eq(r[k],n[k]))&&n.object===null);
  c("current complete source/audit bytes "+r.module,I.raw[r.source.blob]===n.complete_source_raw&&I.raw[r.audit.blob]===n.complete_audit_raw);
  c("current full endpoint count "+r.module,U.eq(r.endpoints,s.endpoints.map(e=>e.qualified_name))&&r.full_explicit_inputs===s.endpoints.reduce((a,e)=>a+e.full_inputs,0));
  c("pending dependencies only "+r.module,U.eq(P.pending_dependencies[r.module],r.imports.filter(m=>targets.has(m))));
 }
 c("exact32 full179 fourteen predicates",ep===32&&full===179&&aq===46&&pc===14);
 c("exact graph edge counts",C.project_edges.length===266&&C.standard_import_edges.length===41);
 c("single original archive and312 identities",R.archives.length===1&&R.archives[0].parts.length===11&&R.archive_wire_bytes===43591484&&P.counts.source_object_identities===312);
 c("all original caps/frozen leaves literal",U.eq(M.limits,I.prior_limits)&&U.eq(M.function_reuse,I.prior_functions)&&w.includes("timeout-minutes: 185")&&w.includes("timeout-minutes: 300"));
 const opaque=new Set(R.archives[0].parts.map(p=>p.blob));for(const p of M.files)c("runtime file "+p.path,opaque.has(p.blob)?I.raw[p.blob]===undefined:typeof I.raw[p.blob]==="string"&&U.git(I.raw[p.blob])===p.blob&&U.bytes(I.raw[p.blob])===p.bytes&&U.sha256(I.raw[p.blob])===p.sha256);
 const actualPaths=w.split("    paths:\n")[1].split("permissions:\n")[0].split("\n").filter(l=>l.startsWith("      - ")).map(l=>l.slice(9,-1)),expected=[I.boxes.runner.pin.path.slice(0,-11)+"**",...M.targets.flatMap(r=>[r.source.path,r.audit.path]),".github/workflows/serotine94-c382-future-sixth.yml"];
 c("only exact30 current source/control triggers",U.eq(actualPaths,expected));
 c("exact prepared tree and runtime identities",T.diff.counts.ADD===32&&T.diff.counts.MOD===1&&T.diff.counts.DEL===0&&T.pin_checks.length===128&&T.pin_checks.every(x=>x.pass)&&U.eq(T.manifest,I.boxes.manifest.pin)&&U.eq(T.workflow,I.boxes.workflow.pin));
 c("whole restoration source and caller not executed",I.native_invocations===0&&I.old_validator_reexecution===0&&I.python_execution===0);
 return{schema:"P196_C423_CURRENT14_FINAL_AUTHOR_BINDING_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",checks,count:checks.length,failures:checks.filter(x=>!x.pass),scope,raw_runtime_files:M.files.length-opaque.size,opaque_parts_metadata_only:opaque.size,old_validator_reexecution:0,metadata_constructor_reexecution:0,python_execution:0,native_invocations:0,ref_mutations:0,p196:"UNRESOLVED"};
}
