function validateCurrentRemaining9(input,U){
  const checks=[],check=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(label,a,b)=>check(label,U.eq(a,b));
  const J=input.json,{manifest:M,plan:P,dispatch:D,context:C,catalog:CAT,source_plan:S,routes:R,bindings:B,restoration_map:RM,owner:O,prior_context:OLD,prior_manifest:OM,prior_source_plan:OS,sparse:SP,acceptance_basis:AB,tree_readback:T,controller_inverse:CI,helper_inverse:HI,workflow_inverse:WI,current_file_index:FI,scheduler:SC,postcheck:PC}=J;
  const raw=p=>input.raw_by_blob[p.blob],id=p=>({blob:p.blob||p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const pointer=(v,p)=>p.slice(1).split("/").reduce((a,k)=>a[k.replace(/~1/g,"/").replace(/~0/g,"~")],v);
  const pending=new Set(M.targets.map(r=>r.module)),nodes=new Map(C.nodes.map(n=>[n.module,n])),oldNodes=new Map(OLD.nodes.map(n=>[n.module,n]));
  eq("current manifest scope",M.scope,{target_modules:9,theorem_endpoints:19,full_explicit_inputs:131,import_only_originals:153});
  check("current manifest schema",M.schema==="P196_C432_M1_NINE_ORIGINAL153_ACTUAL_V1");
  eq("runtime unchanged",M.runtime,OM.runtime);eq("strict limits unchanged",M.limits,OM.limits);eq("four verification leaf authority unchanged",M.function_reuse,OM.function_reuse);
  check("accepted stages forbidden",M.accepted_provider_rebuilds===0&&M.accepted_provider_replays===0&&M.unknown_source_attempts_restarted===0);
  const names=M.targets.map(r=>r.module);
  for(const [label,order]of Object.entries({dispatch:D.selected_order,plan:P.target_order,context:C.pending_modules,source_plan:S.target_order,catalog:CAT.targets.map(r=>r.module)}))eq(label+" exact target order",order,names);
  eq("exact graph counts",C.counts,{nodes:162,originals:153,pending:9,project_edges:257,standard_edges:22,endpoint_queries:19,full_explicit_inputs:131});
  check("no holes",C.holes.length===0&&C.nodes.length===162&&nodes.size===162);
  for(const [label,order]of Object.entries({plan:P.original_order,accepted:P.accepted_order,routes:R.original_order,source_plan:S.original_order,ready:RM.selected_original_order}))eq(label+" original order",order,C.selected_original_order);
  check("source originals disjoint",C.selected_original_order.every(m=>!pending.has(m))&&names.every(m=>!O.selected_original_order.includes(m)));
  eq("original rows are exact plan rows",R.rows,P.accepted_members);check("selected rows count",R.rows.length===153);
  for(const key of ["source_plan","source_context","source_catalog","restoration_routes","source_restoration_map"]){eq(key+" plan manifest",P[key],M[key]);eq(key+" dispatch manifest",D[key],M[key]);}
  eq("selected materializer",P.materializer,M.materializer);eq("selected bindings",P.transport_metadata_bindings,M.transport_metadata_bindings);
  eq("routes context pin",R.source_context,M.source_context);eq("routes map pin",R.source_restoration_map,M.source_restoration_map);
  eq("dispatch original authority",D.actual_original199_projection,R.authority_projection);eq("map original authority",RM.original199_authority,R.authority_projection);eq("context original authority",C.current_original199_authority,R.authority_projection);
  eq("authority current pin",M.current199_projection,R.authority_projection);
  eq("whole old195 nodes preserved",O.provider_nodes.slice(0,195),O.historical_original195_nodes);
  check("whole199 count",O.provider_nodes.length===199&&O.module_members.length===199&&O.selected_original_order.length===199&&O.historical_original195_prefix_count===195);
  eq("whole original order",O.selected_original_order,O.provider_nodes.map(n=>n.module));
  eq("four current admission appendices",O.selected_original_order.slice(195),O.accepted_members.map(r=>r.module));
  eq("four acceptance records literal",RM.current4_original_acceptances_literal,O.original_acceptances);
  eq("all current acceptance pins",R.current_acceptances,Object.fromEntries(Object.entries(O.original_acceptances).map(([m,a])=>[m,a.pin])));
  eq("bindings acceptance pins",B.current_acceptances,R.current_acceptances);
  eq("all old24 outside prior selection retained",RM.retained_unselected_original24_members_literal,O.retained_unselected_original24_members);
  const outside=O.module_members.filter(r=>!C.selected_original_order.includes(r.module));
  eq("all current46 unselected originals retained",RM.current_unselected_original46_members_literal,outside);check("current unselected46 count",outside.length===46);
  eq("historical13 qualifications unchanged",RM.historical13_qualifications_and_routes_literal,O.historical13_routes_literal);
  eq("routes historical13 qualifications unchanged",R.historical13_qualifications_and_routes_literal,O.historical13_routes_literal);
  eq("bindings historical13 qualifications unchanged",B.historical13_qualifications_and_routes_literal,O.historical13_routes_literal);
  for(const [field,ofield]of [["original199_qualification_literal","qualification"],["original199_historical_qualification_literal","historical_qualification"],["original199_parent_historical_qualification_literal","parent_historical_qualification"]])eq("literal "+field,RM[field],O[ofield]);
  eq("selected archive descriptor",R.archives,[O.archive]);eq("plan archives",P.original_archives,R.archives);eq("binding archives",B.archives,R.archives);eq("ready archives",RM.current_archive_descriptors_literal,R.archives);
  const expectedCounts={originals:153,source_object_members:306,archive_originals:153,historical_originals:0,historical_trace_null:126,historical_trace_absent:27,source_node_trace_null:16,source_node_trace_absent:137};
  eq("exact restoration counts",R.counts,expectedCounts);eq("binding counts",B.counts,expectedCounts);eq("ready counts",RM.counts,expectedCounts);
  eq("one archive allocation",R.archive_member_counts,{[O.archive.id]:153});eq("ready archive allocation",RM.selected_archive_original_counts,R.archive_member_counts);
  check("current original archive identity",O.archive.id==="c431-m1m0-thirteen-original-run52904467838-1"&&O.archive.bytes===50114180&&O.archive.sha256==="b397d1454a29b4aa60d0fb926ddb439dce6f8d02bfabf40c35210bd97893da83"&&O.archive.parts.length===12);
  let traces=0,nodeTraces=0;const members=new Set(),oldOriginal=new Set(OLD.selected_original_order);
  for(let i=0;i<R.rows.length;i++){
    const r=R.rows[i],n=nodes.get(r.module),label="original "+i+" "+r.module;
    check(label+" unique original module",r.module===C.selected_original_order[i]&&!pending.has(r.module));
    eq(label+" complete node selector",pointer(C,r.literal_context_selector),n);
    eq(label+" complete owner node",O.provider_nodes[r.route.original_owner_index],n);
    eq(label+" complete member",pointer(O,r.provider_selector),r.complete_member_record);
    eq(label+" complete original record",pointer(O,r.original_record_selector),n.original_record);
    eq(label+" original imports",r.imports,n.imports);
    eq(label+" route map source",pointer(RM,r.route.ready_map_selector).source_route,r.route.source_route);
    eq(label+" route map object",pointer(RM,r.route.ready_map_selector).object_route,r.route.object_route);
    eq(label+" exact binding row",B.rows[i],Object.fromEntries(["module","literal_context_selector","provider","provider_selector","original_record_authority","original_record_selector","trace_field_present","source_node_trace_field_present","route"].map(k=>[k,r[k]])));
    check(label+" original trace presence",r.trace_field_present===Object.hasOwn(n.original_record,"trace"));
    check(label+" node trace presence",r.source_node_trace_field_present===Object.hasOwn(n,"trace"));
    if(r.trace_field_present){traces++;eq(label+" original null trace",r.trace_field_value,null);eq(label+" literal null trace",r.trace,n.original_record.trace);}else check(label+" absent original trace fields",!Object.hasOwn(r,"trace")&&!Object.hasOwn(r,"trace_field_value"));
    if(r.source_node_trace_field_present){nodeTraces++;eq(label+" node null trace",r.source_node_trace_field_value,n.trace);}else check(label+" absent node trace value",!Object.hasOwn(r,"source_node_trace_field_value"));
    for(const kind of ["source","object"]){
      eq(label+" "+kind+" node identity",id(r[kind]),id(n[kind]));
      eq(label+" "+kind+" complete member",r[kind],r.complete_member_record[kind]);
      eq(label+" "+kind+" route member",r[kind],r.route[kind+"_member"]);
      eq(label+" "+kind+" actual output index",id(r[kind]),id(FI.files[r[kind].member]));
      check(label+" "+kind+" exact archive",r[kind].archive_id===O.archive.id);
      check(label+" "+kind+" unique member",!members.has(r[kind].member));members.add(r[kind].member);
      if(oldOriginal.has(r.module))eq(label+" "+kind+" historical identity",id(n[kind]),id(oldNodes.get(r.module)[kind]));
    }
  }
  check("literal trace totals",traces===126&&nodeTraces===16&&members.size===306);
  const reached=new Set(),active=new Set(),order=[],holes=[];function visit(m){if(reached.has(m))return;if(active.has(m)){holes.push("cycle:"+m);return;}const n=nodes.get(m);if(!n){holes.push(m);return;}active.add(m);for(const dep of n.imports){if(nodes.has(dep))visit(dep);else if(!["Lean","Std","Init"].includes(dep.split(".")[0]))holes.push(dep);}active.delete(m);reached.add(m);order.push(m);}
  names.forEach(visit);check("independent closure has no holes",holes.length===0);eq("independent closure nodes",[...reached].sort(),[...nodes.keys()].sort());eq("independent topological traversal",order,C.topological_order);
  const edges=order.flatMap(m=>nodes.get(m).imports.filter(d=>nodes.has(d)).map(d=>[m,d])),std=order.flatMap(m=>nodes.get(m).imports.filter(d=>!nodes.has(d)).map(d=>[m,d]));
  eq("independent project edges",edges,C.project_edges);eq("independent standard edges",std,C.standard_import_edges);
  check("minimal counts recomputed",reached.size===162&&edges.length===257&&std.length===22&&reached.size-pending.size===153);
  eq("minimal graph order",P.minimal_target_closure.topological_order,order);eq("minimal plan edges",P.minimal_target_closure.edges,edges);eq("minimal plan standard edges",P.minimal_target_closure.standard_edges,std);
  const sourceOrder=new Map(S.selected_targets.map(t=>[t.module,t])),oldTargets=new Map(OM.targets.map(t=>[t.module,t])),oldSources=new Map(OS.selected_targets.map(t=>[t.module,t]));
  let endpointCount=0,fullCount=0,predicateCount=0;
  for(let i=0;i<M.targets.length;i++){
    const t=M.targets[i],s=sourceOrder.get(t.module),a=CAT.targets[i],n=nodes.get(t.module),old=oldTargets.get(t.module),label="target "+i+" "+t.module;
    eq(label+" source pin",t.source,s.source);eq(label+" audit pin",t.audit,s.audit);eq(label+" unchanged audit",t.audit,old.audit);eq(label+" source catalog identity",id(t.source),id(a.source));
    eq(label+" source node identity",id(t.source),id(n.source));eq(label+" imports",t.imports,n.imports);eq(label+" imports unchanged",t.imports,old.imports);
    eq(label+" public endpoint names",t.endpoints,old.endpoints);eq(label+" full counts",t.full_explicit_inputs,old.full_explicit_inputs);
    eq(label+" complete source",raw(t.source),s.complete_source_raw);eq(label+" node source",raw(t.source),n.complete_source_raw);eq(label+" catalog source",raw(t.source),a.complete_source_raw);
    eq(label+" complete audit",raw(t.audit),s.complete_audit_raw);eq(label+" catalog audit",raw(t.audit),a.complete_audit_raw);
    eq(label+" endpoint arities",s.endpoints,oldSources.get(t.module).endpoints);
    eq(label+" source catalog order",s.source_catalog_selector,"/targets/"+i);
    eq(label+" pending imports",s.pending_dependencies,t.imports.filter(d=>pending.has(d)));
    eq(label+" plan pending imports",P.pending_dependencies[t.module],s.pending_dependencies);
    const audits=raw(t.audit),examples=(audits.match(/^example\b/gm)||[]).length,queries=(audits.match(/^#print axioms /gm)||[]).length,pred=(audits.match(/^#check\b/gm)||[]).length;
    check(label+" exact audit declarations",examples===t.audit_examples&&queries===t.endpoints.length&&pred===t.predicate_checks&&examples+pred===t.audit_queries);
    endpointCount+=t.endpoints.length;fullCount+=t.full_explicit_inputs;predicateCount+=pred;
    check(label+" target object absent",n.object===undefined||n.object===null);
  }
  check("whole endpoint audit scope",endpointCount===19&&fullCount===131&&predicateCount===11);
  eq("exact repair authorities",D.current_repair_authorities,C.exact_repairs);eq("catalog repair authorities",CAT.measured_repair_authorities,C.exact_repairs);eq("source repair authorities",S.measured_repair_authorities,C.exact_repairs);
  eq("prior run request order",SC.requested_targets,OM.targets.map(t=>t.module));eq("remaining original selection",names,SC.requested_targets.filter(m=>!SC.accepted_modules.includes(m)));
  eq("original accepted partition",SC.accepted_modules,D.completed_acceptances.map(r=>r.module));eq("original failed partition",SC.failed_modules,D.consumed_failures.map(r=>r.module));eq("original skipped partition",SC.skipped_modules,D.preceding_zero_invocation_skips.map(r=>r.module));
  check("original actual counts",SC.accepted_modules.length===4&&SC.failed_modules.length===2&&SC.skipped_modules.length===7&&SC.accepted_endpoint_count===10&&SC.accepted_full_explicit_inputs===81);
  check("prior intake postcheck",PC.status==="passed"&&PC.selected_original_count===171);
  const selectedAdmissions=D.completed_acceptances.filter(a=>a.selected_for_current_restoration).map(a=>a.module);
  eq("two required current originals",selectedAdmissions,["P196.Direct196Nongrowth.COneNineTenSixteenFiveExclusion","P196.Direct196Nongrowth.COneNineFiveFourteenElevenTwoEighteenOrdered"]);
  for(const a of D.completed_acceptances){const r=JSON.parse(raw(a.acceptance)),label="completed "+a.module;check(label+" excluded",!pending.has(a.module));check(label+" current subset indicator",a.selected_for_current_restoration===C.selected_original_order.includes(a.module));eq(label+" whole original receipt",r,O.original_acceptances[a.module].complete_record);check(label+" all strict stages",r.status==="passed"&&r.same_object_preserved===true);eq(label+" original source",id(r.source),id(a.source));eq(label+" original object",{bytes:a.object.bytes,sha256:a.object.sha256},r.object);eq(label+" original endpoint names",r.endpoints,a.endpoints);}
  for(const f of D.consumed_failures){const label="repair "+f.module,t=M.targets.find(t=>t.module===f.module),r=JSON.parse(raw(f.compile.receipt));eq(label+" original source",f.old_source,oldTargets.get(f.module).source);eq(label+" new source",f.new_source,t.source);check(label+" distinct bytes",f.old_source.blob!==f.new_source.blob);eq(label+" original failure",JSON.parse(raw(f.failure.pin)),f.failure.record);eq(label+" actual strict receipt",r,f.compile.record);check(label+" compile failed",r.status==="failed"&&r.returncode!==0);check(label+" exact original log",U.bytes(raw(f.compile.log))===r.log_bytes&&U.sha256(raw(f.compile.log))===r.log_sha256);eq(label+" selected source peer",f.repair.source,t.source);check(label+" peer manifest binding",M.source_peers.some(p=>U.eq(p,f.repair.peer)));check(label+" old source reentry rejected",f.old_source_reentry_authorized===false);}
  for(const s of D.preceding_zero_invocation_skips){eq("skip literal target "+s.module,M.targets.find(t=>t.module===s.module),s.old_target);eq("skip original receipt "+s.module,JSON.parse(raw(s.skip.pin)),s.skip.record);check("skip zero invocation "+s.module,s.proof_stage_invocations===0&&s.skip.record.proof_stage_invocations===0);}
  eq("source peers binding",M.source_peers,P.source_peer_authorities);eq("dispatch peers binding",M.source_peers,D.current_source_peers);
  function inverse(label,q){let value=q.complete_before;for(let i=0;i<q.edits.length;i++){const e=q.edits[i];check(label+" forward span "+i,value.slice(e.start,e.start+e.before.length)===e.before);value=value.slice(0,e.start)+e.after+value.slice(e.start+e.before.length);}eq(label+" whole forward",value,q.complete_after);for(let i=q.edits.length-1;i>=0;i--){const e=q.edits[i];check(label+" reverse span "+i,value.slice(e.start,e.start+e.after.length)===e.after);value=value.slice(0,e.start)+e.before+value.slice(e.start+e.after.length);}eq(label+" whole inverse",value,q.complete_before);check(label+" old hash",U.git(q.complete_before)===q.parent.blob&&U.bytes(q.complete_before)===q.parent.bytes&&U.sha256(q.complete_before)===q.parent.sha256);check(label+" current hash",U.git(q.complete_after)===q.selected.blob&&U.bytes(q.complete_after)===q.selected.bytes&&U.sha256(q.complete_after)===q.selected.sha256);}
  inverse("runner",CI.runner);inverse("publisher",CI.publisher);inverse("materializer",HI);inverse("workflow",WI);
  const functions=text=>{const lines=text.split("\n"),out={};for(let i=0;i<lines.length;i++)if(/^def [A-Za-z_]+\(/.test(lines[i])){const name=/^def ([A-Za-z_]+)\(/.exec(lines[i])[1];let j=i+1;while(j<lines.length&&!/^def [A-Za-z_]+\(/.test(lines[j])&&!/^if __name__/.test(lines[j]))j++;out[name]=lines.slice(i,j).join("\n");}return out;};
  const beforeFunctions=functions(CI.runner.complete_before),afterFunctions=functions(CI.runner.complete_after);
  for(const name of Object.keys(beforeFunctions).filter(n=>!["check_dispatch","preflight","restore","collect"].includes(n)))eq("unchanged runner function "+name,afterFunctions[name],beforeFunctions[name]);
  eq("historical transport support literal",HI.complete_before.slice(HI.complete_before.indexOf("def transport_pointer"),HI.complete_before.indexOf("def restore_original171")),HI.complete_after.slice(HI.complete_after.indexOf("def transport_pointer"),HI.complete_after.indexOf("def restore_original153")));
  check("publisher exact current schema",CI.publisher.complete_after.includes('manifest["schema"]=="'+M.schema+'"'));
  check("runner exact current schema",CI.runner.complete_after.includes('MANIFEST["schema"]=="'+M.schema+'"'));
  check("workflow whole manifest hash",WI.complete_after.includes("P196_EXPECTED_MANIFEST_SHA256: "+input.pins.manifest.sha256));
  eq("actual prepared diff",{ADD:T.actual_diff.counts.ADD,MOD:T.actual_diff.counts.MOD,DEL:T.actual_diff.counts.DEL},{ADD:22,MOD:1,DEL:0});
  check("only workflow modified",T.actual_diff.changes.filter(c=>c.kind==="MOD").every(c=>c.path===input.pins.workflow.path));
  for(const p of M.files){const value=raw(p),label="runtime "+p.path;check(label+" bytes",typeof value==="string"&&U.bytes(value)===p.bytes);check(label+" Git blob",typeof value==="string"&&U.git(value)===p.blob);check(label+" SHA256",typeof value==="string"&&U.sha256(value)===p.sha256);const row=T.path_readbacks[p.path];check(label+" actual tree",row&&row.sha===p.blob&&row.type==="blob");}
  eq("sparse acceptance basis",SP.acceptance_files,AB.acceptance_files);check("complete acceptance snapshot",AB.complete_recursive_tree===true&&AB.truncated===false&&AB.acceptance_files.length===141);
  const union=new Set([...M.files.map(p=>p.path),...SP.archive_inputs.map(p=>p.path),...SP.acceptance_files.map(p=>p.path),...SP.administrative_files.map(p=>p.path),SP.manifest_path,SP.workflow_path]);
  eq("exact sparse union",[...union].sort(),SP.checkout_paths);check("sparse current counts",SP.checkout_paths.length===226&&SP.runtime_paths.length===70&&SP.archive_inputs.length===12);
  eq("sparse runtime files",SP.runtime_paths,M.files.map(p=>p.path).sort());eq("workflow sparse path body",WI.complete_after.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].split("\n").filter(l=>l.trim()).map(l=>l.trim().slice(1)),SP.checkout_paths);
  for(const p of [...SP.acceptance_files,...SP.archive_inputs,...SP.administrative_files]){const row=T.path_readbacks[p.path];check("actual sparse identity "+p.path,row&&row.sha===p.blob&&row.type==="blob");}
  eq("workflow source triggers",WI.complete_after.split("    paths:\n")[1].split("permissions:\n")[0].trimEnd().split("\n").map(l=>l.trim().slice(3,-1)),[input.pins.manifest.path.slice(0,input.pins.manifest.path.lastIndexOf("/"))+"/**",...M.targets.flatMap(t=>[t.source.path,t.audit.path]),input.pins.workflow.path]);
  const failed=checks.filter(c=>!c.pass);return {schema:"P196_C432_REMAINING9_CURRENT_AUTHOR_RESULT_V1",status:failed.length?"FAILED":"PASS",counts:{checks:checks.length,pass:checks.length-failed.length,fail:failed.length},checks,current_scope:M.scope,graph_scope:C.counts,prepared_tree:T.prepared_tree,qualification:"New current metadata checker only. Existing source peers, original receipts and completed recovery outputs are consumed as immutable records; no prior checker, Python, AST, codec, Lean or native stage was invoked.",native_actions:0,accepted_proof_stages_reexecuted:0};
}
