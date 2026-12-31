function(I,U){
  const results=[];function ck(name,ok,detail){results.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});}
  const eq=(a,b)=>U.eq(a,b);const data=k=>JSON.parse(I[k].raw);
  for(const [key,b] of Object.entries(I)){if(!b||!b.pin||typeof b.raw!=="string")throw Error("input "+key);ck("input."+key+".bytes",U.bytes(b.raw)===b.pin.bytes);ck("input."+key+".sha256",U.sha256(b.raw)===b.pin.sha256);ck("input."+key+".git",U.git(b.raw)===b.pin.blob);}
  const M=data("manifest"),P=data("plan"),C=data("context"),R=data("routes"),B=data("bindings"),S=data("source_plan"),D=data("dispatch"),G=data("registry"),A=data("projection167"),O=data("parent165"),H=data("prior_context"),HP=data("prior_plan"),OM=data("prior_manifest"),OS=data("prior_source_plan"),IDX=data("original_index");
  ck("schema.exact",M.schema==="P196_C425_MZERO_FIVE_ORIGINAL111_ACTUAL_V1");
  ck("schema.publisher",I.publisher.raw.includes('manifest["schema"]=="'+M.schema+'"'));
  ck("schema.runner",I.runner.raw.includes('MANIFEST["schema"]=="'+M.schema+'"'));
  ck("scope",eq(M.scope,{target_modules:5,theorem_endpoints:10,full_explicit_inputs:70,import_only_originals:111}));
  ck("targets.all",eq(M.targets,P.targets)&&eq(M.targets,G.targets));
  ck("scope.registry",eq(G.scope,M.scope)&&eq(D.scope,M.scope));
  ck("scope.graph",eq(C.counts,S.scope)&&eq(C.counts,{nodes:116,originals:111,pending:5,project_edges:188,standard_import_edges:12,theorem_endpoints:10,full_explicit_inputs:70,predicate_checks:1}));
  const targetNames=M.targets.map(t=>t.module),originalNames=P.accepted_members.map(r=>r.module),nodes=new Map(C.nodes.map(n=>[n.module,n]));
  ck("names.targets",eq(P.target_order,targetNames)&&eq(S.target_order,targetNames)&&eq(D.selected_order,targetNames));
  ck("names.originals",eq(P.original_order,originalNames)&&eq(S.original_order,originalNames)&&eq(R.original_order,originalNames));
  ck("nodes.count.unique",nodes.size===116&&C.nodes.length===116);
  ck("originals.count",originalNames.length===111&&new Set(originalNames).size===111);
  ck("originals.targets.disjoint",targetNames.every(m=>!originalNames.includes(m)));
  ck("originals.currentAuthorityCount",A.selected_original_order.length===167&&A.module_members.length===167);
  ck("originals.parentCount",O.selected_original_order.length===165&&O.module_members.length===165);
  ck("originals.literal165nodes",eq(A.historical_original165_nodes,H.nodes.slice(0,165)));
  ck("originals.literal165members",eq(A.historical_original165_members,HP.accepted_members));
  ck("originals.previousPin",eq(A.previous_original165_projection,I.parent165.pin));
  ck("originals.priorContextPin",eq(A.original165_source_context,I.prior_context.pin));
  ck("originals.new2OutsideSubset",A.accepted_members.length===2&&A.accepted_members.every(n=>!originalNames.includes(n.module)&&!targetNames.includes(n.module)));
  ck("originals.inheritedAcceptances",eq(A.inherited_original_acceptances,{...O.inherited_original_acceptances,...O.original_acceptances}));
  for(const key of ["historical_qualification","extra_original_qualification","one_six_reuse","current_EightSeven_cross_run_qualification","current_original165_qualification"])ck("qualification."+key,eq(C[key],H[key]));
  ck("qualification.current167",eq(C.current_original167_qualification,A.qualification)&&eq(R.qualification,A.qualification));
  ck("qualification.parentHistorical",eq(C.current_original167_parent_historical_qualification,A.parent_historical_qualification)&&eq(R.parent_historical_qualification,A.parent_historical_qualification));
  ck("archive.literal",eq(R.archives,[A.archive])&&eq(B.archive,A.archive)&&eq(P.original_archives,[A.archive]));
  ck("archive.original",A.archive.id==="c424-residual-five-original-run52878264422-1"&&A.archive.bytes===45411144&&A.archive.parts.length===11);
  ck("archive.index",IDX.source_commit===A.archive.source_commit&&IDX.run_id===A.archive.run_id&&IDX.attempt===A.archive.attempt);
  ck("rows.literal",eq(P.accepted_members,R.rows)&&B.rows.length===111);
  let tn=0,sn=0,bytesS=0,bytesO=0;const members=new Set(),ownerIdx=new Set();
  const id=x=>{if(!x||typeof x!=="object")return null;const r={bytes:x.bytes,sha256:x.sha256};if("blob"in x)r.blob=x.blob;if("git_blob"in x)r.blob=x.git_blob;return r;};
  const matches=(a,b)=>{const x=id(a),y=id(b);return x&&y&&Object.entries(x).every(([k,v])=>y[k]===v);};
  for(let i=0;i<111;i++){
    const r=R.rows[i],n=nodes.get(r.module),oi=r.original_owner_index,h=A.historical_original165_nodes[oi],member=A.module_members[oi],authority=n.original_record,prefix="row."+i+"."+r.module;
    ck(prefix+".owner",Number.isInteger(oi)&&oi>=0&&oi<165&&!ownerIdx.has(oi)&&A.selected_original_order[oi]===r.module);ownerIdx.add(oi);
    ck(prefix+".nodeLiteral",eq(n,h)&&eq(C.nodes[i],n));
    ck(prefix+".selectors",r.literal_context_selector==="/nodes/"+i&&C.original_source_selectors[r.module]===r.literal_context_selector&&C.original_owner_indices[r.module]===oi&&r.provider_selector==="/module_members/"+oi&&r.original_record_selector==="/historical_original165_nodes/"+oi+"/original_record");
    ck(prefix+".authorityPin",eq(r.provider,I.projection167.pin)&&eq(r.original_record_authority,I.projection167.pin));
    ck(prefix+".memberLiteral",eq(r.complete_member_record,member));
    ck(prefix+".imports",eq(n.imports,r.imports)&&eq(n.imports,A.imports[r.module]));
    ck(prefix+".binding",eq(B.rows[i],Object.fromEntries(["module","literal_context_selector","original_owner_index","provider","provider_selector","original_record_authority","original_record_selector"].map(k=>[k,r[k]]))));
    ck(prefix+".tracePresence",r.trace_field_present===Object.hasOwn(authority,"trace")&&r.source_node_trace_field_present===Object.hasOwn(n,"trace")&&Object.hasOwn(member,"trace")===r.trace_field_present);
    if(r.trace_field_present){tn++;ck(prefix+".traceNull",r.trace_field_value===null&&authority.trace===null&&member.trace===null);}else ck(prefix+".traceAbsent",!Object.hasOwn(r,"trace_field_value"));
    if(r.source_node_trace_field_present){sn++;ck(prefix+".nodeTraceNull",r.source_node_trace_field_value===null&&n.trace===null);}else ck(prefix+".nodeTraceAbsent",!Object.hasOwn(r,"source_node_trace_field_value"));
    for(const kind of ["source","object"]){
      let a=authority[kind];
      if(r.module==="P196.Actual196FourteenSourceEighteenOneGrowingModes")a=authority.complete_selected_original[kind];
      if(["P196.Actual196FourteenSourceEighteenOneNongrowing","P196.Actual196FourteenSourceEighteenNongrowingReturn"].includes(r.module))a=authority[kind+"_pin"];
      if(r.module==="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction")a=authority[kind==="source"?"source":"original_object"];
      ck(prefix+"."+kind+".historicalIdentity",matches(a,r[kind])&&matches(n[kind],r[kind]));
      ck(prefix+"."+kind+".currentIdentity",eq(id(member[kind]),id(r[kind]))&&typeof r[kind].blob==="string");
      ck(prefix+"."+kind+".route",r.route.kind==="existing_archive_member"&&r.route.archive_id===A.archive.id&&eq(r.route[kind+"_member"],r[kind])&&eq(member[kind],r[kind]));
      const expected="target-work/"+(kind==="source"?"sources/":"objects/")+r.module.replaceAll(".","/")+(kind==="source"?".lean":".olean");
      ck(prefix+"."+kind+".member",r[kind].member===expected&&!members.has(expected)&&eq(id(IDX.files[expected]),id(r[kind])));
      members.add(expected);if(kind==="source")bytesS+=r[kind].bytes;else bytesO+=r[kind].bytes;
    }
  }
  ck("trace.counts",tn===107&&sn===4&&R.historical_trace_null===107&&R.historical_trace_absent===4&&R.source_node_trace_null===4&&R.source_node_trace_absent===107);
  ck("member.counts",members.size===222&&B.source_object_identities===222&&B.count===111);
  ck("member.bytes",bytesS===R.source_bytes&&bytesO===R.object_bytes&&bytesS===P.counts.original_source_bytes&&bytesO===P.counts.original_object_bytes);
  ck("route.noSpecial",eq(R.route_counts,{existing_archive_member:111})&&B.archive_only===true&&B.special_original_count===0&&eq(R.historical_object_git_absent,[])&&eq(B.historical_object_git_absent,[]));
  const imports=Object.fromEntries(C.nodes.map(n=>[n.module,n.imports])),reached=new Set(),active=new Set(),external=new Set();
  function visit(m){if(reached.has(m))return; if(active.has(m)||!imports[m])throw Error("graph "+m);active.add(m);for(const d of imports[m]){if(d.startsWith("P196."))visit(d);else external.add(d);}active.delete(m);reached.add(m);}
  targetNames.forEach(visit);
  ck("graph.minimal",reached.size===116&&[...reached].every(m=>nodes.has(m))&&eq(P.minimal_target_closure.topological_order,C.topological_order));
  const edges=C.topological_order.flatMap(m=>imports[m].filter(d=>d.startsWith("P196.")).map(d=>[m,d])),standard=C.topological_order.flatMap(m=>imports[m].filter(d=>!d.startsWith("P196.")).map(d=>[m,d]));
  ck("graph.edges",edges.length===188&&eq(edges,C.project_edges)&&eq(edges,P.minimal_target_closure.edges));
  ck("graph.standard",standard.length===12&&eq(standard,C.standard_import_edges)&&external.size===2);
  const positions=Object.fromEntries(C.topological_order.map((m,i)=>[m,i]));
  ck("graph.topology",edges.every(([m,d])=>positions[d]<positions[m]));
  ck("graph.originalsNeverPending",originalNames.every(m=>imports[m].every(d=>!targetNames.includes(d))));
  let ep=0,full=0,examples=0,checks=0,expanded=0;
  for(let i=0;i<5;i++){
    const t=M.targets[i],s=S.selected_targets[i],n=nodes.get(t.module),prefix="target."+i;
    for(const k of ["module","source","audit","imports"])ck(prefix+"."+k,eq(t[k],s[k])&&eq(t[k],n[k]));
    ck(prefix+".absentObject",n.object===null||n.object===undefined);
    ck(prefix+".rawSource",U.git(n.complete_source_raw)===t.source.blob&&U.sha256(n.complete_source_raw)===t.source.sha256&&U.bytes(n.complete_source_raw)===t.source.bytes);
    ck(prefix+".rawAudit",n.complete_audit_raw===s.complete_audit_raw&&U.git(n.complete_audit_raw)===t.audit.blob&&U.bytes(n.complete_audit_raw)===t.audit.bytes&&U.sha256(n.complete_audit_raw)===t.audit.sha256);
    ck(prefix+".endpoints",eq(t.endpoints,s.endpoints.map(x=>x.qualified_name))&&s.endpoints.every(x=>n.complete_source_raw.includes(x.header)));
    ck(prefix+".full",t.full_explicit_inputs===s.endpoints.reduce((a,x)=>a+x.full_inputs,0));
    ck(prefix+".imports",eq(n.complete_source_raw.split("\n").filter(x=>/^import\s/.test(x)).map(x=>x.trim().split(/\s+/)[1]),t.imports));
    ck(prefix+".auditImport",eq(n.complete_audit_raw.split("\n").filter(x=>/^import\s/.test(x)).map(x=>x.trim().split(/\s+/)[1]),[t.module]));
    const qs=[...n.complete_audit_raw.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    ck(prefix+".axioms",qs.length===t.endpoints.length&&qs.every((q,j)=>q===t.endpoints[j]||q===t.endpoints[j].split(".").at(-1)));
    const ex=(n.complete_audit_raw.match(/^example\b/gm)||[]).length,ch=(n.complete_audit_raw.match(/^#check\b/gm)||[]).length;
    ck(prefix+".auditForms",ex===t.audit_examples&&ch===t.audit_check_directives&&ex+ch===t.audit_queries&&t.theorem_examples===t.endpoints.length);
    ck(prefix+".pending",eq(s.pending_dependencies,t.imports.filter(d=>targetNames.includes(d)))&&eq(P.pending_dependencies[t.module],s.pending_dependencies));
    ck(prefix+".retiredExcluded",!/\bactual_common_older_history\b/.test(n.complete_source_raw)&&!/\b(sorry|admit)\b/.test(n.complete_source_raw));
    ep+=t.endpoints.length;full+=t.full_explicit_inputs;examples+=ex;checks+=ch;expanded+=t.expanded_theorem_examples||0;
  }
  ck("totals.exact",ep===10&&full===70&&examples===12&&checks===1&&expanded===2);
  ck("auditform",eq(M.audit_form,{theorem_examples:10,expanded_theorem_examples:2,predicate_examples:0,predicate_check_directives:1,total_predicate_checks:1,example_declarations:12,check_directives:1,total_type_elaborations:13,axiom_queries:10}));
  ck("dispatch.partition",D.completed_acceptances.length===2&&D.consumed_failures.length===1&&D.retained_unentered.length===2&&D.new_native_sources.length===2);
  ck("dispatch.acceptedConserved",eq(D.completed_acceptances.map(x=>x.module),A.accepted_members.map(x=>x.module))&&D.completed_acceptances.every(x=>x.restore_only===true&&x.selected_for_current_restoration===false&&!targetNames.includes(x.module)));
  ck("dispatch.acceptedPins",D.completed_acceptances.every(x=>eq(x.acceptance,A.original_acceptances[x.module].pin)));
  ck("dispatch.consumed",D.consumed_failures.every(x=>x.source.blob!==x.selected_source.blob&&eq(x.selected_source,M.targets.find(t=>t.module===x.module).source)));
  ck("dispatch.priorIdentity",D.prior_original_run.source_commit==="4950874ef3c06134ddf38e359b0326cc696146f3"&&D.prior_original_run.run_id==="52878264422"&&D.prior_original_run.evidence_commit==="0fc6dfb06d3513a293ffd79edf82754313c5219b");
  ck("dispatch.freshOrder",eq(targetNames.slice(0,2),D.new_native_sources.map(x=>x.module))&&D.new_native_sources.every(x=>x.proof_stage_invocations===0&&!A.selected_original_order.includes(x.module)));
  ck("frozen.functions",eq(M.function_reuse,OM.function_reuse));
  ck("frozen.runtime",eq(M.runtime,OM.runtime)&&eq(M.limits,OM.limits));
  ck("frozen.base",M.base_commit===OM.base_commit&&M.finite_branch===OM.finite_branch);
  ck("frozen.budgets",M.execution_budget.seconds_per_action===1200&&M.execution_budget.gate_minutes===185&&M.execution_budget.job_minutes===300);
  ck("peers.current",eq(M.source_peers,P.source_peer_authorities)&&eq(M.source_peers,D.current_source_peers)&&eq(M.source_peers,S.source_peers));
  ck("runtime.subsetCount",I.runner.raw.includes('len(originals)==111')&&I.runner.raw.includes('restore_original111()'));
  ck("runtime.restoreBeforePending",I.runner.raw.indexOf('preflight();restore_original111()')<I.runner.raw.indexOf('data=exact(row["source"]);dest=module_path(SOURCES,row["module"],".lean")'));
  ck("runtime.freshAcceptanceScan",I.runner.raw.includes("preflight();")&&I.runner.raw.includes("fresh_acceptance_scan()")&&I.runner.raw.includes("restore it instead of reexecuting it"));
  ck("runtime.publisherLease",I.publisher.raw.includes("push")&&I.publisher.raw.includes(M.finite_branch)&&!I.publisher.raw.includes("--force"));
  const inverse=data("controller_inverse");
  for(const entry of inverse.entries){let back=entry.selected_raw;for(const x of [...entry.edits].reverse()){ck("inverse."+entry.kind+"."+x.label+"."+x.offset,back.slice(x.offset,x.offset+x.after.length)===x.after);back=back.slice(0,x.offset)+x.before+back.slice(x.offset+x.after.length);}ck("inverse."+entry.kind+".whole",back===entry.previous_raw&&U.git(entry.selected_raw)===entry.selected.blob&&U.git(entry.previous_raw)===entry.previous.blob);}
  const hinv=data("helper_inverse");let back=hinv.selected_raw;for(const x of [...hinv.edits].reverse()){ck("inverse.helper."+x.label,back.slice(x.offset,x.offset+x.after.length)===x.after);back=back.slice(0,x.offset)+x.before+back.slice(x.offset+x.after.length);}ck("inverse.helper.whole",back===hinv.previous_raw&&U.git(hinv.selected_raw)===I.helper.pin.blob);
  const files=new Map(M.files.map(p=>[p.path,p]));ck("manifest.uniqueFiles",files.size===M.files.length);
  for(const key of ["input_plan","source_plan","source_context","restoration_routes","materializer","transport_metadata_bindings","publisher_source","dispatch_ledger","source_handoff"])ck("manifest.ref."+key,eq(files.get(M[key].path),M[key]));
  for(const t of M.targets)for(const kind of ["source","audit"])ck("manifest.target."+t.name+"."+kind,eq(files.get(t[kind].path),t[kind]));
  for(const p of M.source_peers)ck("manifest.peer."+p.blob,eq(files.get(p.path),p));
  ck("workflow.manifest",I.workflow.raw.includes(M.schema)===false&&I.workflow.raw.includes(I.manifest.pin.sha256));
  ck("workflow.packet",I.workflow.raw.includes(I.manifest.pin.path.replace(/\/gate_manifest\.json$/,"")));
  ck("workflow.helper",I.workflow.raw.includes('"restore_original111.py"'));
  ck("workflow.full70",I.workflow.raw.includes('acceptance["full_explicit_audit_arguments"]==70'));
  ck("workflow.native5",I.workflow.raw.includes('acceptance["fresh_target_compilations"]==acceptance["fresh_target_official_replays"]==acceptance["fresh_target_imported_audit_processes"]==5'));
  ck("workflow.sources",M.targets.every(t=>I.workflow.raw.includes("'"+t.source.path+"'")&&I.workflow.raw.includes("'"+t.audit.path+"'")));
  ck("workflow.noOldAcceptedTriggers",OM.targets.filter(t=>A.accepted_members.some(n=>n.module===t.module)).every(t=>!I.workflow.raw.includes("'"+t.source.path+"'")));
  ck("workflow.caps",I.workflow.raw.includes("timeout-minutes: 185")&&I.workflow.raw.includes("timeout-minutes: 300")&&I.workflow.raw.includes("cancel-in-progress: false"));
  return {schema:"P196_C425_MZERO_FIVE_CURRENT_AUTHOR_CHECK_V1",author:"Root94/native_execution",status:results.every(x=>x.pass)?"PASS":"FAIL",checks:results.length,passed:results.filter(x=>x.pass).length,failures:results.filter(x=>!x.pass),results,qualification:"New current static metadata and literal code checks only. No Python AST, source proof, archive payload, codec, prior validator, native invocation or ref mutation. BP transport and Root whole-controller reviews are separate.",native_actions:0,p196:"UNRESOLVED"};
}
