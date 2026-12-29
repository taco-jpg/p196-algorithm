return function checkC55(H,E,I,outputs){
 const J=JSON.stringify,ck=E.ck,eq=(a,b)=>J(a)===J(b),pe=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const P=JSON.parse(I.plan),D=JSON.parse(I.DATA),S=JSON.parse(I.source),O=JSON.parse(I.overlay),A=JSON.parse(I.physicalAdoption),C=JSON.parse(outputs["current/component.json"]),N=JSON.parse(outputs["current/plan.json"]),V=JSON.parse(outputs["current/DATA.json"]),F=JSON.parse(outputs["current/fit.json"]),X=JSON.parse(outputs["current/context-domains.json"]),Q=JSON.parse(outputs["current/count-proof.json"]),oldX=JSON.parse(I.contexts),B=JSON.parse(I.previousComponent);
 const pairs=JSON.parse(outputs["evidence/plan-DATA-whole-pairs.json"]),physicalPairs=JSON.parse(outputs["evidence/physical-whole-pairs.json"]),rows=C.components[0].entries;
 ck("current exact candidate",eq(N.candidate,{commit:A.actual.commit,tree:A.actual.tree})&&eq(V.candidate,N.candidate)&&eq(V.request_template.candidate,N.candidate));
 ck("original record and evidence identities",pe(C.source_context.physical.Root_adoption,H.pin(I.physicalAdoption))&&pe(C.source_context.physical.independent_SOURCE_and_ACTUAL,H.pin(I.physicalPeer))&&pe(C.source_context.physical.complete_independent_evidence,H.pin(I.physicalEvidence))&&pe(C.source_context.accepted_accounting_SOURCE,H.pin(I.baselineSource)));
 ck("current component and carrier alias",C.schema==="p196.complete-union-accounting.component-data.v1"&&C.slot===55&&C.components.length===1&&pe(C.components[0].source,H.pin(I.overlay))&&pe(N.parts.at(-1),H.pin(outputs["current/component.json"])));
 const aliases=V.request_template.inputs,oldAliases=D.request_template.inputs,added=Object.keys(aliases).filter(k=>!Object.hasOwn(oldAliases,k));
 ck("exact three new aliases",added.length===3&&eq(added.sort(),[H.pin(outputs["current/component.json"]).git_blob,H.pin(outputs["current/plan.json"]).git_blob,H.pin(I.overlay).git_blob].sort()));
 for(const[k,v]of Object.entries(oldAliases))ck("retained full old alias "+k,eq(aliases[k],v));
 for(const k of added)ck("new exact descriptor path "+k,aliases[k].file==="objects/"+k+".json"&&aliases[k].identity.git_blob===k);
 ck("selected plan digest joins",pe(V.source_plan,H.pin(outputs["current/plan.json"]))&&pe(V.request_template.plan,H.pin(outputs["current/plan.json"]))&&pe(V.main38_accounting_append.current_plan,H.pin(outputs["current/plan.json"])));
 ck("retained part ordering and52components",N.parts.length===P.parts.length+1&&P.parts.every((p,i)=>eq(p,N.parts[i]))&&N.current_main38_append.preserved_components===52);
 for(const k of Object.keys(P).filter(x=>!["status","candidate","counts","parts"].includes(x)))ck("unchanged prior plan field "+k,eq(P[k],N[k]));
 for(const k of Object.keys(D).filter(x=>!["status","candidate","source_plan","request_template"].includes(x)))ck("unchanged prior DATA field "+k,eq(D[k],V[k]));
 for(const k of Object.keys(D.request_template).filter(x=>!["candidate","plan","inputs"].includes(x)))ck("unchanged prior request field "+k,eq(D.request_template[k],V.request_template[k]));
 const actual=JSON.parse(I.actualEvidence),bodyMap=new Map(actual.all57_complete_current_bodies.map(x=>[x.path,x]));
 const sourceRecords=new Map(S.records.map(x=>[x.path,x])),physicalByAfter=new Map(physicalPairs.pairs.map(p=>[p.after.identity.git_blob,p]));
 const currentPaths=new Set(),folded=new Set(),repoContexts=new Set();
 function apply(raw,hunks,reverse){let current=H.utf8(raw);for(const h of hunks){const at=h.offset,old=H.utf8(h.old),next=H.utf8(h.new);ck("full original/current byte preimage "+reverse+" "+at,Number.isSafeInteger(at)&&at>=0&&at+old.length<=current.length&&old.every((v,i)=>current[at+i]===v));const out=new Uint8Array(current.length-old.length+next.length);out.set(current.slice(0,at));out.set(next,at);out.set(current.slice(at+old.length),at+next.length);current=out;}return current;}
 const bytesEq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 for(const[i,r]of rows.entries()){
  ck("exact row field domain "+i,eq(Object.keys(r).sort(),["path","before","after","policy","immutable","origin","source_to_current","source_pointer"].sort()));
  ck("safe distinct row path "+i,!r.path.startsWith("/")&&!r.path.split("/").some(x=>x===".."||x==="."||x==="")&&!currentPaths.has(r.path)&&!folded.has(r.path.toLowerCase()));currentPaths.add(r.path);folded.add(r.path.toLowerCase());
  const o=O.operations[i],b=bodyMap.get(r.path);
  ck("exact operation pointer and path "+i,r.source_pointer==="/operations/"+i&&o.path===r.path&&!!b);
  ck("complete actual identity "+i,pe(H.pin(b.complete_utf8),r.after)&&r.after.git_blob===o.after.sha&&r.after.mode===o.after.mode&&r.after.bytes===o.after.bytes&&r.after.sha256===o.after.sha256);
  ck("typed preimage exact "+i,o.before===null?r.before===null:r.before.git_blob===o.before.sha&&r.before.bytes===o.before.bytes&&r.before.sha256===o.before.sha256&&r.before.mode===o.before.mode);
  const literal=o.body_role.startsWith("literal-");
  ck("literal historical/current policy "+i,r.policy===(literal?"historical":"live")&&r.immutable===literal);
  if(r.origin){
   const origin=o.repository_origins[0];ck("origin selected only from genuine repository rows "+i,!!origin&&r.origin.commit===origin.commit&&r.origin.tree===origin.tree&&r.origin.path===origin.path&&pe(r.origin.identity,origin.identity)&&r.origin.identity.mode==="100644");repoContexts.add(r.origin.commit);
   if(r.origin.identity.git_blob!==r.after.git_blob){const p=physicalByAfter.get(r.after.git_blob);ck("changed-source exact pair available "+i,!!p&&pe(p.before.identity,r.origin.identity)&&p.after.complete_utf8===b.complete_utf8&&eq(r.source_to_current,p.forward));const inverse=r.source_to_current.slice().reverse().map(x=>({offset:x.offset,old:x.new,new:x.old}));ck("whole original/current inverse "+i,bytesEq(apply(p.before.complete_utf8,r.source_to_current,"forward"),H.utf8(b.complete_utf8))&&bytesEq(apply(b.complete_utf8,inverse,"inverse"),H.utf8(p.before.complete_utf8)));}
   else ck("literal-source inverse empty "+i,eq(r.source_to_current,[])&&pe(r.origin.identity,H.pin(b.complete_utf8)));
  }else ck("unknown native/authored origin preserved null "+i,o.repository_origins.length===0&&eq(r.source_to_current,[]));
  ck("immutable origins remain exact "+i,!r.immutable||r.origin===null||r.origin.identity.git_blob===r.after.git_blob);
 }
 ck("exact57 rows and two Git contexts",rows.length===57&&repoContexts.size===2&&repoContexts.has(P.candidate.commit)&&repoContexts.has("1e1d05bc35b5827abe40bb4c1e04b8230c880ba2"));
 ck("all current source bodies represented",currentPaths.size===bodyMap.size&&[...bodyMap.keys()].every(x=>currentPaths.has(x)));
 ck("53component count and47historical payloads",F.components===53&&rows.filter(x=>x.immutable).length===47&&rows.filter(x=>x.origin===null).length===43);
 ck("preservation source selection unchanged",eq(C.required_worker,B.required_worker)&&eq(N.current_reader_selection,P.current_reader_selection)&&eq(N.reserved_source_correction,P.reserved_source_correction)&&eq(V.final_instantiation,D.final_instantiation));
 ck("pair originals are exact current baseline",pairs.pairs.length===2&&pairs.pairs[0].before.complete_utf8===I.plan&&pairs.pairs[1].before.complete_utf8===I.DATA&&pairs.pairs[0].after.complete_utf8===outputs["current/plan.json"]&&pairs.pairs[1].after.complete_utf8===outputs["current/DATA.json"]&&pairs.forward_spans===12&&pairs.inverse_spans===12);
 pairs.pairs.forEach(p=>E.verifyPair(p));
 ck("physical whole pairs retained",physicalPairs.pairs.length===2&&physicalPairs.forward_spans===2&&physicalPairs.inverse_spans===2&&pe(physicalPairs.source_correspondence,sourceRecords.get("correspondence/complete-text-pairs.json").identity));
 ck("incremental accounting counts derived from typed rows",Q.delta.logical===rows.length&&Q.delta.physical===O.operations.length&&Q.delta.additions===rows.filter(x=>x.before===null).length&&Q.delta.replacements===rows.filter(x=>x.before!==null).length&&Q.delta.net_modified===0&&Q.delta.files===56&&eq(N.counts,Q.after));
 for(const[k,d]of [["change_records",57],["physical_leaf_operations",57],["distinct_changed_paths",56],["additions",56],["replacement_operations",1],["net_modified_paths",0],["candidate_files",56],["retired_source_cut_paths",0],["rename_operations",0]])ck("exact count difference "+k,N.counts[k]-P.counts[k]===d);
 ck("derived census equation",N.counts.candidate_files===18886-3+N.counts.additions&&N.counts.candidate_files===41877&&N.counts.distinct_changed_paths===N.counts.additions+N.counts.net_modified_paths+3);
 ck("inherited acquisition tuples and fixed contexts literal",eq(X.inherited_selected_implicit_tuples,oldX.inherited_selected_implicit_tuples)&&eq(X.current_bootstrap_fixed_commits,oldX.current_bootstrap_fixed_commits)&&X.new_implicit_fallback_tuples.length===0);
 ck("actual bootstrap context set",eq(X.complete_current_bootstrap_selected_commit_domain,[...new Set([...oldX.current_bootstrap_fixed_commits,N.candidate.commit])].sort())&&X.bootstrap_selected_context_count===25&&X.bootstrap_context_limit===40&&X.selected_tuple_limit===512);
 const sizes=Object.values(aliases).map(x=>x.identity.bytes);
 ck("whole selected descriptor measurement",F.aliases===191&&F.parts===52&&F.total_declared_bytes===sizes.reduce((n,x)=>n+x,0)&&F.maximum_declared_input_bytes===Math.max(...sizes)&&F.total_declared_bytes===184984127&&F.incremental_declared_bytes===683556);
 ck("source count and prior C54 preserved",C.source_context.module_domains.modules===14&&C.source_context.module_domains.unchanged_source_bodies===13&&C.source_context.module_domains.changed_source_imports===1&&C.source_context.module_domains.current_module_identity_changes===1&&C.source_context.literal_imported_audits===12&&C.source_context.historical_scope.original29==="UNBOUND");
 for(const[k,v]of Object.entries({per_input_bytes:33554432,aggregate_input_bytes:335544320,aliases:256,components:64,tracked:65536,logical_operations:32768,map_bytes:167772160}))ck("unchanged finite limit "+k,F.limits[k]===v);
 for(const obj of [C,N.current_main38_append,V.main38_accounting_append,F])for(const k of ["final_candidate","final_INPUT","authority","actual_map","actual_runtime"])if(Object.hasOwn(obj,k))ck("pending runtime field "+k,obj[k]===null);
 ck("project and final native results absent",C.native31===null&&C.documentation32===null&&C.source_context.current_project_verification===null&&F.native31===null&&F.docs32===null&&F.complete_map_bytes===null&&F.complete_final_context_fit===null&&X.checkpoint_history.canonical_complete_list===null&&X.checkpoint_history.canonical_complete_count===null);
 return{schema:"p196.accounting.C55.selected-output-checks.v1",status:"PASS_STATIC_ONLY",checks:E.checks,outputs:Object.fromEntries(Object.entries(outputs).map(([k,v])=>[k,H.pin(v)])),Python_executed:false,accounting_executed:false,native_executed:false};
};