"use strict";
return function checkQueue5(I,H){
  const checks=[], ck=(label,pass,detail)=>checks.push({label,pass:!!pass,...(pass?{}:{detail})});
  const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?
    Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const json=a=>JSON.parse(a.body);
  const c=I.current, P=json(c.provider),S=json(c.selection),G=json(c.guard),
    C=json(c.config),M=json(c.input_map),HP=json(c.hosted_plan);
  const before=json(I.draft.providerDraft);
  const sources=["4d26395b9cae139a60713d151d7dd2d7a865fe62",
    "16422e69f0822a7499c2984e4151aedc07a31d27","7678700ee02916cae886774f9051f22d4460f854",
    "269564aa68dd04fa41eeee65cf869d49c9497b2e","0499188e6d515a306c2767f6399a640a2aa480c1"];
  const events=[[1,0,2,1],[1,0,2,1],[3,0,6,3],[2,0,4,2],[2,0,4,2]];
  const dependencies=[[],[sources[0]],[],[],[sources[3]]];
  const stages=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
  for(const [k,a]of Object.entries(c))if(a&&typeof a.body==="string")
    ck("current bytes:"+k,pinEq(H.pin(a.body),a.pin));
  ck("five exact sources",eq(S.targets.map(x=>x.source.git_blob),sources));
  ck("five exact event vectors",eq(S.targets.map(x=>x.events),events));
  ck("two real ordered dependencies",eq(S.targets.map(x=>x.queue_dependencies),dependencies));
  ck("initial96 providers",Object.keys(P.providers).length===96 && P.provider_count===96);
  ck("83 original+13 local",P.original_provider_count===83 && P.local_four_gate_provider_count===13);
  ck("no pending provider",P.pending_provider_count===0 && Object.keys(P.pending_providers).length===0);
  ck("complete101 graph nodes",Object.keys(P.graph).length===101 && P.node_count===101);
  ck("complete179 project edges",Object.values(P.graph).reduce((n,a)=>n+a.length,0)===179 &&
     P.project_import_edges===179);
  ck("graph exact before/after custody",eq(P.graph,before.graph)&&eq(P.topological_order,before.topological_order));
  ck("all93 earlier rows literal",Object.entries(before.providers).every(([m,r])=>eq(r,P.providers[m])));
  for(const [m,r]of Object.entries(before.providers))
    ck("preserved provider:"+m,eq(r,P.providers[m]));
  for(const [m,row]of Object.entries(before.pending_providers))
    for(const key of Object.keys(row))if(!["status","object"].includes(key))
      ck("original promoted public/import field:"+m+":"+key,eq(P.providers[m][key],row[key]));
  const reachable=new Set(),walk=m=>{if(reachable.has(m))return;reachable.add(m);
    for(const n of P.graph[m]||[])walk(n);};
  for(const t of S.targets)walk(t.module);
  ck("all101 nodes reachable",reachable.size===101);
  const positions=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
  for(const [m,imports]of Object.entries(P.graph))
    ck("topological imports:"+m,imports.every(n=>positions[n]<positions[m]));
  ck("no old failed source selected",!Object.values(P.providers).some(r=>
    ["aaa7ab06133679fb256099f5fc4a21eb1324c5bd","41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0"].includes(r.source.git_blob)));
  const excluded=["46a77","d763f5fc1b6482235e14553f21e68b75fb62ddab",
    "00210b496b9558d6cdaabf160ea7ea06b955fde5"];
  ck("unused historical sources absent provider union",
    !Object.values(P.providers).some(r=>excluded.some(x=>r.source.git_blob.startsWith(x))));
  ck("all targets unconsumed in bounded authority",sources.every(s=>!G.consumed_source_ids.includes(s)));
  ck("all targets reserved once",sources.every(s=>G.root_reserved_sources.filter(x=>x===s).length===1));
  ck("bounded882/44 exact",G.consumed_count===882 && new Set(G.consumed_source_ids).size===882 &&
     G.reserved_source_ids.length===44);
  const oldGuard=json(I.oldQueue4.guard);
  ck("original consumed IDs preserved",oldGuard.consumed_source_ids.every(s=>G.consumed_source_ids.includes(s)));
  ck("exact four newly consumed queue4 IDs",eq(G.consumed_source_ids.filter(s=>!oldGuard.consumed_source_ids.includes(s)).sort(),
    ["58c3e67027b8d8d69b2b145c344c428b8ad236c1","f9f5620e824293c164cfd44d2a981e62059ddefd",
     "aaa7ab06133679fb256099f5fc4a21eb1324c5bd","e4d955538e00b1e4865aab7ea369b4d3a8fc05b7"].sort()));
  ck("all original post-basis receipt rows literal",eq(G.post_basis_entries.slice(0,oldGuard.post_basis_entries.length),oldGuard.post_basis_entries));
  ck("original root reservation prefix preserved",eq(G.root_reserved_sources.slice(0,oldGuard.root_reserved_sources.length),
     oldGuard.root_reserved_sources));
  ck("four actual queue4 additions",G.consumed_source_ids.length-oldGuard.consumed_source_ids.length===4);
  ck("all original guard input identities literal",eq(G.inputs,oldGuard.inputs));
  ck("whole original result marked available",G.required_previous_queue4_outcome.complete_result_available===true);
  ck("authority/config provider matrix identical",eq(G.provider_basis,C.provider_basis));
  for(const [m,r]of Object.entries(P.providers))
    ck("current provider pin matrix:"+m,eq(C.provider_basis.providers[m],{source:r.source,object:r.object}));
  ck("disabled no native authorization",[P,S,G,C].every(x=>x.execution_authorized===false) &&
     HP.execution.authorized===false && HP.fresh.independent_adapter_peer===null);
  ck("per-source exact original stages",eq(HP.execution.per_source_gates,stages));
  ck("queue3900/20 and stage600/8GiB/1CPU",S.limits.queue_seconds===3900 &&
     S.limits.max_native_processes===20 && S.limits.per_stage_wall_seconds===600 &&
     S.limits.per_stage_cpu_seconds===600 && S.limits.per_stage_memory_bytes===8589934592 &&
     S.limits.cpu_count===1);
  ck("provider calls and automatic retry forbidden",S.limits.provider_builds===0 &&
     S.limits.provider_replays===0 && S.limits.automatic_source_retry===false &&
     C.automatic_source_retry===false && C.automatic_queue_retry===false);
  ck("selected plan link",pinEq(S.source_closure,c.provider.pin)&&pinEq(C.provider_plan.pin,c.provider.pin));
  ck("selected guard link",pinEq(C.fresh_authority.pin,c.guard.pin));
  ck("selected selection link",pinEq(C.selection.pin,c.selection.pin));
  ck("selected runner link",pinEq(C.adapter_pin,c.runner.pin));
  ck("all13 copied-provider descriptors",Object.keys(C.local_verified_providers).length===13 &&
     Object.values(C.local_verified_providers).every(d=>d.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"));
  ck("map has no pending files",M.pending_files.length===0 && HP.fresh.pending_files.length===0);
  ck("all exact staged files same",eq(M.files,HP.fresh.files));
  ck("file count and512 bound",M.file_count===M.files.length && M.files.length<=512 &&
     HP.staged_input_count_bound.exact_known_rows===M.files.length);
  const paths=new Map();
  for(const r of M.files){
    ck("safe staged path:"+r.path,!paths.has(r.path)&&!r.path.startsWith("/")&&
      !r.path.split("/").some(x=>x==="."||x===".."||x==="")&&r.mode===420&&r.pin.bytes<=16777216);
    paths.set(r.path,r);
  }
  ck("configuration immutable excludes only self",
    eq(C.immutable_inputs,M.files.filter(x=>x.path!=="CONFIG.local.json").map(r=>({path:r.path,pin:r.pin}))));
  for(const [name,a]of Object.entries({config:c.config,guard:c.guard,input_map:c.input_map,
      selection:c.selection,provider_plan:c.provider,adapter:c.runner,policy:c.policy,
      authority:c.authority,finalizer:c.finalizer}))
    ck("hosted exact field:"+name,pinEq(HP.fresh[name],a.pin));
  ck("exact five pure programs",eq(HP.preflight.counts,[14,8,22]) &&
    HP.preflight.transport_count===10 && HP.preflight.queue3_context_count===14);
  ck("exact queue test source",pinEq(HP.preflight.queue_pin,c.tests.pin));
  ck("exact transport test source",pinEq(HP.preflight.transport_pin,c.transport_tests.pin));
  ck("fixed complete staged count fixture",c.transport_tests.body.includes(
    "self.assertEqual(len(rows),"+M.files.length+")"));
  ck("new512/513 boundary fixture retained",c.transport_tests.body.includes('while len(ceiling["fresh"]["files"])<512:') &&
    c.transport_tests.body.includes('overflow.json') && c.controller.body.includes("1<=len(files)<=512"));
  ck("original archive/hydration bounds literal",eq(HP.hydration_limits,json(I.draft.hostedDraft).hydration_limits) &&
     eq(HP.original_artifact,json(I.draft.hostedDraft).original_artifact));
  ck("immutable object-media transport contract",eq(HP.staged_input_transport,json(I.draft.hostedDraft).staged_input_transport));
  ck("actual current controller PLAN pin",c.controller.body.includes("PLAN_PIN="+JSON.stringify(c.hosted_plan.pin)));
  ck("actual current workflow controller pin",c.workflow.body.includes("CONTROLLER_PIN="+JSON.stringify(c.controller.pin)));
  for(let index=0;index<S.targets.length;index++){
    const row=S.targets[index],t=I.targets[row.module],spec=json(t.spec),old=json(t.plan);
    const target=old.targets.find(x=>x.module===row.module);
    ck("target exact source/full/imported:"+row.module,
      pinEq(row.source,t.source.pin)&&pinEq(row.full,t.audit.pin)&&pinEq(row.imported,t.imported_axiom.pin));
    ck("target original plan tuple:"+row.module,target&&pinEq(target.source,row.source)&&
      pinEq(target.audit,row.full)&&pinEq(target.imported_audit,row.imported));
    ck("target spec literal:"+row.module,eq(spec,row.spec)&&spec.enabled===false);
    ck("target stage contract:"+row.module,spec.required_leaf_stage_count===4&&eq(spec.required_leaf_stage_order,stages));
    ck("target descriptor complete:"+row.module,eq(Object.keys(row.files).sort(),
      ["audit","imported_axiom","peer","plan","source","spec"]));
    const namespace=target.query_names[0].split(".").slice(0,-1).join(".");
    for(const kind of ["source","audit","imported_axiom"]){
      const a=t[kind],commands=a.body.split(/\r?\n/).filter(l=>l.trimStart().startsWith("#"));
      const queries=commands.map(line=>{const m=/^#(check|print axioms) ([A-Za-z0-9_.]+)$/.exec(line);
        return m?[m[1]==="check"?"check":"axioms",m[2].includes(".")?m[2]:namespace+"."+m[2]]:null;});
      const imports=[...a.body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
      ck("target whole pin:"+row.module+":"+kind,pinEq(H.pin(a.body),row.files[kind].pin));
      ck("target literal commands:"+row.module+":"+kind,eq(commands,spec[kind+"_commands"]));
      ck("target literal queries:"+row.module+":"+kind,eq(queries,spec[kind+"_queries"]));
      ck("target literal imports:"+row.module+":"+kind,eq(imports,spec[kind+"_imports"]));
    }
    ck("target full literal declaration count:"+row.module,
      [...t.audit.body.matchAll(/^example\b/gm)].length===spec.literal_declarations);
    const peer=json(t.peer),selected=peer.selected;
    ck("target peer exact schema/status:"+row.module,peer.schema===row.source_peer_schema&&peer.status===row.source_peer_status);
    ck("target peer zero findings:"+row.module,(peer.failed??peer.failures)===0);
    for(const [a,b]of [["source","source"],["full","audit"],["imported","imported_axiom"],["plan","plan"]])
      ck("target peer selected identity:"+row.module+":"+a,pinEq(selected[a],t[b].pin));
  }
  const Q=json(I.oldQueue4.result),oldS=json(I.oldQueue4.selection),
    oldP=json(I.oldQueue4.provider_plan),base=json(I.oldQueue4.evidence.queue_ready);
  ck("original queue4 same89 providers",Object.keys(oldP.providers).length===89 &&
    Object.entries(oldP.providers).every(([m,r])=>eq(P.providers[m],r)));
  ck("original queue4 base89/193",base.provider_count===89&&base.context_files.length===193&&
    base.restored_accepted_objects.length===89&&base.promoted.length===0);
  ck("original queue4 partial accounting",Q.native_processes===13&&Q.provider_builds===0&&
    Q.provider_replays===0&&Q.final_shared_integrity_errors.length===0&&
    Q.qualified_accepted_sources.length===3);
  for(const index of [0,1,4]){
    const row=oldS.targets[index],s=row.source.git_blob,d=C.local_verified_providers[row.module],
      ev=I.oldQueue4.evidence,r=json(ev[s+"/report"]),ready=json(ev[s+"/ready"]),
      done=json(ev[s+"/completion"]),prom=json(ev[s+"/promotion"]);
    const prior=Q.promotions.filter(p=>oldS.targets.findIndex(t=>t.source.git_blob===p.source.git_blob)<index);
    ck("q4 descriptor27roles:"+s,Object.keys(d.files).length===27);
    ck("q4 descriptor pins:"+s,pinEq(d.source,row.source)&&pinEq(d.object,prom.authority.object));
    ck("q4 exact raw qualified row:"+s,eq(P.providers[row.module],json(I.oldQueue4.rows[row.module])));
    ck("q4 original per-leaf context:"+s,ready.provider_count===89+prior.length&&
      ready.context_files.length===193+prior.length&&eq(ready.promoted,prior));
    ck("q4 original runtimes unchanged:"+s,eq(ready.runtime_records,base.runtime_records)&&base.runtime_records.length===1497);
    ck("q4 report four stages:"+s,r.stages.length===4&&eq(r.stages.map(x=>x.kind),stages));
    ck("q4 events:"+s,eq(r.stages.map(x=>x.query_outputs||0),row.events));
    ck("q4 report accepted without new provider calls:"+s,r.modules.length===1&&r.modules[0].accepted===true&&
      r.p196_verification_subprocesses_started===4&&r.accepted_provider_replays_started===0&&
      r.accepted_source_recompilations_started===0&&r.accepted_provider_stage_reruns_started===0);
    ck("q4 original completion report:"+s,pinEq(done.result,ev[s+"/report"].pin));
    ck("q4 original promotion authority:"+s,pinEq(prom.authority.report,ev[s+"/report"].pin)&&
      pinEq(prom.authority.completion,ev[s+"/completion"].pin)&&
      pinEq(prom.authority.source_consumption,ev[s+"/source_consumption"].pin));
    for(let i=0;i<4;i++)ck("q4 original stage pin:"+s+":"+stages[i],
      r.stages[i].log.bytes===ev[s+"/stage_"+stages[i]].pin.bytes&&
      r.stages[i].log.sha256===ev[s+"/stage_"+stages[i]].pin.sha256&&
      r.stages[i].effective_limits.cpu_count===1&&r.stages[i].effective_limits.cpu_seconds===600&&
      r.stages[i].effective_limits.memory_bytes===8589934592);
    const pairs=new Map(ready.restored_accepted_objects.map(x=>[x.module,x]));
    for(const [m,old]of Object.entries(oldP.providers)){
      const got=pairs.get(m);
      ck("q4 exact original source/object pair:"+s+":"+m,got&&
        got.source_git_blob===old.source.git_blob&&got.source_identity.bytes===old.source.bytes&&
        got.source_identity.sha256===old.source.sha256&&got.source_identity.permissions===292&&
        got.object_git_blob===old.object.git_blob&&got.bytes===old.object.bytes&&
        got.sha256===old.object.sha256&&got.permissions===292&&got.provider_compilation_or_replay===false);
    }
    for(const [role,item]of Object.entries(d.files))
      ck("q4 descriptor staged input:"+s+":"+role,paths.has(item.path)&&pinEq(paths.get(item.path).pin,item.pin));
    ck("q4 accepted objects reported/published only:"+s,
      r.generated_objects_preserved.length===1&&r.generated_objects_preserved[0].component_accepted===true&&
      r.generated_objects_preserved[0].logical_git_blob===d.object.git_blob&&
      r.generated_objects_preserved[0].bytes===d.object.bytes&&
      r.generated_objects_preserved[0].sha256===d.object.sha256);
  }
  return {schema:"P196_QUEUE5_EXACT_AUTHOR_COMPARISON_RESULT_V1",
    status:checks.every(x=>x.pass)?"PASS_DISABLED_EXACT_CONTROL_COMPARISONS":"FAIL",
    checks:checks.length,failed:checks.filter(x=>!x.pass).length,results:checks,
    python:"NOT_RUN",native_calls:0,provider_replays:0,binary_object_fetches:0,
    scope:"Source/text/metadata comparisons only. Prior standalone1302 and exact-authority211 results remain separately reused; original native gates are evidence, not rerun."};
};
