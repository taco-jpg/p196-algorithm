return function checkSelectedSPlan(B) {
  "use strict";
  const H=new Function(B.hash_helper)(),rows=[];
  const check=(id,pass,details=null)=>rows.push({id,pass:!!pass,details});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinMatches=(text,p)=>{const q=H.pin(text);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
  const P=JSON.parse(B.plan),U=JSON.parse(B.parent_union),S=JSON.parse(B.original_s_plan),
    I=JSON.parse(B.terminal_inputs),E=JSON.parse(B.existing_collection);
  const M="P196.Direct196Overflow.BFiveTwelveTenTwelveNineSelected";
  const expected={plan:"67c0dc509a3d984f3c66d645bf55a1a1ed27d323",parent_union:"74550873d85107098f96b59460e48f9bdae56028",original_s_plan:"0d6901716ea2687b48301fdf91f5580a605d6bf6",terminal_inputs:"abb663608ab12f888ac51341328fb37a15e04cf7",existing_collection:"80effdab3f974b48a25b2ebcb4b73bf6922b77de",source:"6a733a679e773b2a9facdd9f9bdd52183594b262",audit:"e1b926045cf8934f529c8598913b0f4f42c89e10",core_source:"332563611212074d5fdc9751ef9cbd7e7d663b70",small_source:"25dfc298d2739d177638908b9dcd599709498be4"};
  for(const[k,v]of Object.entries(expected))check("whole-input:"+k,H.pin(B[k]).git_blob===v,H.pin(B[k]));
  check("all-parent-providers-literal",eq(P.providers,U.providers));
  for(const[k,v]of Object.entries(S.providers))check("original124-row:"+k,eq(P.providers[k],v));
  check("original124-count",Object.keys(S.providers).length===124);
  check("only-original-four-pending",Object.keys(P.pending_providers).length===4);
  for(const[k,v]of Object.entries(U.pending_providers))check("old-pending-literal:"+k,eq(P.pending_providers[k],v));
  for(const t of U.targets)check("former-target-pending-literal:"+t.module,eq(P.pending_providers[t.module],t));
  check("new-target-count",P.targets.length===1&&P.targets[0].module===M);
  check("new-target-source",pinMatches(B.source,P.targets[0].source));
  check("new-target-audit",pinMatches(B.audit,P.targets[0].audit));
  check("new-target-public-counts",P.targets[0].full_theorem_count===1&&P.targets[0].definition_count===1);
  check("new-target-no-object",P.targets[0].object===null&&P.targets[0].status==="SOURCE_ONLY_UNCOMPILED");
  check("new-target-imports",eq(P.targets[0].imports,["P196.Direct196Overflow.BFiveTwelveTenTwelveNineReturn","P196.DigitCarry.TerminalNineGrowingCylinders"]));
  check("historical-qualification-literal",eq(P.historical_authority_provenance,U.historical_authority_provenance)&&P.object_metadata_qualification===U.object_metadata_qualification);
  check("original-standard-roots",eq(P.standard_roots,U.standard_roots));
  const extra=Object.keys(P.providers).filter(k=>!S.providers[k]);
  check("additional21-null-objects",extra.length===21&&extra.every(k=>P.providers[k].object===null&&P.providers[k].authority.canonical_object_pool_admission_claimed===false));
  check("counts145-4-1",P.accepted_provider_count===145&&P.pending_provider_count===4&&P.target_count===1&&P.node_count===150&&P.project_import_edges===225);
  check("honest-custody-counts",eq(P.provider_custody_counts,{original_env_accepted_rows:124,additional_historical_source_rows_with_null_objects:21,source_compatible_historical_rows:145,new_acceptances:0}));
  for(const[k,v]of Object.entries(U.graph))check("inherited-graph-literal:"+k,eq(P.graph[k],v));
  check("new-graph-only-one-node",Object.keys(P.graph).length===Object.keys(U.graph).length+1&&eq(P.graph[M],P.targets[0].imports));
  const sourceBodies={};
  for(const[k,v]of Object.entries(E.provider_sources))sourceBodies[k]=v;
  for(const[k,v]of Object.entries(I.actual_provider_sources)){
    if(sourceBodies[k])check("shared-source-body:"+k,sourceBodies[k]===v.body);
    sourceBodies[k]=v.body;
  }
  for(const t of I.pending_target_inputs)sourceBodies[t.module]=t.source.body;
  sourceBodies["P196.Direct196Overflow.BFiveTwelveTenTwelveNineReturn"]=B.core_source;
  sourceBodies["P196.Direct196Overflow.BTwoSixteenSmallThird"]=B.small_source;
  sourceBodies[M]=B.source;
  const selectedRows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(t=>[t.module,t]))};
  const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  for(const[k,r]of Object.entries(selectedRows)){
    const body=sourceBodies[k];
    check("complete-source-present:"+k,typeof body==="string");
    if(typeof body!=="string")continue;
    check("complete-source-pin:"+k,pinMatches(body,r.source));
    check("actual-imports:"+k,eq(imports(body),r.imports)&&eq(P.graph[k],r.imports));
  }
  const visited=new Set(),active=new Set(),external=new Set(),order=[];
  function visit(k){
    if(!k.startsWith("P196.")){external.add(k);return;}
    if(active.has(k))throw Error("IMPORT_CYCLE:"+k);
    if(visited.has(k))return;
    if(!P.graph[k])throw Error("MISSING_IMPORT:"+k);
    active.add(k);
    for(const d of P.graph[k])visit(d);
    active.delete(k);visited.add(k);order.push(k);
  }
  visit(M);
  check("all150-reachable",visited.size===150&&eq([...visited].sort(),Object.keys(P.graph).sort()));
  check("only-standard-external-roots",eq([...external].sort(),P.standard_roots.slice().sort()));
  check("exact225-project-edges",Object.values(P.graph).flat().filter(x=>x.startsWith("P196.")).length===225);
  const topo=P.topological_order,index=new Map(topo.map((x,i)=>[x,i]));
  check("complete-unique-topology",topo.length===150&&index.size===150&&eq(topo.slice(0,-1),U.topological_order)&&topo.at(-1)===M);
  check("topological-all-edges",Object.entries(P.graph).every(([k,ds])=>ds.filter(x=>x.startsWith("P196.")).every(d=>index.get(d)<index.get(k))));
  check("no-execution",["native_actions","accepted_proof_replays","object_reads","provider_restorations","host_actions","ref_actions"].every(k=>P[k]===0));
  return {schema:"p196.selected-S.literal-plan-checks.v1",status:rows.every(r=>r.pass)?"PASS_SOURCE_PLAN_NATIVE_PENDING":"FINDINGS",pass_count:rows.filter(r=>r.pass).length,fail_count:rows.filter(r=>!r.pass).length,rows,failed:rows.filter(r=>!r.pass),actual_nodes:visited.size,actual_project_edges:Object.values(P.graph).flat().filter(x=>x.startsWith("P196.")).length,qualified_historical_source_rows:145,complete_old_accepted_rows:124,additional_null_object_rows:21,pending_source_modules:4,target_count:1,source_body_checks:150,qualification:"New exact-source plan only. No Lean/proof/native/provider/object execution or new acceptance. All original rows and historical pending/unknown-object qualifications are retained."};
};