function build(I,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const same=(a,b)=>eq(stable(a),stable(b));
 const planKeys=["lateOne_plan","firstbit_plan","oldX_plan","physical_plan"];
 const rows={},origins={},kinds={},variants=[],shared=[];
 for(const key of planKeys){
  const p=JSON.parse(I.plans[key]),targets=Array.isArray(p.targets)?p.targets:Object.values(p.targets);
  const groups=[["provider",p.providers],["pending",p.pending_providers||{}],["target",Object.fromEntries(targets.map(r=>[r.module,r]))]];
  for(const[kind,table]of groups)for(const[m,row]of Object.entries(table)){
   if(!rows[m]){rows[m]=row;kinds[m]=kind==="provider"?"provider":"pending";origins[m]={plan:key,kind};}
   else if(same(rows[m],row)){shared.push({module:m,selected:origins[m],other:{plan:key,kind},whole_literal:true});}
   else {
    if(!same(rows[m].source,row.source)||!same(rows[m].audit,row.audit)||!same(rows[m].imports,row.imports)||!same(rows[m].object,row.object))throw Error("source/API conflict "+m);
    variants.push({module:m,selected_origin:origins[m],selected_row:rows[m],other_origin:{plan:key,kind},other_row:row,qualification:"Whole custody/status variants retained; identical source, full audit, imports, and object metadata. Neither is promoted to native acceptance."});
   }
  }
 }
 const im=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const targetSpecs=[
  ["core","BCase100SixthFifteenReturn",["previous_four_nine_fifteen_five_eleven_sixth"],["ThirteenFiveNineFifteenSixthAt","FourNineFifteenFiveElevenSixthAt"]],
  ["thin","BSixteenEightFourZeroCase100SixthFifteen",["actual_sixteen_eight_four_zero_late_sixth_fifteen"],["LateOneCaseSixthFifteenAt"]]
 ];
 const targets=targetSpecs.map(([k,n,th,defs])=>({module:"P196.Direct196Overflow."+n,imports:im(I.sources[k]),source:H.pin(I.sources[k]),audit:H.pin(I.sources[k+"Audit"]),imported_audit:H.pin(I.sources[k+"Imported"]),theorem_endpoints:th.map(x=>"Direct196Overflow."+n+"."+x),definition_endpoints:defs.map(x=>"Direct196Overflow."+n+"."+x),full_theorem_count:th.length,definition_count:defs.length,object:null,status:"SOURCE_ONLY_UNCOMPILED"}));
 for(const t of targets){if(rows[t.module])throw Error("target collision");rows[t.module]=t;kinds[t.module]="target";}
 const standards=["Lean","Std"],seen=new Set(),active=new Set(),order=[];
 function visit(m){if(standards.includes(m)||seen.has(m))return;if(active.has(m))throw Error("cycle "+m);if(!rows[m])throw Error("missing "+m);active.add(m);for(const d of rows[m].imports)visit(d);active.delete(m);seen.add(m);order.push(m);}
 for(const t of targets)visit(t.module);
 const graph=Object.fromEntries(order.map(m=>[m,rows[m].imports]));
 const providers=Object.fromEntries(order.filter(m=>kinds[m]==="provider").map(m=>[m,rows[m]]));
 const pending=Object.fromEntries(order.filter(m=>kinds[m]==="pending").map(m=>[m,rows[m]]));
 const coreSeen=new Set();function reach(m){if(standards.includes(m)||coreSeen.has(m))return;coreSeen.add(m);for(const d of graph[m])reach(d);}reach(targets[0].module);
 const L=JSON.parse(I.plans.lateOne_plan);
 return {schema:"p196.case100.sixth15.same-history-source-plan.v1",status:"SOURCE_ONLY_UNCOMPILED",
 providers,pending_providers:pending,targets,graph,topological_order:order,standard_roots:standards,
 inherited_source_provider_count:Object.keys(providers).length,accepted_object_provider_count:Object.values(providers).filter(r=>r.object).length,historical_source_rows_with_null_object_metadata:Object.values(providers).filter(r=>!r.object).length,
 pending_provider_count:Object.keys(pending).length,target_count:targets.length,node_count:order.length,project_import_edges:Object.values(graph).flat().filter(m=>!standards.includes(m)).length,
 minimal_target_closures:Object.fromEntries([[targets[0].module,[...coreSeen].sort()],[targets[1].module,[...seen].sort()]]),
 literal_parent_plans:Object.fromEntries(planKeys.map(k=>[k,H.pin(I.plans[k])])),row_origins:origins,shared_whole_rows:shared,new_pending_metadata_variants:variants,
 inherited_pending_metadata_variants:L.pending_metadata_variants,inherited_standard_root_reconciliation:L.standard_root_projection_reconciliation,inherited_source_review_corrections:L.source_review_corrections,
 omitted_union_nodes:Object.keys(rows).filter(m=>!seen.has(m)),source_or_object_conflicts:[],
 qualification:"Exact inherited source graph. All original provider rows and historical/null-object qualifications remain literal. Pending parent targets remain pending. The new core uses an explicit original-X reverse carry; only the thin original late109 caller derives that carry without a new hypothesis. No native or proof acceptance is inferred.",
 native_actions:0,provider_rebuilds:0,provider_replays:0,object_acquisitions:0,provider_restorations:0,ref_mutations:0};
}return build;