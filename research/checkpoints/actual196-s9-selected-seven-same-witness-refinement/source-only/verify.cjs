module.exports = function(x,H){
 const checks=[],failures=[],add=(name,ok,detail={})=>{const r={name,ok:!!ok,...detail};checks.push(r);if(!ok)failures.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob),clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const{source,audit,api,closure,suppliers}=x;
 add("whole source identity",pin(H(source),api.source));add("whole audit identity",pin(H(audit),api.audit));
 add("no forbidden proof placeholders/custom axioms",![source,audit].some(s=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(clean(s))));
 add("only the two exact pending consumer imports",eq(source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7)),closure.direct_imports));
 for(const [i,e]of api.endpoints.entries()){
  const mark="theorem "+e.name,start=source.indexOf(mark),end=source.indexOf(" := by",start),raw=source.slice(start+mark.length,end);
  add("complete public type "+e.name,raw===e.raw_type&&pin(H(raw),e.raw_type_pin)&&H(raw).bytes===[317,347][i]);
  add("complete caller list "+e.name,e.explicit_callers.length===[13,16][i]&&audit.includes("example"+raw+" := by\n  exact "+e.qualified_name+" "+e.explicit_callers.join(" ")));
  add("full imported axiom query "+e.name,audit.includes("#print axioms "+e.qualified_name));
 }
 const bodies=new Map(suppliers.map(s=>[s.module,s.body]));bodies.set(api.module,source);
 for(const s of suppliers)add("whole supplier "+s.module,pin(H(s.body),s.pin));
 for(const d of api.definitions){
  add("complete predicate "+d.name,bodies.get(d.module)?.includes(d.declaration)&&pin(H(d.declaration),d.declaration_pin)&&pin(H(d.body),d.body_pin));
  add("complete predicate imported audit "+d.name,audit.includes("example "+d.parameters+" :\n    "+d.application+" ↔\n"+d.body+" := by\n  rfl"));
 }
 add("all seven original witness predicates unchanged",eq(api.definitions.slice(2),x.original_parent_api.definitions));
 for(const a of api.complete_imported_interfaces)add("complete imported API "+a.name,bodies.get(a.module)?.includes(a.declaration)&&pin(H(a.declaration),a.pin));
 add("no actual witness construction or reselection",!/(actual_six_predecessor|selected_t_step|selected_frontier_step|actual_nine_nine_three_twelve_five_nine_history)/.test(clean(source)));
 add("both supplied records returned by both endpoints",source.includes("exact ⟨keptHistory,keptSelection,refined⟩")&&source.includes("exact ⟨keptHistory,keptSelection,nZero,zero,tSix,sCases⟩"));
 add("cut applied to SAME two-step earlier canonical row",source.includes("actual_dead_seven_impossible (k-1-1) K f (by omega) fCan")&&source.includes("rw [seven]"));
 const before=(b,c,u)=>(b===0&&((3<=u&&u<=6)||(12<=u&&u<=15)))||(b===1&&(u===0||u===3||u===12||(c===1&&u===9)));
 const after=(a,b,c,u)=>{
  if(b===0&&c===0)return a===0?(u===6||(12<=u&&u<=15)):(13<=u&&u<=15);
  if(b===0&&c===1)return(3<=u&&u<=6)||(12<=u&&u<=15);
  if(b===1&&c===0)return u===0||u===3||u===12;
  if(b===1&&c===1)return a===0?u===0:(u===3||u===9||u===12);
  return false;
 };
 const cut=new Set(x.cut_roots.map(w=>w.join(","))),prior=new Set(x.selected_roots.map(w=>w.join(","))),survivors=[],cases=[];
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
  const values=[],bad=[];for(let u=0;u<19;u++){
   const w=[13,5+9*a,6,18-9*a,3,1+5*b+9*c,u],key=w.join(","),want=before(b,c,u)&&!cut.has(key);
   if(want!==after(a,b,c,u))bad.push(u);if(want){values.push(u);survivors.push(w);}
  }cases.push({a,b,c,values});add("complete finite remaining branch "+[a,b,c].join(","),!bad.length,{values,bad});
 }
 add("exact12-of46 removal and34 retained roots",cut.size===12&&prior.size===46&&[...cut].every(k=>prior.has(k))&&survivors.length===34&&survivors.every(w=>prior.has(w.join(","))&&!cut.has(w.join(","))));
 const scalar=[];for(let fUpper=0;fUpper<2;fUpper++)for(let tUpper=0;tUpper<2;tUpper++){
  const n=Math.floor(fUpper/10),u=0,low7=Math.floor((u+1)/10),t=u+15+1+n-10*(low7+1),s=(t+1)%10+(t+tUpper)%10;
  scalar.push({fUpper,tUpper,n,f:u,t,s});
 }
 add("correlated zero branch preserves both upper-seven bits",scalar.every(r=>r.n===0&&r.f===0&&r.t===6&&(r.s===13||r.s===14)),{scalar});
 add("zero result uses the physical frontier reverse equation",source.includes("(folded_carry_transition")&&source.includes("rw [←nEq,zero] at fReverse")&&source.includes("nEq.symm.trans nZero")&&source.includes("next_column_overflow_interior")&&source.includes("folded_emission_no_overflow"));
 const known=new Map(x.original_accepted_rows.map(r=>[r.module,r]));
 add("107 original accepted provider identities unchanged",closure.accepted_providers.length===107&&closure.accepted_providers.every(r=>{const o=known.get(r.module);return o&&pin(r.source,o.source)&&pin(r.object,o.object)&&eq(r.imports,o.imports);}));
 add("all three proof parents remain explicitly pending",closure.pending_dependencies.length===3&&closure.pending_dependencies.every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null&&r.native_status==="NOT_RUN"));
 const map=new Map([...closure.accepted_providers,...closure.pending_dependencies].map(r=>[r.module,r])),active=new Set(),seen=new Set(),holes=[],cycles=[],edges=[];
 function dfs(m){if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=map.get(m);if(!r){holes.push(m);return;}active.add(m);for(const i of r.imports)if(i!=="Std"&&i!=="Lean"){edges.push([m,i]);dfs(i);}active.delete(m);seen.add(m);}closure.direct_imports.forEach(dfs);
 add("complete110-node178-edge dependency-only closure",seen.size===110&&edges.length===178&&!holes.length&&!cycles.length&&eq(edges,closure.graph.edges),{nodes:seen.size,edges:edges.length,holes,cycles});
 return{schema:"root95-s9-same-witness-thin-author-preparation-v1",status:failures.length?"SOURCE_API_OBJECTION":"SOURCE_ONLY_UNCOMPILED_PREPARATION_PASS",passed:checks.filter(r=>r.ok).length,failed:failures.length,checks,failures,cases,survivors,source:H(source),audit:H(audit),native_invocations:0,accepted_provider_replays:0,host_probes:0,ref_mutations:0,p196_resolved:false};
};
