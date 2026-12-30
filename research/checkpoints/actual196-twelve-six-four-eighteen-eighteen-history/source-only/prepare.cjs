module.exports = function prepare(input,H){
 const {source,audit,api,rows,suppliers,closure,known_accepted,accepted_parent_receipt,original_plumbing,scope}=input;
 const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob);
 const key=w=>w.join(","),norm=xs=>[...new Set(xs.map(key))].sort();
 const sourceClean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 test("entire_source_and_audit_pins",pin(H(source),api.source)&&pin(H(audit),api.audit));
 test("source_only_and_original_toolchain",source.includes("SOURCE_ONLY_UNCOMPILED")&&scope.lean_version==="4.19.0");
 test("no_proof_escape_or_custom_axiom",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by)\b/.test(sourceClean+" "+audit));
 test("two_public_endpoints",api.endpoints.length===2&&(source.match(/^theorem /gm)||[]).length===2);
 for(const e of api.endpoints){
   test("full_type:"+e.local_name,pin(H(e.raw_type),e.raw_type_pin)&&source.includes(e.declaration+" := by")&&e.arguments.length===6&&audit.includes("example"+e.raw_type+" := by\n  exact "+e.local_name+" "+e.arguments.join(" ")));
   test("axiom_audit:"+e.local_name,audit.includes("#print axioms "+e.name));
 }
 const def=api.definition.text,defBody=def.split(" : Prop :=\n")[1];
 test("complete_incoming_predicate",H(def).bytes===1569&&pin(H(def),api.definition.pin)&&source.includes(def)&&audit.includes("IncomingHistory k W digits ↔\n"+defBody+" := Iff.rfl"));
 test("three_original_ng_contracts",(def.match(/EighteenTwelveTwelveNineFifthAncestry\.SameNongrowingFiveStep/g)||[]).length===3&&def.includes("k W digits p W [12,6,4,18,18] [6,3,2,9,9]")&&def.includes("(k-1) W p r W [6,3,2,9,9] [3,1,11,9,9]")&&def.includes("(k-2) W r s W [3,1,11,9,9] [1,10,15,9,4+5*v]"));
 test("same_growing_source_full_map_and_clocks",def.includes("Canonical (orbit 196 (k-3)) s W")&&def.includes("Canonical (orbit 196 (k-4)) t K")&&def.includes("nextWidth (columnSum t K) K=W")&&def.includes("(∀ i, i<W → nextColumns (columnSum t K) K i=columnSum s W i)")&&def.includes("7≤K ∧ K+1=W"));
 test("all_five_independent_bits_and_physical_n",def.includes("v<2 ∧ a<2 ∧ b<2 ∧ c<2 ∧ n<2")&&source.includes("let n := DecimalDigits.carry q (K-5)")&&def.includes("=[0,1,1,a,b,c]")&&def.includes("=[1,1,a,b,c,n]"));
 test("actual_age_and_width_not_extra_assumptions",api.endpoints.every(e=>!e.raw_type.includes("5≤k")&&!e.raw_type.includes("8≤W)"))&&def.includes("8≤W ∧ 5≤k")&&source.includes("actual_width_four_positive (k-4) K t"));
 test("actual_ng_plumbing_literal_reuse",source.includes(original_plumbing));
 test("generic_constructor_preserves_whole_parent",source.includes("exact ⟨⟨pcan,equal,width,join,zero,current4,previous4,relation4⟩,\n    word,selected,relation5⟩")&&source.includes("nongrowing_prefix\n    (columnSum previous K) K 4")&&source.includes("nongrowing_prefix\n    (columnSum previous K) K 5"));
 for(const par of api.complete_inherited_predicates){
   const sup=suppliers.find(x=>x.module===par.module);
   test("complete_accepted_parent:"+par.module,!!sup&&sup.body.includes(par.declaration)&&pin(H(par.declaration),par.pin));
 }
 for(const sup of suppliers)test("whole_accepted_supplier:"+sup.key,pin(H(sup.body),sup.pin));
 for(const intf of api.complete_imported_interfaces){
   const sup=suppliers.find(x=>x.module===intf.module);
   test("whole_imported_header:"+intf.name,!!sup&&sup.body.includes(intf.declaration)&&pin(sup.pin,intf.source));
 }
 const parent=JSON.parse(accepted_parent_receipt),pr=closure.providers.find(x=>x.module===parent.module);
 test("original_parent_acceptance_receipt",H(accepted_parent_receipt).git_blob==="34b5c92f76cb49b67ffe5979e4e96d9b049c2183"&&parent.status==="COMPILE_REPLAY_FULL_AUDIT_PASS"&&pin(pr.source,parent.source)&&pin(pr.object,parent.object));
 const known=new Map(known_accepted.map(x=>[x.module,x]));
 test("all_107_exact_accepted_pairs",closure.providers.length===107&&closure.providers.every(x=>{const old=known.get(x.module);return !!old&&pin(x.source,old.source)&&pin(x.object,old.object)&&same(x.imports,old.imports);}));
 const by=new Map(closure.providers.map(x=>[x.module,x])),seen=new Set(),active=new Set(),holes=[],cycles=[];
 function walk(m){if(["Lean","Std","Init"].includes(m)||/^(Lean|Std|Init)\./.test(m))return;if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;seen.add(m);const r=by.get(m);if(!r){holes.push(m);return;}active.add(m);r.imports.forEach(walk);active.delete(m);}
 closure.direct_imports.forEach(walk);
 test("complete_import_closure_zero_pending",seen.size===107&&holes.length===0&&cycles.length===0&&closure.pending_dependency_count===0&&closure.holes.length===0&&same(closure.direct_imports,[parent.module]));
 test("only_original_accepted_module_import",(source.match(/^import .+$/gm)||[]).join("\n")==="import "+parent.module);
 function inverse(target){
  let ng=[{w:[],lo:0,hi:0}];
  for(const y of target){const next=[];for(const s of ng)for(let q=0;q<=18;q++)for(let r=0;r<2;r++)
    if(Math.floor((q+r)/10)===s.hi&&(q+s.lo)%10+(q+r)%10===y)next.push({w:[...s.w,q],lo:Math.floor((q+s.lo)/10),hi:r});
    ng=next;}
  let grow=[];
  if(target.length&&target[0]>=1&&target[0]<=10){
    const first=target[0]<=9?target[0]+9:9;grow=[{w:[first],lo:Math.floor(first/10),hi:1,prev:first}];
    for(const y of target.slice(1)){const next=[];for(const s of grow)for(let q=0;q<=18;q++)for(let r=0;r<2;r++)
      if(Math.floor((s.prev+r)/10)===s.hi&&(q+s.lo)%10+(s.prev+r)%10===y)next.push({w:[...s.w,q],lo:Math.floor((q+s.lo)/10),hi:r,prev:q});
      grow=next;}
    grow=grow.filter(s=>[0,1].some(r=>Math.floor((s.prev+r)/10)===s.hi));
  }
  return {nongrowing:ng.filter(s=>(s.w[0]??0)>0).map(s=>s.w),growing:grow.map(s=>s.w)};
 }
 for(const row of rows){const actual=inverse(row.target);
  test("independent_complete_inverse:"+key(row.target),same(norm(actual.nongrowing),norm(row.nongrowing))&&same(norm(actual.growing),norm(row.growing))&&same(norm([...actual.nongrowing,...actual.growing]),norm(row.all)),{ng:row.nongrowing.length,g:row.growing.length});
 }
 const rowMap=new Map(rows.map(r=>[key(r.target),r]));
 const dead=[[1,10,15,1,12],[1,10,15,4,2],[1,10,15,9,1],[1,10,15,4,4]];
 test("all_rejected_ng_alternatives_reach_exact_dead_leaves",dead.every(w=>rowMap.get(key(w)).all.length===0)&&same(rowMap.get("3,1,11,4,4").all,[[1,10,15,1,12]])&&same(rowMap.get("3,1,11,9,4").all,[[1,10,15,4,2],[1,10,15,9,1]]));
 test("prior_leaf_credited",scope.reuse.some(x=>x.kind==="previous_finite_leaf"&&same(x.word,[1,10,15,9,1])));
 for(let v=0;v<2;v++){
  const family=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)family.push([10,18,6+9*a,3+9*b,1+5*v+9*c]);
  const row=rowMap.get(key([1,10,15,9,4+5*v]));
  test("exact_full_growing_family_v"+v,row.nongrowing.length===0&&same(norm(row.growing),norm(family)));
 }
 const ports=[];
 for(let v=0;v<2;v++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let n=0;n<2;n++){
   const q=[10,18,6+9*a,3+9*b,1+5*v+9*c],lo=[0,1,1,a,b,c],hi=[1,1,a,b,c,n],target=[1,10,15,9,4+5*v];
   const carry=q.every((x,i)=>Math.floor((x+lo[i])/10)===lo[i+1]&&Math.floor((x+hi[i+1])/10)===hi[i]);
   const emit=q.map((x,i)=>(x+lo[i])%10+(i===0?1:(q[i-1]+hi[i])%10));
   const row={v,a,b,c,n,q,low:lo,high:hi,emitted:emit,passes:carry&&same(emit,target)};ports.push(row);
   test("physical_ports:"+[v,a,b,c,n].join(","),row.passes);
 }
 test("both_terminal_bits_at_every_symbolic_source",ports.length===32&&ports.every(x=>ports.some(y=>x.v===y.v&&x.a===y.a&&x.b===y.b&&x.c===y.c&&x.n!==y.n)));
 test("own_width_six_and_seven_reflection_obstructions",6!==18&&4!==18&&source.includes("change q 1=q 4 at same")&&source.includes("change q 2=q 4 at same"));
 test("three_normalized_earlier_clocks",(source.match(/simpa only \[Nat\.sub_sub\] using (rcanRaw|scanRaw|tcanRaw)/g)||[]).length===3);
 test("no_native_or_ref_operation_claim",Object.values(scope.prohibited_operations_performed).every(x=>x===0)&&scope.p196_resolved===false);
 return {schema:"p196-root95-b-frontier-preparation-v1",status:checks.every(x=>x.pass)?"SOURCE_PREPARATION_PASS_NATIVE_PENDING":"PREPARATION_FAILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:H(source),audit:H(audit),independent_inverse_method:"Iterative state expansion from original NG/G scalar equations; distinct from the exploratory recursive enumerator.",physical_ports:ports,qualifications:["These are author-side source, interface, closure and scalar-equation checks, not Lean compilation or kernel replay.","All32 local port assignments are retained; actual orbit occurrence and global center realizability are not claimed.","Existing accepted providers are reused without invocation; the one previously recorded empty leaf receives no new credit."],native_invocations:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,live_ref_mutations:0,p196_resolved:false};
};
