function reviewNegativeInterfaces(index,inventory,oldIndex,oldAPI,unionComparison,guards,H,D) {
 const checks={},C=(k,v,d)=>{if(!v)throw Error(k+":"+JSON.stringify(d));checks[k]=(checks[k]||0)+1;},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const newSet=new Set(index.files.map(f=>f.module)),oldMap=new Map(oldIndex.files.map(f=>[f.module,f])),order=new Map(index.files.map((f,i)=>[f.module,i])),graph=[];
 C("prior100_index",oldIndex.files.length===100);
 C("prior75_API",oldAPI.records.length===75);
 const originals=new Map();
 for(const r of oldAPI.records){
  const d=r.declaration,f=oldMap.get(r.module);C("original_API_source_binding",f&&f.git_blob===r.source.git_blob&&f.bytes===r.source.bytes&&f.sha256===r.source.sha256,r.qualifiedName);
  C("original_full_declaration_pin",eq(H.pin(d.full),d.full_pin),d.name);C("original_complete_type_pin",eq(H.pin(d.type),d.type_pin),d.name);C("original_complete_body_pin",d.body===null||eq(H.pin(d.body),d.body_pin),d.name);originals.set(d.name,r);
 }
 for(const f of inventory.records){
  for(const imp of f.imports){
   C("every_import_resolved",newSet.has(imp)||oldMap.has(imp)||imp==="P196.W20ScalarT240.PrefixTreeUnion",{module:f.module,imp});
   if(newSet.has(imp))C("exact_topological_source_order",order.get(imp)<order.get(f.module),{module:f.module,imp});
  }
  graph.push({module:f.module,source:f.pin,imports:f.imports});
 }
 for(let s=22;s<45;s++){
  const oldStep=originals.get("step"+s),newStep=inventory.byName["newStep"+s];
  C("old_step_exact_type",oldStep.declaration.type==="theorem step"+s+" : treeStepClaim "+s+" pAt"+s+" pTree"+(s+1)+" (extendedGuard "+(s+1)+")",s);
  C("same_phase_and_guard",newStep.type==="theorem newStep"+s+" : pairTreeStepClaim "+s+" nAt"+s+" Terminal22TenOneEightEighteenNextColumn.pTree"+(s+1)+" nTree"+(s+1)+" (Terminal22TenOneEightEighteenNextColumn.extendedGuard "+(s+1)+")",s);
  C("old_tree_target_type",originals.get("pTree"+(s+1)).declaration.type==="def pTree"+(s+1)+" : PrefixTree",s);
  C("old_member_alias",originals.get("pAt"+(s+1)).declaration.body==="members pTree"+(s+1),s);
 }
 C("old_final_empty",originals.get("pTree45").declaration.body===".empty"&&originals.get("empty45").declaration.type==="theorem empty45 : pAt45=[]"&&originals.get("empty45").declaration.body==="by\n  rfl");
 C("new_final_empty",inventory.byName.nTree45.body===".empty"&&inventory.byName.empty45.body==="by\n  rfl");
 const guardDecls=guards.map(g=>({module:g.module,source:g.pin,declarations:D(g.text)}));
 const extended=guardDecls[0].declarations.find(d=>d.name==="extendedGuard");
 C("extended_guard_original_identity",extended.full===originals.get("extendedGuard").declaration.full);
 C("extended_guard_exact_body",extended.body==="Terminal22TenOneTwoSevenCut.targetGuard s (q.take (q.length-1))");
 const pair=unionComparison.subject.declarations.find(d=>d.name==="pairTreeStepClaim");
 C("pair_checker_two_bits",pair.body.startsWith("∀ c : Fin 2,"));
 C("pair_checker_original_edge",pair.body.includes("partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true →"));
 C("pair_checker_same_guard",pair.body.includes("guard ((partialRaw s q c.val).drop (advance s)) = true →"));
 C("pair_checker_entire_bool_disjunction_parenthesized",pair.body.includes("(contains ((partialRaw s q c.val).drop (advance s)) oldDst ||\n       contains ((partialRaw s q c.val).drop (advance s)) newDst) = true"));
 C("pair_actual_union_same_guard",unionComparison.subject.declarations.find(d=>d.name==="caps_pair_tree_forward_mem").type.includes("(hOld : treeStepClaim s oldSrc oldDst guard)\n    (hNew : pairTreeStepClaim s newSrc oldDst newDst guard)"));
 return{schema:"P196.negative123.import-and-guard-API-review.v1",status:"PASS_EXACT_ORIGINAL_AND_NEW_UNION_INTERFACES",checks,total_checks:Object.values(checks).reduce((a,b)=>a+b,0),new_import_graph:graph,prior_full_API_index:oldAPI.sourceIndex,prior_original_API_count:oldAPI.records.length,complete_guard_sources:guards,complete_guard_declarations:guardDecls,complete_union_declarations:unionComparison.subject.declarations,complete_union_original_APIs:unionComparison.complete_called_API,source_edits:0,subject_invocations:0,original_proof_replays:0};
}