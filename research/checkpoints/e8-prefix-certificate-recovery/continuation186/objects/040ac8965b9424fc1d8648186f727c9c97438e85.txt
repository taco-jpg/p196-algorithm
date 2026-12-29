(function LateTerminalThreePreparationControls(B,N,M,V,H,T){
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),pin=x=>H.textPin(typeof x==="string"?x:json(x)),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const de=T.editor(B.driver);
 de.replace("source-only module description","Bound source-only preparation for the Fourteen-seventh boundary profile and explicit inlet-pair impossibility over admitted Sixth-on-Carry625.","Bound source-only preparation for LateTerminalBoundary, DoubleNineLateObstruction and the C12 EighthRefinement over admitted Sixth-on-Carry625.",1);
 for(const [name,value] of Object.entries(M.globals)){
  if(!eq(value,B.globals[name])){const oldValue=T.assignment(de.get(),name).text;de.replace("complete exact constant "+name,name+" = "+oldValue,name+" = "+T.py(value),1);}
 }
 const oldValidation=B.functions.find(x=>x.name==="validate_primitive_plan").text;
 de.replace("complete source-specific cohort validator",oldValidation,V,1);
 const literalGroups={
  common:[['e8-fourteen-seventh-boundary-carry62504-checkout',N.checkout]],
  validate_static:[['e8-fourteen-seventh-boundary-carry625-hosted-static-input-files-v1','e8-late-terminal-three-sixth625-hosted-static-input-files-v1'],['len(manifest["bundle_files"]) == 18','len(manifest["bundle_files"]) == '+M.counts.bundle_file_count]],
  build_actual_specification:[['Exact 18-input copy readback differs','Exact '+M.counts.bundle_file_count+'-input copy readback differs']],
  prepare:[
   ['len({name for name, _ in prepared}) == 21','len({name for name, _ in prepared}) == '+M.counts.fresh_data_writes],
   ['STAGING["fresh_write_count"] == 30','STAGING["fresh_write_count"] == '+M.counts.fresh_write_count],
   ['e8-fourteen-seventh-boundary-carry625-source-staging-review-v1','e8-late-terminal-three-sixth625-source-staging-review-v1'],
   ['"selected_target_count": 1, "selected_endpoint_count": 2','"selected_target_count": 3, "selected_endpoint_count": 13'],
   ['FOURTEEN_SEVENTH_BOUNDARY_CARRY625_STAGED_SOURCE_ONLY_NOT_COMPILED','LATE_TERMINAL_THREE_SIXTH625_STAGED_SOURCE_ONLY_NOT_COMPILED'],
   ['"target_count": 1, "printed_endpoints": 2, "required_project_dependencies": 105','"target_count": 3, "printed_endpoints": 13, "required_project_dependencies": 104']],
  checked_staging:[
   ['e8-fourteen-seventh-boundary-carry625-source-staging-review-v1','e8-late-terminal-three-sixth625-source-staging-review-v1'],
   ['Source staging has not produced the fixed Fourteen-only scope','Source staging has not produced the fixed three-target late-terminal scope'],
   ['record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 2','record["selected_target_count"] == 3 and record["selected_endpoint_count"] == 13'],
   ['record["accepted_dependency_count"] == 105','record["accepted_dependency_count"] == 104']],
  freeze:[
   ['FOURTEEN_SEVENTH_BOUNDARY_CARRY625_STAGED_SOURCE_ONLY_NOT_COMPILED','LATE_TERMINAL_THREE_SIXTH625_STAGED_SOURCE_ONLY_NOT_COMPILED'],
   ['fourteen_seventh_boundary_carry625_source_pins.json','late_terminal_three_sixth625_source_pins.json'],
   ['Freeze reviewed Fourteen-seventh boundary source over admitted Sixth-on-Carry625','Freeze reviewed three-target late-terminal sources over admitted Sixth-on-Carry625'],
   ['fourteen_seventh_boundary_carry625_source.bundle','late_terminal_three_sixth625_source.bundle'],
   ['e8-fourteen-seventh-boundary-carry625-source-freeze-receipt-v1','e8-late-terminal-three-sixth625-source-freeze-receipt-v1'],
   ['FOURTEEN_SEVENTH_BOUNDARY_CARRY625_FROZEN_NOT_COMPILED','LATE_TERMINAL_THREE_SIXTH625_FROZEN_NOT_COMPILED'],
   ['"target_count": 1, "printed_endpoints": 2, "literal_modules": 0, "proof_modules": 1','"target_count": 3, "printed_endpoints": 13, "literal_modules": 0, "proof_modules": 3'],
   ['"required_project_dependencies": 105','"required_project_dependencies": 104']]
 };
 const functionEdits=[];
 for(const [name,groups] of Object.entries(literalGroups)){
  const before=B.functions.find(x=>x.name===name).text,fe=T.editor(before);
  for(const [from,to] of groups)fe.replace(name+" fixed cohort literal",from,to);
  const after=fe.get();de.replace("complete literal-only function "+name,before,after,1);
  functionEdits.push({name,before:pin(before),after:pin(after),groups:fe.finish().groups});
 }
 const driver=de.get(),driverPin=pin(driver);
 const outer=clone(B.outer);
 Object.assign(outer,{schema:M.globals.SCHEMA,branch:N.branch,workflow_path:N.workflow,runner:{path:N.ci+"/hosted_primitive_two_prepare.py",sha256:driverPin.sha256,bytes:driverPin.bytes},helpers:M.globals.HELPERS,staging:M.globals.STAGING});
 const outerText=json(outer),outerPin=pin(outer);
 const we=T.editor(B.workflow);
 const baseSelectors=[...B.workflow.matchAll(/^            \/(.+)$/gm)].map(x=>x[1]);
 if(baseSelectors.length!==B.runtime.paths.length)throw Error("exact old sparse checkout scope");
 const inheritedSelectors=baseSelectors.filter(x=>!x.startsWith(B.globals.INPUT_CHECKPOINT+"/bundle/")).map(x=>x.split(B.globals.C11).join(N.ci).split(B.globals.WORKFLOW).join(N.workflow));
 const selectors=inheritedSelectors.concat(M.globals.BUNDLE_BINDINGS.map(x=>N.checkpoint+"/"+x.path));
 if(new Set(selectors).size!==selectors.length)throw Error("duplicate exact runtime selector");
 const sparseBefore=baseSelectors.map(x=>"            /"+x).join("\n"),sparseAfter=selectors.map(x=>"            /"+x).join("\n");
 we.replace("complete exact sparse checkout list",sparseBefore,sparseAfter,1);
 const identityGroups=[
  [B.globals.BRANCH,N.branch,"branch"],
  [B.globals.WORKFLOW,N.workflow,"workflow path"],
  [B.globals.C11,N.ci,"control path"],
  [B.globals.INPUT_CHECKPOINT,N.checkpoint,"checkpoint"],
  ["e8-fourteen-seventh-boundary-carry625-source-prepare04","e8-late-terminal-three-sixth625-source-prepare01","runtime and artifact namespace"],
  ["e8-fourteen-seventh-boundary-carry62504-checkout",N.checkout,"source checkout"],
  [B.globals.NEW_PLAN,N.new_plan,"output source plan"],
  [B.globals.EVIDENCE_PREFIX,M.globals.EVIDENCE_PREFIX,"output source evidence"],
  ["Fourteen-seventh boundary","Late-terminal three-module cohort","display name"],
  ["source preparation 04","source preparation 01","display sequence"],
  ["FOURTEEN_BOUNDARY_SOURCE_PREPARATION_AND_PRESERVATION_PASS","LATE_TERMINAL_THREE_SOURCE_PREPARATION_AND_PRESERVATION_PASS","terminal receipt status"]
 ];
 for(const [from,to,label] of identityGroups)if(we.get().includes(from))we.replace("workflow "+label,from,to);
 const workspace="$"+"{{ github.workspace }}";
 const fallbackOld="            "+workspace+"/"+N.checkout+"/"+B.globals.TARGET_BINDINGS[B.globals.TARGET_ORDER[0]].path;
 const fallbackNew=M.globals.TARGET_ORDER.map(n=>"            "+workspace+"/"+N.checkout+"/"+M.globals.TARGET_BINDINGS[n].path).join("\n");
 we.replace("complete three-source fallback preservation",fallbackOld,fallbackNew,1);
 for(const [before,after,label] of [[pin(B.outer),outerPin,"outer"],[pin(B.driver),driverPin,"driver"]]){
  if(we.get().includes(before.sha256))we.replace("workflow "+label+" SHA256 guard",before.sha256,after.sha256);
  if(before.bytes!==after.bytes&&we.get().includes(String(before.bytes)))we.replace("workflow "+label+" byte guard",String(before.bytes),String(after.bytes));
 }
 const workflow=we.get(),dg=de.finish().groups,wg=we.finish().groups;
 if(T.apply(B.driver,dg)!==driver||T.apply(driver,dg,true)!==B.driver||T.apply(B.workflow,wg)!==workflow||T.apply(workflow,wg,true)!==B.workflow)throw Error("complete executable forward reverse");
 return{driver,outer:outerText,workflow,pins:{driver:driverPin,outer:outerPin,workflow:pin(workflow)},driver_groups:dg,workflow_groups:wg,function_literal_edits:functionEdits,selectors,outer_inverse:{before:pin(B.outer),after:outerPin,changes:T.jsonDelta(B.outer,outer)},counts:{...M.counts,runtime_paths:selectors.length,current_runtime_paths:selectors.length-108,inherited_runtime_paths:108},source_validator:{before:pin(oldValidation),after:pin(V),all_other_algorithmic_function_bodies_preserved:true}};
})