function verifyFreshPhase23Preparation() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const original=load("semantic_fresh_code3_evaluator_artifact").text,current=load("semantic_fresh23_code1_evaluator_artifact").text;
 const initial=load("semantic_fresh23_code1_preparation_static"),checks=[...initial.checks];
 const ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id)};
 function block(text,name){
  const start=text.indexOf("function "+name+"(");if(start<0)throw Error(name);
  let i=text.indexOf("{",start),depth=0,quote=null,escaped=false;
  for(;i<text.length;i++){
   const c=text[i];
   if(quote){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c===quote)quote=null;continue;}
   if(c==="\""||c==="'"||c==="`"){quote=c;continue;}
   if(c==="{")depth++;
   if(c==="}"&&--depth===0)return text.slice(start,i+1);
  }
  throw Error("unterminated "+name);
 }
 const helperNames=["norm","leftLow","leftHigh","partialRaw","partialEdge","gateThree","headDomain","oneGuardEarly","contains","forestResults"];
 const helpers=[];
 for(const name of helperNames){
  const before=block(original,name),after=block(current,name);ck("unchanged whole evaluator helper "+name,before===after);
  helpers.push({name,before,after,pin:H.pin(after)});
 }
 for(const name of ["getD","eq","natSub","trimLast","leftRow","clock","advance","cut","leftHighDigit","key"]){
  const a=original.split("\n").find(x=>new RegExp("\\bconst "+name+"=").test(x)),b=current.split("\n").find(x=>new RegExp("\\bconst "+name+"=").test(x));
  ck("unchanged whole evaluator arrow "+name,!!a&&a===b);helpers.push({name,before:a,after:b,pin:H.pin(b)});
 }
 const inv=load("semantic_fresh23_code1_evaluator_inverse").value;
 let forward=original;for(const op of inv.operations)forward=forward.split(op.old_text).join(op.new_text);
 let reverse=current;for(const op of [...inv.operations].reverse())reverse=reverse.split(op.new_text).join(op.old_text);
 ck("whole 14-region forward",forward===current);ck("whole 14-region inverse",reverse===original);
 const input=load("semantic_fresh23_code1_input_artifact"),trees=load("semantic_fresh23_code1_ast_artifact");
 const parse=eval("("+load("semantic_fresh_code3_ast_parser_source")+")");
 const projections={};
 for(const [name,d]of Object.entries(load("semantic_fresh23_code1_literal_records"))){
  const ast=parse(d);ck("exact syntactic AST "+name,JSON.stringify(ast)===JSON.stringify(trees.value.trees[name].ast));
  const rows=[];function walk(node){if(node===null)return;walk(node[0]);rows.push(node[1]);walk(node[2]);}walk(ast);
  projections[name]=rows;
  ck("exact literal node count "+name,rows.length===trees.value.trees[name].node_count);
 }
 ck("exact source inorder",JSON.stringify(projections.source)===JSON.stringify(input.value.source_rows));
 for(const [kind,field]of [["one","target_one_rows"],["two","target_two_rows"],["three","target_three_rows"]]){
  ck("exact target forest literal sequence "+kind,JSON.stringify(trees.value.forest_order[kind].flatMap(k=>projections[k]))===JSON.stringify(input.value[field]));
 }
 const api=load("semantic_fresh23_code1_api_artifact").value;
 const find=(mod,name)=>api.records.find(r=>r.module.endsWith(mod)&&r.name===name);
 ck("exact Earlier.oneTree24 join",find("EarlierTree24","oneTree24").body.trim()===".join Terminal22PersistentThreeColumnFourCut.oneTree24 (.leaf aTree24)");
 ck("exact Earlier.twoTree24 join",find("EarlierTree24","twoTree24").body.trim()===".join Terminal22PersistentThreeColumnFourCut.twoTree24 (.leaf bTree24)");
 ck("exact Third.oneTree24 join",find("ThreeColumnFourCutTree24","oneTree24").body.trim()===".join Terminal22PersistentTwoColumnFourCut.oneTree24 (.leaf aTree24)");
 ck("exact Third.twoTree24 join",find("ThreeColumnFourCutTree24","twoTree24").body.trim()===".join (.leaf Terminal22PersistentTwoColumnFourCut.twoTree24) (.leaf bTree24)");
 ck("exact Two.oneTree24 join",find("TwoColumnFourCutTree24","oneTree24").body.trim()===".join priorTree24 (.leaf aTree24)");
 ck("exact Two.priorTree24",find("TwoColumnFourCutTree24","priorTree24").body.trim()==="Terminal22TenOneFiveEighteenColumn.fTree24");
 ck("exact Last.fTree24 join",find("TenOneFiveEighteenColumnTrees","fTree24").body.trim()===".join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree24) (.leaf Terminal22PersistentColumnFiveCut.nTree24)) (.leaf rTree24)");
 const driver=load("semantic_fresh23_code1_driver_artifact").text,boundary=load("semantic_fresh23_code1_boundary_artifact").value;
 ck("release remains pending",boundary.release.status==="PENDING_PARENT_REVIEW_AND_SEPARATE_EXACT_ACTIVATION");
 ck("activation explicitly required",driver.indexOf("exact parent activation required")<driver.indexOf("store(\"semantic_fresh23_code1_execution_latch\",marker)"));
 ck("remote consumed readback precedes invocation",driver.indexOf("await publish(\"fresh_phase23_current_code1/CONSUMED.json\"")<driver.indexOf("result=evaluate("));
 ck("original result retained before publication",driver.indexOf("store(\"semantic_fresh23_code1_original_result\"")<driver.indexOf("const resultReadback="));
 ck("trace output reserve fixed",current.includes("traceBytes>=limits.max_output_bytes-131072")&&current.includes("traceLength<65536"));
 ck("both Fin2 inlets retained",current.includes("for(const inward of [0,1])"));
 ck("no phase23 consumed marker",!load("semantic_fresh23_code1_execution_latch"));
 const result={schema:"p196-fresh-phase23-current-code1-source-control-comparison-v1",subject:load("semantic_fresh23_code1_contract_source").pin,evaluator:load("semantic_fresh23_code1_evaluator_artifact").pin,input:input.pin,trees:trees.pin,checks,counts:{checks:checks.length,failures:0},whole_helpers:helpers,
 predicate_evaluations:0,native_invocations:0,source_status:"NOT_INVOKED",qualification:"Pure exact source/body/literal comparisons; no transition or membership predicate was called."};
 const text=JSON.stringify(result,null,2)+"\n";
 store("semantic_fresh23_code1_preparation_comparison",{text,pin:H.pin(text),value:result});
 return{pin:H.pin(text),checks:checks.length,unchanged_helpers:helpers.length};
}
