function buildPhase23PreparationApi() {
 const H=eval("("+load("semantic_hashing_source")+")")(),E=eval("("+load("semantic_lastcolumn_slice_declaration_reader_source")+")");
 const base=load("semantic_fresh_code3_current_api_artifact"),own=load("semantic_fresh23_code1_contract_source");
 const sources=new Map(load("semantic_fresh23_reference_descriptors").map(r=>{const s=load("semantic_fresh23_reference_"+r.pin.git_blob);return[s.module,s]}));sources.set(own.module,own);
 const checks=[],ck=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id)};
 const copy=r=>JSON.parse(JSON.stringify(r));
 const records=base.value.records.filter(r=>!r.module.includes("FreshCode3")&&r.role!=="literal"&&r.role!=="forest_binding").map(r=>({...copy(r),role:"called",retained_from:base.pin}));
 const parsed=new Map();
 function decl(short,name,role="called",literalKey){
  const module=short.startsWith("P196.")?short:"P196.W20ScalarT240."+short,s=sources.get(module);if(!s)throw Error(module);
  if(!parsed.has(module))parsed.set(module,E(s.text,module,s.path,ck));
  const original=parsed.get(module).find(r=>r.name===name);ck("found "+module+"."+name,!!original);
  const d=copy(original);d.role=role;if(literalKey)d.literal_key=literalKey;records.push(d);return d;
 }
 for(const n of ["Certificate","caps_step23_of_certificate","caps_code3_to_phase24_of_certificate"])decl(own.module,n,"own");
 const priorActual=base.value.records.find(r=>r.name==="caps_step22_to_fresh23"&&r.module.endsWith("FreshCode3Actual"));
 ck("prior actual exact record present",!!priorActual);records.push({...copy(priorActual),role:"reused_prior_actual",retained_from:base.pin});
 const literals={};
 for(const [key,short,name]of [
 ["source","Terminal22Selected16FreshForcedTrees23","forced23_1Tree"],
 ["fresh_target","Terminal22Selected16FreshForcedTrees24","forced24_0Tree"],
 ["old_one","Terminal22TenOneEightEighteenNextColumnTree24","pTree24"],
 ["middle_one","Terminal22PersistentColumnFiveCutTree24","nTree24"],
 ["last_one","Terminal22TenOneFiveEighteenColumnTrees","rTree24"],
 ["two_one","Terminal22PersistentTwoColumnFourCutTree24","aTree24"],
 ["three_one","Terminal22PersistentThreeColumnFourCutTree24","aTree24"],
 ["earlier_one","Terminal22Preimage171EarlierTree24","aTree24"],
 ["two_main","Terminal22PersistentTwoColumnFourCutTree24","twoTree24"],
 ["three_two","Terminal22PersistentThreeColumnFourCutTree24","bTree24"],
 ["earlier_two","Terminal22Preimage171EarlierTree24","bTree24"]
 ])literals[key]=decl(short,name,"literal",key);
 for(const [short,names]of [
 ["Terminal22Selected16FreshForcedTrees23",["forced23_1At"]],
 ["Terminal22Selected16FreshForcedTrees24",["forced24_0At"]],
 ["Terminal22TenOneFiveEighteenColumnTrees",["fTree24"]],
 ["Terminal22PersistentTwoColumnFourCutTree24",["priorTree24","oneTree24"]],
 ["Terminal22PersistentThreeColumnFourCutTree24",["oneTree24","twoTree24"]],
 ["Terminal22Preimage171EarlierTree24",["oneTree24","twoTree24"]]
 ])for(const n of names)decl(short,n,"forest_or_source_binding");
 for(const n of ["forced22_3Tree","forced22_3At"]){
  const r=base.value.records.find(r=>r.name===n&&r.module.endsWith("FreshForcedTrees22"));ck("prior source literal "+n,!!r);
  records.push({...copy(r),role:"prior_code3_source",retained_from:base.pin});
 }
 const bytes=new Map();
 for(const r of records){
  const s=sources.get(r.module);ck("source "+r.qualified_name,!!s&&s.pin.git_blob===r.source.git_blob);
  r.source_file=s.path;if(!bytes.has(r.module))bytes.set(r.module,H.utf8(s.text));
  const got=bytes.get(r.module).slice(r.start_byte,r.end_byte),expected=H.utf8(r.full);
  ck("full interval "+r.qualified_name,got.length===expected.length&&got.every((x,i)=>x===expected[i]));
  ck("whole split "+r.qualified_name,r.type+r.separator+r.body===r.full);
  ck("full pin "+r.qualified_name,JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  r.type_pin=H.pin(r.type);r.body_pin=H.pin(r.body);
 }
 const input=load("semantic_fresh23_code1_input_artifact"),trees=load("semantic_fresh23_code1_ast_artifact");
 for(const [key,r]of Object.entries(literals)){
  const p=input.value.projections[key].declaration;
  ck("literal input source "+key,JSON.stringify(p.source)===JSON.stringify(r.source));
  ck("literal input full "+key,JSON.stringify(p.full_pin)===JSON.stringify(r.full_pin));
  ck("literal input interval "+key,p.start_byte===r.start_byte&&p.end_byte===r.end_byte);
  ck("literal AST source "+key,JSON.stringify(trees.value.trees[key].declaration)===JSON.stringify(p));
 }
 ck("1483 rows",input.value.source_rows.length===1483);
 ck("2966 exact Fin2 obligations",input.value.source_rows.length*2===2966);
 ck("all source depths15",input.value.source_rows.every(r=>r.length===15));
 ck("4504 target rows",input.value.target_three_rows.length===4504);
 ck("no admitted theorem",!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(own.text));
 ck("two explicit certificate premises",(own.text.match(/\(hcertificate : Certificate\)/g)||[]).length===2);
 ck("same code remaining premise",own.text.includes("(hremaining : code.val/2=1)"));
 ck("actual phase23 gate",own.text.includes("using gates.2.1.2.2"));
 ck("actual phase24 guard",own.text.includes("hsrc hgate guards.2.1 hcertificate"));
 ck("exact prior theorem call",own.text.includes("Terminal22Selected16FreshCode3Actual.caps_step22_to_fresh23"));
 const used=new Set(records.map(r=>r.module)),source_map=[...sources.values()].filter(s=>used.has(s.module));
 const value={schema:"p196-fresh-phase23-current-code1-complete-source-api-v1",subject:own.pin,records,
 source_map:source_map.map(s=>({module:s.module,path:s.path,pin:s.pin,imports:[...s.text.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),qualification:"EXACT_SOURCE_NO_NEW_NATIVE_ACCEPTANCE"})),
 counts:{own:records.filter(r=>r.role==="own").length,called:records.filter(r=>r.role!=="own").length,whole_sources:source_map.length,prints:2},
 prior_code3:{handoff_git_blob:"ac0396a35c0c093107af93e91cb0e7f80075f5c4",index:load("semantic_fresh_code3_current_index").pin,current_api:base.pin,result_git_blob:"594ff83045d11b5cd4da5e954e7c93aa873eb1fd",actual:priorActual.source,status:"CLOSED_SINGLE_COMPUTATION; LEAN_SOURCE_NOT_INVOKED"},
 remaining_obligation:"Certificate is an explicit premise. All2966 new implications remain unevaluated; no certificate instance asserted.",
 qualification:"Static full-source/API/literal binding only. No phase23 gate/edge/guard/contains evaluation, native invocation, old4238 attempt read/retry, or old1512 projection."};
 const text=JSON.stringify(value,null,2)+"\n";
 store("semantic_fresh23_code1_api_artifact",{text,pin:H.pin(text),value});
 store("semantic_fresh23_code1_source_map",source_map);
 store("semantic_fresh23_code1_literal_records",literals);
 store("semantic_fresh23_code1_preparation_static",{schema:"p196-fresh-phase23-current-code1-preparation-static-v1",checks,counts:{checks:checks.length,failures:0},predicate_evaluations:0,native_invocations:0});
 return{pin:H.pin(text),counts:value.counts,checks:checks.length};
}
