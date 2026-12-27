function buildResidual24FixedInputs() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const E=eval("("+load("semantic_lastcolumn_slice_declaration_reader_source")+")");
 const parse=eval("("+load("semantic_fresh_code3_ast_parser_source")+")");
 const project=eval("("+load("semantic_fresh_literal_projector_source")+")");
 const checks=[],ck=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const records=load("semantic_residual24_new_records");
 const find=(moduleSuffix,name)=>{const r=records.find(r=>r.module.endsWith(moduleSuffix)&&r.name===name);if(!r)throw Error("missing literal "+moduleSuffix+"."+name);return r;};
 const specs=[
  ["old_one","NextColumnTree25","pTree25",12],
  ["middle_one","PersistentColumnFiveCutTree25","nTree25",12],
  ["last_one","TenOneFiveEighteenColumnTrees","rTree25",12],
  ["two_one","PersistentTwoColumnFourCutTree25","aTree25",12],
  ["three_one","PersistentThreeColumnFourCutTree25","aTree25",12],
  ["earlier_one","Preimage171EarlierTree25","aTree25",12],
  ["two_main","PersistentTwoColumnFourCutTree25","twoTree25",13],
  ["three_two","PersistentThreeColumnFourCutTree25","bTree25",13],
  ["earlier_two","Preimage171EarlierTree25","bTree25",13],
  ["fresh_target","Selected16FreshTree25","fresh25Tree",14]
 ];
 const trees={},projections={};
 for(const [label,suffix,name,len]of specs){
  const r=find(suffix,name),ast=parse(r),p=project(r);
  ck("literal.depth."+label,p.rows.every(q=>q.length===len));
  trees[label]={ast,declaration:{qualified_name:r.qualified_name,module:r.module,source:r.source,source_file:r.source_file,start_byte:r.start_byte,end_byte:r.end_byte,full_pin:r.full_pin}};
  projections[label]=p;
 }
 const forest_order={one:["old_one","middle_one","last_one","two_one","three_one","earlier_one"],two:["two_main","three_two","earlier_two"],three:["fresh_target"]};
 const residual=load("semantic_fresh23_code1_residual_projection"),rows=residual.value.records.map(r=>r.row);
 const def=load("semantic_fresh23_code1_residual_api").value.records.find(r=>r.name==="residual24Rows");
 ck("source54.exact_literal_body",JSON.stringify(JSON.parse(def.body.trim()))===JSON.stringify(rows));
 ck("source54.fixed",rows.length===54&&new Set(rows.map(q=>JSON.stringify(q))).size===54);
 const scope={phase:24,current_remaining_code:0,original_packed_codes:[2,3],actual_current_code_relation:"code.val / 2 = 1; hence code.val / 4 = 0",required_bit:0,target_phase:25,source_depth:15,target_depths:[12,13,14],source_rows:54,inlets:[0,1],complete_obligations:108};
 const input={schema:"p196-fresh-residual24-to25-fixed-implication-input-v1",scope,source_rows:rows,
 target_one_rows:forest_order.one.flatMap(n=>projections[n].rows),target_two_rows:forest_order.two.flatMap(n=>projections[n].rows),target_three_rows:projections.fresh_target.rows,
 left_rows:load("semantic_fresh23_code1_input_artifact").value.left_rows,
 projections,forest_order,source_projection:residual.pin,original_missing_projection:load("semantic_fresh23_code1_missing_projection").pin,source_definition:{qualified_name:def.qualified_name,source:def.source,source_file:def.source_file,start_byte:def.start_byte,end_byte:def.end_byte,full_pin:def.full_pin},
 source_contexts:residual.value.records.map((r,i)=>({source_index:i,source:r.row,original_trace_ordinals:r.trace_ordinals,original_source_indices:r.source_indices,original_inlets:r.inlets,original_packed_codes:[2,3]})),
 condition:"gateThree 0; full partialEdgeB 24; oneGuard 25 on trimLast(trimLast target); exact Earlier ONE25/TWO25 or Fresh.fresh25Tree membership",
 qualification:"Preparation only. Exact source-literal projection and saved67-trace deduplication; no new edge, gate, guard or target membership evaluation. Old1512 and consumed4238 are not replayed."};
 const ast={schema:"p196-fresh-residual24-to25-exact-tree-input-v1",forest_order,trees,qualification:"Literal constructor ASTs, preserving exact original tree ordering and source-byte intervals; no membership predicate called."};
 const base=load("semantic_fresh23_code1_api_artifact");
 const keptNames=["leftRows","leftRow","clock","advance","cut","norm","leftLow","leftHigh","leftHighDigit","scalarCarry","scalar","capsB","partialRaw","partialEdgeB","PrefixTree","key","members","contains","Forest","forestMembers","forestContains","trimLast","guardedTripleForestStepClaim","caps_guarded_triple_forests_forward_mem","gateThree","ActualGates","caps_packed_future_gates","highCarry","caps_persistent_one_column_guards","oneGuard","extendedGuard","targetGuard","restrictionGuard","headDomain","headDigit","oneGuard_early_eq"];
 const called=base.value.records.filter(r=>keptNames.includes(r.name)).map(r=>({...r,role:"called_retained"}));
 const ownSource=load("semantic_residual24_contract_source");
 const own=E(ownSource.text,ownSource.module,ownSource.path,ck).map(r=>({...r,role:"own",status:"SOURCE_ONLY_NOT_INVOKED"}));
 const literals=records.map(r=>({...r,role:"called_or_literal_reference"}));
 const allRecords=[...called,{...def,role:"called_saved_source_literal"},...literals,...own];
 ck("api.unique_full_names",new Set(allRecords.map(r=>r.qualified_name)).size===allRecords.length);
 const sourceMap=[...load("semantic_fresh23_code1_source_map"),...load("semantic_residual24_new_source_descriptors").map(d=>load(d.key)),load("semantic_fresh23_code1_residual_generation").sources.find(s=>s.module.endsWith("ResidualDefs")),ownSource];
 ck("source_map.unique",new Set(sourceMap.map(s=>s.module)).size===sourceMap.length);
 const byHash=new Map(sourceMap.map(s=>[s.pin.git_blob,s]));
 for(const r of allRecords){
  const s=byHash.get(r.source.git_blob);ck("api.whole_source."+r.qualified_name,!!s);
  ck("api.full_span."+r.qualified_name,JSON.stringify(H.utf8(s.text).slice(r.start_byte,r.end_byte))===JSON.stringify(H.utf8(r.full)));
  ck("api.reconstruction."+r.qualified_name,r.type+r.separator+r.body===r.full);
  ck("api.full_pin."+r.qualified_name,JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  ck("api.type_pin."+r.qualified_name,JSON.stringify(H.pin(r.type))===JSON.stringify(r.type_pin));
  ck("api.body_pin."+r.qualified_name,JSON.stringify(H.pin(r.body))===JSON.stringify(r.body_pin));
 }
 const consumer=own.find(r=>r.name==="caps_step24_of_certificate");
 ck("actual.same_original_code",consumer.type.includes("2*highCarry (b+23)")&&consumer.type.includes("4*highCarry (b+24)")&&consumer.type.includes("code.val/2=1"));
 ck("actual.phase24_gate",consumer.body.includes("(code.val/4)%2=0")&&consumer.body.includes("gates.2.2.2.2"));
 ck("actual.phase25_guard",consumer.body.includes("guards.2.2.1 hcertificate"));
 ck("actual.phase24_depth15",consumer.body.includes("24 (by decide) 15 (by decide) hw15"));
 ck("actual.conditional",consumer.type.includes("(hcertificate : Certificate)"));
 ck("actual.target_depths",consumer.type.includes("(b+25) []).take 12")&&consumer.type.includes("(b+25) []).take 13")&&consumer.type.includes("(b+25) []).take 14"));
 const api={schema:"p196-fresh-residual24-to25-complete-api-v1",subject:{module:ownSource.module,pin:ownSource.pin},records:allRecords,source_map:sourceMap.map(s=>({module:s.module,path:s.path,pin:s.pin,imports:[...s.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),qualification:"EXACT_SOURCE_ONLY_NO_NEW_NATIVE_ACCEPTANCE"})),
 counts:{own:own.length,retained_basis:called.length,source_literal:1,provider_records:literals.length,total:allRecords.length,whole_sources:sourceMap.length,prints:1},prior_api:base.pin,
 remaining_obligation:"Only the new exact108-pair Certificate is conditional. All same-row and actual-code inputs remain explicit.",
 qualification:"Whole retained project source declarations only; no native acceptance or finite evaluation."};
 return {input,ast,api,sourceMap,comparison:{schema:"p196-fresh-residual24-to25-preparation-static-v1",checks,check_count:checks.length,failed:checks.filter(c=>!c.pass),counts:{source_rows:54,obligations:108,one_literals:input.target_one_rows.length,two_literals:input.target_two_rows.length,third_literals:input.target_three_rows.length,trees:10},no_predicate_evaluation:true}};
}