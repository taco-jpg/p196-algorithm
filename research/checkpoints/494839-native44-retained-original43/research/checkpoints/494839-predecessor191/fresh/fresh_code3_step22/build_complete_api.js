function buildFreshCode3Api(){
const H=eval("("+load("semantic_hashing_source")+")")(),E=eval("("+load("semantic_lastcolumn_slice_declaration_reader_source")+")");
const checks=[],ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id)},sources=new Map(),own=load("semantic_fresh_code3_contract_source");
const add=(m,r,p)=>sources.set(m,{module:m,path:p||"reference/"+m.split(".").pop()+".lean.txt",text:r.text,pin:r.pin});
for(const r of load("semantic_provider_composition_inputs").references)add(r.module,r,r.path);
add(own.module,own,own.path);
for(const [m,k]of [
["Terminal22Selected16FreshForcedTrees22","semantic_fresh_forced22_source"],["Terminal22Selected16FreshForcedTrees23","semantic_fresh_forced23_source"],
["Terminal22PersistentThreeColumnFourCutTree23","semantic_fresh_old_three_tree23"],["Terminal22PersistentTwoColumnFourCutTree23","semantic_fresh_old_two_tree23"],
["Terminal22TenOneFiveEighteenColumnTrees","semantic_fresh_old_column_trees"],["Terminal22TenOneEightEighteenNextColumnTree23","semantic_fresh_first_one_tree23"],
["Terminal22PersistentColumnFiveCutTree23","semantic_fresh_middle_one_tree23"],["PersistentColumnActualGuards","semantic_fresh_persistent_guard_source"],
["PrefixTreeMixedDepth","semantic_fresh_mixed_depth_source"],["Terminal22Selected16ResidualThrough27Guards","semantic_through27_repair_guard"]
])add("P196.W20ScalarT240."+m,load(k));
add("P196.W20ScalarT240.Terminal22Preimage171EarlierTree23",load("semantic_earlier_two_peer_reference_cache")["b6b52547430dbd87c58a07e2804a0208f0729e55"]);
add("P196.W20ScalarT240.OuterHead",load("semantic_provider_shared_ref_cache")["77b486505348da592d8383aae5a6f94d5a94be3a"]);
for(const [m,sha]of [["Terminal22TenOneEightEighteenNextColumnGuards","593a9159a10751c1c8bb1dc3be34a1a34eeb34ef"],["Terminal22TenOneTwoSevenCutGuards","b4d5fe579a756165069cbab5dd455b00188f4259"],["Terminal22N12OneCoefficientRestrictionGuards","70d3a558999584bed358bb7ef37068e0a967b167"],["HeadDomains","4ff24bf0716b9f395b5ba8ef16223f320932193e"]])add("P196.W20ScalarT240."+m,load("semantic_fresh_guard_"+sha));
const rows=[];
function pick(short,names,role="called"){
const m=short.startsWith("P196.")?short:"P196.W20ScalarT240."+short,s=sources.get(m),ds=E(s.text,m,s.path,ck);
for(const name of names){const d=ds.find(x=>x.name===name);ck("declaration "+m+"."+name,!!d);
const at=s.text.indexOf(d.full),ns=[...s.text.slice(0,at).matchAll(/^namespace\s+([^\s]+)\s*$/gm)].at(-1)?.[1];
if(ns){d.namespace=ns;d.qualified_name=ns+"."+d.name;}
d.type_pin=H.pin(d.type);d.body_pin=H.pin(d.body);rows.push({...d,role});}}
pick(own.module,["Certificate","caps_step22_of_certificate"],"own");
for(const [m,n]of [
["Spec","leftRows leftRow clock advance cut norm leftLow leftHigh leftHighDigit scalarCarry scalar capsB"],
["ExceptionalPrefix","partialRaw partialEdgeB"],["PrefixTreeMembership","PrefixTree key members contains"],
["PrefixTreeForest","Forest forestMembers forestContains"],["PrefixTreeMixedDepth","trimLast"],
["ActualGuardedTripleForests","guardedTripleForestStepClaim caps_guarded_triple_forests_forward_mem"],
["ActualPackedCarryGates","gateThree ActualGates caps_packed_future_gates"],["JointPhysical","highCarry"],
["PersistentColumnActualGuards","caps_persistent_one_column_guards"],["Terminal22Preimage171EarlierGuards","oneGuard"],
["Terminal22TenOneEightEighteenNextColumnGuards","extendedGuard"],["Terminal22TenOneTwoSevenCutGuards","targetGuard"],
["Terminal22N12OneCoefficientRestrictionGuards","restrictionGuard"],["HeadDomains","headDomain"],["OuterHead","headDigit"],
["Terminal22Selected16ResidualThrough27Guards","oneGuard_early_eq"]
])pick(m,n.split(" "));
for(const [k,d]of Object.entries(load("semantic_fresh_code3_literal_records")))rows.push({...d,role:"literal",literal_key:k});
for(const [k,names]of [
["semantic_fresh_forced22_declarations","forced22_3At"],["semantic_fresh_forced23_declarations","forced23_1At"],
["semantic_fresh_old_column_trees_declarations","fTree23"],["semantic_fresh_old_two_tree23_declarations","priorTree23 oneTree23"],
["semantic_fresh_old_three_tree23_declarations","oneTree23 twoTree23"],["semantic_fresh_earlier_tree23_declarations","oneTree23 twoTree23"]
])for(const name of names.split(" "))rows.push({...load(k).find(x=>x.name===name),role:"forest_binding"});
const bytes=new Map();
for(const d of rows){const s=sources.get(d.module);ck("source "+d.qualified_name,!!s&&s.pin.git_blob===d.source.git_blob);
if(!bytes.has(s.module))bytes.set(s.module,H.utf8(s.text));
const actual=bytes.get(s.module).slice(d.start_byte,d.end_byte),expected=H.utf8(d.full);
ck("interval "+d.qualified_name,actual.length===expected.length&&actual.every((v,i)=>v===expected[i]));
ck("split "+d.qualified_name,d.type+d.separator+d.body===d.full);ck("full pin "+d.qualified_name,H.pin(d.full).git_blob===d.full_pin.git_blob);
d.type_pin=H.pin(d.type);d.body_pin=H.pin(d.body);}
const used=new Set(rows.map(x=>x.module)),sm=[...sources.values()].filter(x=>used.has(x.module));
const value={schema:"p196-fresh-code3-step22-complete-source-api-v1",subject:own.pin,records:rows,
source_map:sm.map(x=>({module:x.module,path:x.path,pin:x.pin,imports:[...x.text.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),qualification:"EXACT_RETAINED_SOURCE_NO_NEW_NATIVE_CLAIM"})),
counts:{own:rows.filter(x=>x.role==="own").length,called:rows.filter(x=>x.role!=="own").length,whole_sources:sm.length},
qualification:"Conditional actual theorem requires Certificate; no instance asserted. Complete source intervals/types/bodies bound; no prior native qualification promoted."};
const serialized=JSON.stringify(value,null,2)+"\n",artifact={text:serialized,pin:H.pin(serialized),value};
store("semantic_fresh_code3_api_artifact",artifact);store("semantic_fresh_code3_source_map",sm);
store("semantic_fresh_code3_preparation_static",{schema:"p196-fresh-code3-preparation-static-v1",checks,counts:{checks:checks.length,failures:0},predicate_evaluations:0,native_invocations:0});
return{pin:artifact.pin,counts:value.counts,checks:checks.length};
}
