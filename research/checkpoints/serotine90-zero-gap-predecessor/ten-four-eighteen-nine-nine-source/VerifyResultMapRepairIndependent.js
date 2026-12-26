function verifyActual244ResultRepair(I) {
 const U=Function(I.byte_utility+"\nreturn P196RawDataBytes;")(),checks=[];
 const ck=(label,pass,details)=>{checks.push({label,pass:!!pass,...(details===undefined?{}:{details})});if(!pass)throw Error(label);};
 const id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sameSet=(a,b)=>a.length===new Set(a).size&&b.length===new Set(b).size&&a.length===b.length&&a.every(x=>b.includes(x));
 const inv=JSON.parse(I.inverse_source),files={},pairs=[];let stageCount=0,positionCount=0;
 ck("Exact saved repair inverse",id(I.inverse_source).computed_git_blob==="e7e7896777bb79ecf5f117ab315a7c8953dcf8f1");
 ck("Complete fourteen-file scope",inv.files.length===14&&new Set(inv.files.map(x=>x.path)).size===14);
 const pinMap=Object.fromEntries(inv.files.map(x=>[x.original,x.repaired.computed_git_blob]));
 for(const f of inv.files){
  const n=f.path.split("/").pop(),before=I.baseline_files[n].source;
  ck("Original file identity: "+n,id(before).computed_git_blob===f.original);
  let after=before;
  for(const s of f.stages){
   if(after.split(s.before).length-1!==s.occurrences)throw Error("Forward occurrence "+n);
   if(s.kind==="Propagate exact content pin"&&(!/^[0-9a-f]{40}$/.test(s.before)||pinMap[s.before]!==s.after))throw Error("Unbound pin substitution "+n);
   after=after.split(s.before).join(s.after);stageCount++;positionCount+=s.occurrences;
  }
  const actual=id(after);if(!eq(actual,f.repaired))throw Error("Selected identity "+n);
  let reverse=after;
  for(const s of [...f.stages].reverse()){if(reverse.split(s.after).length-1!==s.occurrences)throw Error("Inverse occurrence "+n);reverse=reverse.split(s.after).join(s.before);}
  ck("Complete selected identity and whole inverse: "+n,reverse===before);
  files[n]={source:after,...actual};pairs.push({file:n,original:f.original,repaired:actual.computed_git_blob,stages:f.stages.length,positions:f.stages.reduce((a,s)=>a+s.occurrences,0)});
 }
 ck("Exact27 stages /30 positions, nine changed /five literal",stageCount===27&&positionCount===30&&pairs.filter(x=>x.original!==x.repaired).length===9&&pairs.filter(x=>x.original===x.repaired).length===5);
 function constants(s){const open="_CONSTANTS = json.loads(r'''",close="''')\nglobals().update(_CONSTANTS)";const a=s.indexOf(open),b=s.lastIndexOf(close);if(a<0||b<a)throw Error("Constants boundary");return JSON.parse(s.slice(a+open.length,b));}
 const oldT=constants(I.baseline_files["target_constants.py"].source),newT=constants(files["target_constants.py"].source);
 const endpoint="P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineWidthThirteenShape.four_incoming_ten_four_eighteen_nine_width_thirteen_center_shape";
 const short=endpoint.split(".").pop(),pos=I.shape_source.indexOf("theorem "+short),end=I.shape_source.indexOf(" := by",pos),header=I.shape_source.slice(pos,end);
 function result(header){let p=0,b=0,c=0;for(let i=0;i<header.length;i++){const ch=header[i];if(ch==="(")p++;else if(ch===")")p--;else if(ch==="[")b++;else if(ch==="]")b--;else if(ch==="{")c++;else if(ch==="}")c--;else if(ch===":"&&p===0&&b===0&&c===0)return header.slice(i+1).trim();}throw Error("Result boundary");}
 ck("Exact frozen centre source",id(I.shape_source).computed_git_blob==="ca277d494e6156ebd213220cacbe97c7fc9b0533");
 const api=JSON.parse(I.shape_api_source);
 ck("Exact frozen primary API",id(I.shape_api_source).computed_git_blob==="041ce9cf89716cd0cd76b7e9dea5b69d2c89c792");
 ck("Primary API, effective full type and source header agree",api.endpoints[0].full_public_type===header&&I.shape_type_row.full_public_type===header&&oldT.APPLICATION_PUBLIC_TYPES[endpoint]===header&&newT.APPLICATION_PUBLIC_TYPES[endpoint]===header);
 ck("Exact full24 imported audit agrees",id(I.shape_audit_source).computed_git_blob==="53cd844fdd823d19805b44e4bc73d4938a72683a"&&I.shape_audit_source.includes(header.replace("theorem "+short,"example")+" := by"));
 ck("Original omission is exactly the full24 result key",!Object.hasOwn(oldT.APPLICATION_RESULT_TYPES,endpoint)&&Object.keys(oldT.APPLICATION_RESULT_TYPES).length===10&&Object.keys(oldT.APPLICATION_PUBLIC_TYPES).length===11&&oldT.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]===24);
 ck("Repaired exact result is independently derived from the frozen source",newT.APPLICATION_RESULT_TYPES[endpoint]===result(header));
 ck("Only constants result map changes",eq(Object.keys(oldT).filter(k=>!eq(oldT[k],newT[k])),["APPLICATION_RESULT_TYPES"]));
 ck("Existing ten result values stay literal",Object.keys(oldT.APPLICATION_RESULT_TYPES).every(k=>oldT.APPLICATION_RESULT_TYPES[k]===newT.APPLICATION_RESULT_TYPES[k]));
 ck("Eleven result keys follow exact endpoint order",eq(Object.keys(newT.APPLICATION_RESULT_TYPES),newT.APPLICATION_AUDITS));
 ck("Every selected result equals its complete header clause",newT.APPLICATION_AUDITS.every(k=>newT.APPLICATION_RESULT_TYPES[k]===result(newT.APPLICATION_PUBLIC_TYPES[k])));
 function guard(s){const a=s.indexOf("def require_target_contract"),b=s.indexOf("\ndef ",a+1);return s.slice(a,b<0?s.length:b);}
 const oldGuard=guard(I.baseline_files["native9_inputs.py"].source),newGuard=guard(files["native9_inputs.py"].source);
 ck("Actual require_target_contract body stays byte-exact",oldGuard===newGuard);
 const packet=files["native9_inputs.py"].source.match(/^PACKET = "([^"]+)"$/m)[1];
 function run(t){
 const rows=[],ck=(label,ok,detail)=>rows.push({label,pass:!!ok,...(detail?{detail}:{})});
 const modules=t.APPLICATION_MODULES,endpoints=t.APPLICATION_AUDITS,counts=Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),graph=Object.fromEntries(t.APPLICATION_SOURCE_GRAPH.map(x=>[x.module,x])),gkeys=Object.keys(graph);
 ck("Packet changed",t.APPLICATION_PACKET===packet);
 ck("Exact9/11 scope required",modules.length===9&&new Set(modules).size===9&&endpoints.length===11&&new Set(endpoints).size===11);
 ck("Full argument contract changed",eq(counts,[8,0,10,10,23,9,9,9,9,24,9])&&counts.reduce((a,b)=>a+b,0)===120);
 ck("Standard import allowance changed",eq(t.APPLICATION_STANDARD_IMPORTS,[]));
 ck("Exact21-node closure required",t.APPLICATION_IMPORTED_MODULES.length===12&&new Set(t.APPLICATION_IMPORTED_MODULES).size===12&&t.APPLICATION_SOURCE_GRAPH.length===21);
 ck("Source graph repeats or omits a module",gkeys.length===21&&modules.every(x=>gkeys.includes(x))&&new Set(modules).size<gkeys.length);
 ck("Imported project closure changed",sameSet(t.APPLICATION_IMPORTED_MODULES,gkeys.filter(x=>!modules.includes(x))));
 ck("Endpoint ordering changed",eq(modules.flatMap(m=>t.APPLICATION_ENDPOINTS[m]),endpoints));
 const pkeys=Object.keys(t.APPLICATION_PUBLIC_TYPES),rkeys=Object.keys(t.APPLICATION_RESULT_TYPES),ckeys=Object.keys(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS);
 ck("Full type/result maps changed",sameSet(pkeys,rkeys)&&sameSet(rkeys,ckeys)&&sameSet(ckeys,endpoints),{public:pkeys.length,result:rkeys.length,arity:ckeys.length,endpoints:endpoints.length,missing_result:endpoints.filter(x=>!rkeys.includes(x)),unexpected_result:rkeys.filter(x=>!endpoints.includes(x))});
 ck("Imported full examples changed",eq(t.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),endpoints)&&eq(t.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.explicit_arguments),counts));
 ck("Source axiom declarations changed",eq(modules.flatMap(m=>t.APPLICATION_SOURCE_AUDITS[m]),endpoints));
 for(const module of modules){
  ck("Graph/source pin mismatch: "+module,graph[module]?.git_blob===t.APPLICATION_BLOBS[module]);
  ck("Fresh dependency list changed: "+module,eq(t.APPLICATION_FRESH_DEPENDENCIES[module],t.APPLICATION_IMPORTS[module].filter(dep=>modules.includes(dep))));
  for(const dep of t.APPLICATION_IMPORTS[module]){
   ck("Unbound project import: "+module+" <- "+dep,dep in graph);
   if(modules.includes(dep))ck("Fresh source order is not topological: "+module+" <- "+dep,modules.indexOf(dep)<modules.indexOf(module));
  }
 }
 ck("Fresh product path scope changed",t.APPLICATION_FRESH_PRODUCT_PATHS.length===63&&new Set(t.APPLICATION_FRESH_PRODUCT_PATHS).size===63);
 ck("Conditional product inventory changed",t.PLANNED_PARENT_MODULES_IF_ORIGINAL239_SUCCEEDS.length===63&&t.PLANNED_RETAINED_MODULES_IF_ORIGINAL239_SUCCEEDS.length===64&&t.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS.length===448);
 ck("Fresh and retained products overlap",!t.APPLICATION_FRESH_PRODUCT_PATHS.some(x=>t.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS.includes(x)));
 return rows;
}
 const beforePredicates=run(oldT),afterPredicates=run(newT);
 ck("All18 source require predicates are represented", (newGuard.match(/\brequire\(/g)||[]).length===18&&Array.from(newGuard.matchAll(/,\s*"([^"]+)"\)/g),m=>m[1]).every(message=>beforePredicates.some(x=>x.label===message||x.label.startsWith(message+": "))));
 ck("Original57 instances reproduce the single reported failure",beforePredicates.length===57&&beforePredicates.filter(x=>!x.pass).length===1&&beforePredicates.find(x=>!x.pass).label==="Full type/result maps changed");
 ck("Repaired57 instances all pass",afterPredicates.length===57&&afterPredicates.every(x=>x.pass));
 const oldM=JSON.parse(I.baseline_files["candidate-inputs.json"].source),M=JSON.parse(files["candidate-inputs.json"].source),core=files["restore_inputs.py"].source;
 ck("Manifest59 fields remain complete with NULLbase",Object.keys(M).length===59&&eq(Object.keys(M),Object.keys(oldM))&&M.base_commit===null);
 ck("Only manifest restorer, helper map and result map change",eq(Object.keys(oldM).filter(k=>!eq(oldM[k],M[k])),["restorer_source_git_blob","audit_result_types","helper_blobs"]));
 ck("Manifest restorer and result map bind selected content",M.restorer_source_git_blob===files["restore_inputs.py"].computed_git_blob&&eq(M.audit_result_types,newT.APPLICATION_RESULT_TYPES));
 const helper=JSON.parse(core.match(/HELPER_BLOBS = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 ck("Core and manifest helper maps match exactly",eq(helper,M.helper_blobs));
 const helperChecks=Object.entries(helper).map(([name,pin])=>({name,pass:files[name]?files[name].computed_git_blob===pin:oldM.helper_blobs[name]===pin}));
 ck("Fifteen helper/authority pin bindings resolve",helperChecks.length===15&&helperChecks.every(x=>x.pass));
 const pins=JSON.parse(files["workflow.yml"].source.match(/          pins = (\{[\s\S]*?\n          \})/)[1]);
 const workflowChecks=Object.entries(pins).map(([name,pin])=>({name,pass:files[name]?files[name].computed_git_blob===pin:helper[name]===pin}));
 ck("Sixteen workflow pin bindings resolve",workflowChecks.length===16&&workflowChecks.every(x=>x.pass));
 ck("Registry, imported runner, checker, fetcher and original239 spec remain literal",["Registry.json","run_imported_audits.py","check.py","fetch_original239.py","original239-spec.json"].every(n=>files[n].source===I.baseline_files[n].source));
 ck("Source, audit, public type, ownership and resource maps remain literal",["APPLICATION_MODULES","APPLICATION_BLOBS","APPLICATION_SOURCE_INPUTS","APPLICATION_PUBLIC_TYPES","APPLICATION_ARGUMENT_ORDER","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_IMPORTED_AUDIT_INPUTS","APPLICATION_SOURCE_GRAPH","RESOURCE_LIMITS","ORIGINAL423","PARENT239_REQUIRED_DEPENDENCY_SOURCES"].every(k=>eq(oldT[k],newT[k])));
 ck("No runtime or authority relaxation is claimed",inv.mathematical_sources_changed===0&&inv.validation_guards_changed===0&&I.python_execution===false&&I.native_execution===false&&I.provider_actions===0&&I.ref_actions===0);
 return {schema:"p196-actual244-result-repair-independent-checks-v1",status:"PASS_SOURCE_ONLY_REPAIRED_PREDICATES",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failures:0,records:checks,whole_inverse:{files:pairs,stages:stageCount,positions:positionCount},data_predicates:{actual_function_literal:newGuard,source_require_count:18,before:beforePredicates,after:afterPredicates},pin_closure:{helpers:helperChecks,workflow:workflowChecks},exact_missing_result:{endpoint,result:result(header)},limitations:["Pure-JS evaluation of the complete unchanged Python function's data predicates; Python/controller/native execution count0.","Prior author444 and independent123 reviews remain historical source checks; this review explicitly reproduces the omitted-result failure.","This source-only repair creates no proof, acquisition, replay, acceptance or runtime evidence."]};
}