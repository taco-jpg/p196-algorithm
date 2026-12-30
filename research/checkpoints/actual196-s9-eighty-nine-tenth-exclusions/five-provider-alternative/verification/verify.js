function(input,H){
 const checks=[],check=(label,ok)=>checks.push({label,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>eq(H(s),p),d=input.delta;
 for(const [key,actual,original] of [["source",input.source,input.original_source],["audit",input.audit,input.original_audit]]){
  check(key+" exact alternative and original pins",pin(actual,d[key].after)&&pin(original,d[key].before));
  let r=actual,ok=true;for(const f of [...d[key].frames].reverse()){if(r.slice(f.offset,f.offset+f.after.length)!==f.after){ok=false;break;}r=r.slice(0,f.offset)+f.before+r.slice(f.offset+f.after.length);}
  check(key+" exact measured inverse",ok&&r===original);
 }
 check("exact five source edits and two complete audit removals",d.source.frames.length===5&&d.audit.frames.length===2);
 const type=input.api.endpoints[0];check("complete public type and caller list unchanged",eq(type,input.original_api.endpoints[0])&&input.source.includes("theorem "+type.name+type.raw_type+" := by")&&input.audit.includes("example"+type.raw_type+" := by"));
 check("entire original declaration payload retained from dead words onward modulo two calls",input.source.slice(input.source.indexOf("def deadTenWords")).replace("width_four_positive\n","Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive\n").replace("previous_columns k W d clock can","Direct196Overflow.ZeroGapASecondActual.previous_columns k W d clock can")===input.original_source.slice(input.original_source.indexOf("def deadTenWords")));
 check("both helper proof bodies literal and attributed",d.copied_helpers.length===2&&d.copied_helpers.every((x,i)=>x.original_declaration.slice(x.original_declaration.indexOf(" := by"))===x.new_declaration.slice(x.new_declaration.indexOf(" := by"))&&input.source.includes(x.new_declaration)&&input.original_helper_sources[i].includes(x.original_declaration)&&pin(input.original_helper_sources[i],x.original_source)));
 check("original exact helper parameter/result types preserved",d.copied_helpers.every(x=>x.original_declaration.slice(x.original_declaration.indexOf("\n"),x.original_declaration.indexOf(" := by"))===x.new_declaration.slice(x.new_declaration.indexOf("\n"),x.new_declaration.indexOf(" := by"))));
 const originalMap=new Map(input.original_closure.accepted_providers.map(x=>[x.module,x]));
 check("five accepted rows are literal original identities",input.closure.accepted_providers.length===5&&input.closure.accepted_providers.every(x=>eq(x,originalMap.get(x.module))));
 const own=new Map(input.closure.accepted_providers.map(x=>[x.module,x]));check("exact closed import cone without surplus modules",input.closure.direct_imports.every(x=>own.has(x))&&input.closure.accepted_providers.every(x=>x.imports.every(y=>y==="Std"||y==="Lean"||own.has(y)))&&input.closure.graph.holes.length===0&&input.closure.graph.cycles.length===0&&input.closure.pending_dependency_count===0);
 const sourceImports=input.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));check("new source imports match five-provider closure",eq(sourceImports,["Lean",...input.closure.direct_imports]));
 check("exact16,326,522-byte ten-role context",input.closure.source_bytes===257234&&input.closure.object_bytes===16069288&&input.closure.source_bytes+input.closure.object_bytes===16326522);
 check("only two internalized imported interfaces removed",input.api.imported_interfaces.length===5&&eq(input.api.imported_interfaces,input.original_api.imported_interfaces.filter(x=>!["actual_width_four_positive","previous_columns"].includes(x.name))));
 check("all five complete remaining interface audit calls survive",input.api.imported_interfaces.every(x=>input.audit.includes("example"+x.raw_type+" := by\n  exact "+x.qualified_name+" "+x.explicit_callers.join(" "))));
 check("four existing foundational supplier declarations available",input.helper_suppliers.length===4&&input.helper_suppliers.every(x=>(x.name==="canonical_unique"?input.palindrome_source:input.foundation_source).includes("theorem "+x.name+x.raw_type+" := by")));
 check("original canonical predecessor namespaces available",input.source.includes("open DecimalWidthGrowth")&&input.source.includes("SevenColumnKernel.PalindromeBridge.canonical_unique hnext hcan")&&input.source.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
 check("no imported original106-only helper names remain at call sites",!input.source.includes("Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive")&&!input.source.includes("Direct196Overflow.ZeroGapASecondActual.previous_columns"));
 check("no source proof placeholders or custom axioms",![input.source,input.audit].some(x=>/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s/m.test(x)));
 check("exact same two source axiom prints",eq(input.source.split("\n").filter(x=>x.startsWith("#print axioms")),input.original_source.split("\n").filter(x=>x.startsWith("#print axioms"))));
 return{schema:"P196_FIVE_PROVIDER_RELOCATION_PREPARATION_V1",status:"ALTERNATIVE_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,scope:"Exact source relocation, whole API and existing accepted dependency projection. No inverse or native execution; old106 candidate remains preserved and uninvoked.",native_invocations:0,accepted_provider_replays:0};
}
