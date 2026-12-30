function reviewGlobal45(source,finite,apis,cache,domain,graph,priorGraph,declFn,pinFn){
 const checks=[];const ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail?{detail}: {})});if(!pass)throw Error(id);};
 const exact=JSON.parse(finite.match(/\| 45 => (\[.*\])\n/)[1]);
 const refined=exact.filter(q=>JSON.stringify(q)!=="[4,5,10,9]");
 ck("literal97",exact.length===97);ck("literal96",refined.length===96);
 ck("one-removal",exact.filter(q=>JSON.stringify(q)==="[4,5,10,9]").length===1);
 ck("twelve-fourteen-retained",refined.some(q=>JSON.stringify(q)==="[4,5,12,14]"));
 ck("saved-original",JSON.stringify(domain.original)===JSON.stringify(exact));ck("saved-refined",JSON.stringify(domain.refined)===JSON.stringify(refined));
 const declarations=declFn(source,pinFn);ck("four-complete-declarations",declarations.length===4);
 ck("three-axiom-prints",(source.match(/^#print axioms /gm)||[]).length===3);
 ck("no-proof-holes",!/(?:^|\s)(?:sorry|admit|axiom|native_decide)(?:\s|$)/m.test(source.replace(/^#print axioms.*$/gm,"")));
 ck("filter-definition",/\(Terminal53\.terminalDomain 45\)\.filter \(fun q => decide \(q ≠ \[4,5,10,9\]\)\)/.test(source));
 const endpoint=declarations.find(x=>x.name==="caps_phase45_global_domain");
 ck("exact-original-five-inputs",endpoint.full_type.includes("(width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)")&&endpoint.full_type.includes("(b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)"));
 ck("no-extra-input",!/(hw|h27|h36|h45|hN)/.test(endpoint.full_type));
 ck("same-actual-row",(endpoint.full_type.match(/rows.getD \(b\+45\) \[\]/g)||[]).length===1);
 ck("unchanged-terminal-call",source.includes("Terminal53Caps.caps_offset_terminal_profile width rows hc b hb"));
 ck("same-phase-terminal-call",source.includes("profile 45 (by decide) (by decide)"));
 ck("unchanged-exclusion-call",source.includes("Terminal45TenNineCut.caps_phase45_ten_nine_impossible\n    width rows hc b hb forbidden"));
 ck("finite-proof-kernel",source.includes("globalDomain45.length = 96 := by\n  decide +kernel"));
 const fullApis=[];for(const a of apis.entries){const c=cache[a.source.git_blob];ck("full-source-"+a.name,!!c&&pinFn(c.text).git_blob===a.source.git_blob);ck("full-api-in-source-"+a.name,c.text.includes(a.full));const ds=declFn(a.full+"\nend API",pinFn),d=ds.find(x=>x.name===a.name);ck("complete-type-"+a.name,d&&d.full_type.trim()===a.type.trim());ck("complete-body-"+a.name,d&&d.full_body.replace(/^:=\s*/,"").trim()===a.body.trim());fullApis.push({module:a.module,source:a.source,...d});}
 ck("five-complete-apis",fullApis.length===5);ck("53-originals",graph.modules.length===53);
 for(const m of graph.modules)ck("retained-imports-"+m.module,JSON.stringify(m.imports)===JSON.stringify(priorGraph.imports[m.module]));
 return {schema:"p196-global45-independent-comparison-v1",status:"PASS_SOURCE_MATH_API_ONLY_NOT_INVOKED",checks,complete_declarations:declarations,complete_apis:fullApis,domain:{original:exact,refined,removed:[[4,5,10,9]]},graph:{modules:54,originals:53,imports:graph.modules},new_model_calls:0,Lean_invocations:0};
}