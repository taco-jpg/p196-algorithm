function checkStockPacket(x,H){
 const out=[];const ck=(name,p)=>out.push({name,pass:!!p}),eq=H.equal;
 const id=(s,p)=>{const z=H.textPin(s);return z.git_blob===p.git_blob&&z.bytes===p.bytes&&z.sha256===p.sha256;};
 const s=x.source,d=x.driver,t=x.types,cl=x.closure;
 ck("source exact",id(s,t.source));ck("driver exact",id(d,t.driver));
 ck("exact imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.OriginalArithmeticGuard.OriginalNineInterior","P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]));
 ck("no proof placeholders",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b|^#eval/m.test(s));
 ck("fourteen declarations",t.own_declarations.length===14);ck("three private helpers",t.own_declarations.filter(z=>z.visibility==="private").length===3);ck("eleven public types",t.public_contracts.length===11);
 ck("source declaration inventory",eq([...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),t.own_declarations.map(z=>z.name)));
 for(const z of t.own_declarations){
  ck("whole declaration "+z.name,s.slice(z.source_start_utf16,z.source_end_utf16)===z.full_declaration);
  ck("header "+z.name,z.full_declaration.startsWith(z.full_header+" :="));
  ck("header identity "+z.name,id(z.full_header,z.header_identity));
  ck("declaration identity "+z.name,id(z.full_declaration,z.declaration_identity));
  ck("full type "+z.name,z.full_type===(z.binders?"∀ "+z.binders+",\n  "+z.return_type:z.return_type));
 }
 ck("eleven driver examples",(d.match(/^example\b/gm)||[]).length===11);
 ck("driver child namespace",d.includes("namespace "+t.module+".TypeAudit"));
 ck("driver noncomputable scope",d.includes("noncomputable section"));
 ck("Word annotations qualified",!/(?:[:(]|\u2192)\s*Word\b/.test(s+d));
 for(const z of t.public_contracts){
  const h=z.full_header.replace(/^(?:def|theorem)\s+\S+/,"example")+" := by\n  exact "+z.qualified_name+(z.explicit_arguments.length?" "+z.explicit_arguments.join(" "):"");
  ck("driver full type "+z.name,d.includes(h));
 }
 ck("eight exact source audits",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>t.module+"."+m[1]),t.ordered_audits)&&t.ordered_audits.length===8);
 ck("driver exact audit order",eq([...d.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.ordered_audits));
 const inv=x.inverse;ck("prior source identity",id(inv.before.text,inv.before.pin));ck("inverse current identity",id(inv.after.text,inv.after.pin));ck("inverse current text",inv.after.text===s);
 let r=inv.before.text;
 for(const[k,e]of inv.operations.entries()){ck("insertion before "+k,r.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);r=r.slice(0,e.before_start_utf16)+e.after+r.slice(e.before_start_utf16+e.before.length);}
 ck("whole insertion forward",r===s);
 for(const[k,e]of [...inv.operations].reverse().entries()){ck("insertion after "+k,r.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);r=r.slice(0,e.after_start_utf16)+e.before+r.slice(e.after_start_utf16+e.after.length);}
 ck("whole insertion reverse",r===inv.before.text);
 const added=new Set(["inputWindow_constant","cut_loop_of_actual_repeat","actual_eighteen_repeated_cut","actual_nine_repeated_cut"]);
 for(const z of t.own_declarations.filter(z=>!added.has(z.name)))ck("prior literal body "+z.name,inv.before.text.includes(z.full_declaration));
 const modules=new Map(cl.nodes.map(n=>[n.module,n]));
 ck("eighteen modules",modules.size===18);ck("no missing imports",cl.missing.length===0);ck("twenty-one project edges",cl.counts.project_edges===21);ck("one SDK edge",cl.counts.sdk_edges===1);
 for(const n of cl.nodes){ck("whole source identity "+n.module,id(n.source_text,n.source));ck("literal imports "+n.module,eq([...n.source_text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),n.imports));}
 for(const z of x.direct){
  const n=modules.get(z.module);
  ck("contract owner "+z.name,!!n&&id(n.source_text,z.source));
  ck("contract exact extent "+z.name,n.source_text.slice(z.source_start_utf16,z.source_end_utf16)===z.full_declaration);
  ck("contract header identity "+z.name,id(z.full_header,z.header_identity));
  ck("contract declaration identity "+z.name,id(z.full_declaration,z.declaration_identity));
 }
 ck("twenty-five direct contracts",x.direct.length===25);
 for(const n of cl.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER")){
  const r=x.adoption.accepted.find(z=>z.module===n.module)||x.cache.restored_rows.find(z=>z.module===n.module);
  ck("actual source binding "+n.module,!!r&&id(n.source_text,r.source));
  ck("actual object binding "+n.module,!!r&&eq(n.object,r.object));
 }
 ck("sixteen actual providers",cl.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER").length===16);
 const nine=modules.get("P196.OriginalArithmeticGuard.OriginalNineInterior");
 ck("Nine current Guard17 identity",id(nine.source_text,x.guard17.source_peers[0].source));
 ck("own source outside Guard17",!x.guard17.source_peers.some(z=>z.source.git_blob===t.source.git_blob));
 const fragments=[
 ["original accepted row","(haccept : M.accepts (foldPrefix L q))"],
 ["literal actual prefix repeat","M.run M.start (inputWindow q 0 (cut + n)) =\n        M.run M.start (inputWindow q 0 cut)"],
 ["literal intervening constant window","(hstock : ∀ j : Nat, j < n → q (cut + j) = digit)"],
 ["existing common suffix reuse","have hdist := common_suffix_distinguishes M"],
 ["existing run-append reuse","inputWindow_constant q cut n digit hstock, M.run_append"],
 ["existing successor closure","have hs := ready_step_accepted M hc hr hm"],
 ["two eighteen anchors","(hfirst : q i = 18) (hsecond : q (i + 1) = 18)"],
 ["positive eighteen interval reserve","(hn : 0 < n) (hreserve : i + 1 + n ≤ L / 2)"],
 ["one nine anchor","(i : Nat) (hi : i < L / 2) (hfirst : q i = 9)"],
 ["same nine carry bits","nineDigit (actualState L q i).low\n          (actualState L q i).high"],
 ["optional terminal extra","(terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList"],
 ["optional terminal center","(terminalCenter (actualState L q (L / 2)) (inputCenter L q))"],
 ["zero insertion original fold","cutInput digit L q cut 0 = foldPrefix L q"]
 ];for(const[n,z]of fragments)ck(n,s.includes(z));
 ck("no repeat existence or cofinal assertion",!t.public_contracts.some(z=>/\b(?:Profile|MaximalProfile)\b|∃/.test(z.full_type)));
 return{schema:"P196_ACCEPTED_STOCK_CUT_COMPLETE_AUTHOR_CHECKS_V1",comparisons:out.length,findings:out.filter(z=>!z.pass),checks:out,scope:"Exact text, contracts, inverse and authority checks only; no Lean, source, driver, provider, certificate or trajectory execution."};
}