function checkFourFlatNinth(I,H){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 const S=I.files["SelectedConditionalNinthFlatScalar.lean"].text;
 const A=I.files["SelectedConditionalNinthFlatScalar.full1.audit.lean"].text;
 const Q=I.files["SelectedConditionalNinthFlatScalar.imported.lean"].text;
 const P=JSON.parse(I.files["dependency_plan.json"].text),C=JSON.parse(I.files["contracts.json"].text);
 function exact(name,f){check(name,same(H.pin(f.text),f.pin));}
 for(const[k,v]of Object.entries(I.files))exact("exact complete "+k,v);
 exact("pending middle complete source",I.pending_middle);
 exact("original argument complete source",I.original_argument);
 exact("tail consumer API complete source",I.tail_consumer_api);
 function header(body,name){const a=body.indexOf("theorem "+name),b=body.indexOf(" := by",a);if(a<0||b<0)throw Error("missing exact declaration");return body.slice(a,b);}
 function args(h){let i=h.indexOf("("),out=[];while(i<h.length&&h[i]==="("){const a=i++;let d=1;while(i<h.length&&d){if(h[i]==="(")d++;else if(h[i]===")")d--;i++;}if(d)throw Error("unbalanced argument");const s=h.slice(a+1,i-1),c=s.indexOf(":");for(const name of s.slice(0,c).trim().split(/\s+/))out.push({name,type:s.slice(c+1).trim()});while(i<h.length&&/\s/.test(h[i]))i++;}return out;}
 function terms(s){const out=[];let i=0;while(i<s.length){while(/\s/.test(s[i]??"")&&i<s.length)i++;if(i===s.length)break;const a=i;if(s[i]==="("){let d=0;do{if(s[i]==="(")d++;else if(s[i]===")")d--;i++;}while(i<s.length&&d);}else while(i<s.length&&!/\s/.test(s[i]))i++;out.push(s.slice(a,i));}return out;}
 const h=header(S,"four_flat_conditional_ninth_scalar"),xs=args(h);
 check("exact complete89 declaration",xs.length===89&&same(xs,C.arguments)&&norm(h)===norm(C.header));
 check("all argument names distinct",new Set(xs.map(x=>x.name)).size===89);
 for(const x of xs)check("full audited binder "+x.name,norm(A).includes(norm("("+x.name+" : "+x.type+")"))||norm(A).includes(norm(C.header.slice(C.header.indexOf("("),C.header.lastIndexOf(" :\n")))));
 const cut=h.lastIndexOf(" :\n"),params=h.slice(h.indexOf("\n")+1,cut),claim=h.slice(cut+3);
 const expectedA="import "+C.module+"\n\n#check (@"+C.endpoint+" :\n  ∀\n"+params+",\n"+claim+")\n\n#print axioms "+C.endpoint+"\n";
 const expectedQ="import "+C.module+"\n\n#print axioms "+C.endpoint+"\n";
 check("whole full audit equals complete source type",A===expectedA);
 check("whole imported audit exact",Q===expectedQ);
 check("one theorem zero predicates",(S.match(/^theorem /gm)||[]).length===1&&!/^def /m.test(S));
 check("exact source axiom query",(S.match(/^#print axioms /gm)||[]).length===1&&S.includes("#print axioms four_flat_conditional_ninth_scalar"));
 check("no proof hole or custom axiom",!/\b(sorry|admit|native_decide|by_contra)\b/.test(S)&&!/^axiom /m.test(S));
 const imports=s=>Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]);
 const parent="P196.Direct196Overflow.SelectedMiddleSeventhFlatScalar";
 check("exact new imports",same(imports(S),["Lean",parent]));
 check("exact pending parent imports",same(imports(I.pending_middle.text),["Lean"]));
 check("zero accepted source providers",Object.keys(P.accepted_providers).length===0);
 check("sole pending supplier",same(Object.keys(P.pending_providers),[parent]));
 check("pending parent source literal",same(P.pending_providers[parent].source,I.pending_middle.pin)&&P.pending_providers[parent].object===null);
 check("sole uncompiled target",P.targets.length===1&&P.targets[0].object===null&&P.targets[0].module===C.module);
 check("exact source plan target pins",same(P.targets[0].source,H.pin(S))&&same(P.targets[0].audit,H.pin(A))&&same(P.targets[0].imported_audit,H.pin(Q)));
 check("minimal two-node project graph",Object.keys(P.graph).length===2&&same(P.graph[parent],["Lean"])&&same(P.graph[C.module],["Lean",parent])&&P.project_edge_count===1);
 check("topology includes parent before child",same(P.topological_order,[parent,C.module]));
 const parentHeader=header(I.pending_middle.text,"four_flat_middle_seventh_scalar"),oldArgs=args(parentHeader);
 const marker="_root_.Direct196Overflow.SelectedMiddleSeventhFlatScalar.four_flat_middle_seventh_scalar";
 const callStart=S.indexOf(marker)+marker.length,callEnd=S.indexOf("\n    refine",callStart);
 const call=terms(S.slice(callStart,callEnd));
 check("one whole pending supplier call",S.split(marker).length===2&&call.length===oldArgs.length&&oldArgs.length===47);
 const map={t:"12",tCases:"(Or.inr rfl)",middlePort:"(fun _ => ⟨one,cZero⟩)"};
 for(let i=0;i<oldArgs.length;i++){
  const p=oldArgs[i],want=map[p.name]??p.name;
  check("exact middle argument "+p.name,norm(call[i])===norm(want));
  if(!Object.hasOwn(map,p.name)){const got=xs.find(x=>x.name===p.name);check("same middle argument type "+p.name,!!got&&norm(got.type)===norm(p.type.replace(/\bt\b/g,"12")));}
 }
 const byName=Object.fromEntries(xs.map(x=>[x.name,x.type]));
 const requiredReverse={
 uReverse:"uf6=(12+uf7)/10",uReverse8:"uf7=(q+uf8)/10",uReverse9:"uf8=(n+uf9)/10",
 r3Reverse:"b=(r3t+c)/10",r3Reverse8:"c=(r3q+c8)/10",r3Reverse9:"c8=(r3n+c9)/10",
 r2Reverse:"e=(r2t+f)/10",r2Reverse8:"f=(r2q+f8)/10",r2Reverse9:"f8=(r2n+f9)/10",
 r1Reverse:"g=(r1t+h)/10",r1Reverse8:"h=(r1q+h8)/10",r1Reverse9:"h8=(r1n+h9)/10"};
 for(const[k,v]of Object.entries(requiredReverse))check("actual reverse relation "+k,norm(byName[k])===norm(v));
 check("all16 reflected carry bounds",xs.filter(x=>/bit$/.test(x.name)).length===16);
 check("all20 forward cells",["ur3","r3r2","r2r1","r1d"].every(p=>["f","s","t","q","n"].every(v=>Object.hasOwn(byName,p+v))));
 check("positive ninth explicit",norm(byName.nPositive)==="1≤n");
 check("eighth lower upper explicit",norm(byName.qLower)==="9≤q"&&norm(byName.qUpper)==="q≤10");
 check("derive first-image seventh zero before supplier call",S.indexOf("have firstEighthSmall")<callStart&&S.indexOf("have cZero : c=0")<callStart);
 check("conditional carries remain actual reverse constraints",S.includes("have zeroEighthCarries : f8=0 ∧ h8=0")&&S.includes("have ninthCaps"));
 check("ninth lower bounds and exact final values present",S.includes("have firstNinthLower : 3≤r3n")&&S.includes("have secondNinthLower : 6≤r2n")&&S.includes("have ninthValues : f9=0 ∧ r1n=9 ∧ h9=0"));
 check("no unconditional orbit or false theorem",!/\bCanonical\b|\borbit\b/.test(h)&&!/\bFalse\b/.test(h));
 check("new forward checker code exact",same(H.pin(I.new_forward_check.code),I.new_forward_check.code_pin));
 const result=I.new_forward_check.result;
 check("new local result exact",same(H.pin(JSON.stringify(result,null,2)+"\n"),I.new_forward_check.result_pin));
 check("new local arithmetic actual9/0",result.passed===9&&result.failed===0&&result.attempted===608&&result.valid===592);
 check("complete valid scalar histories preserved",result.rows.length===592&&result.rows.every(r=>r.valid&&r.conclusion));
 check("positive ninth guard counterfixture preserved",same(result.counterexample_to_dropping_nPositive.D,[13,14,4,14,11])&&result.counterexample_to_dropping_nPositive.n===0&&!result.counterexample_to_dropping_nPositive.conclusion);
 const failed=checks.filter(x=>!x.pass).length;
 return{schema:"p196.conditional-ninth.author-source-checks.v1",status:failed?"FAIL":"PASS_SOURCE_METADATA_ONLY",checks,passed:checks.length-failed,failed,qualification:"Author static source/API/contract/graph checks. This does not execute Lean or re-execute the separately recorded local arithmetic checker."};
}
return checkFourFlatNinth;