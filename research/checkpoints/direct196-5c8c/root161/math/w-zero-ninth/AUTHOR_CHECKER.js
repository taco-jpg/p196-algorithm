
/* Author source/metadata checks only. No Lean elaboration, accepted proof
 * execution, provider objects, old inverse graphs or saved profiles.
 */
function checkNinthBridge(I,H){
  const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}:{})});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
  const files=I.files,P=JSON.parse(files["dependency_plan.json"].text),B=JSON.parse(I.provider_parent.text);
  function exact(name,f){check(name,same(H.pin(f.text),f.pin));}
  for(const[k,f]of Object.entries(files))exact("full source pin "+k,f);
  exact("literal provider parent",I.provider_parent);exact("attributed physical pattern",I.source_pattern);
  for(const[k,f]of Object.entries(I.called_api_sources)){exact("called API "+k,f);const p=P.providers[k].source;check("original API provider pin "+k,f.pin.bytes===p.bytes&&f.pin.sha256===p.sha256&&f.pin.git_blob===p.git_blob);}
  check("exact124 provider set",Object.keys(P.providers).length===124&&same(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
  for(const m of Object.keys(P.providers))check("whole original provider row "+m,same(P.providers[m],B.providers[m]));
  check("two uncompiled targets zero pending",P.targets.length===2&&Object.keys(P.pending_providers).length===0&&P.targets.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
  check("minimal126/194 stated counts",P.node_count===126&&P.project_import_edges===194);
  check("literal parent source plan",P.parent_plan===I.provider_parent.pin.git_blob);
  const all={...P.providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))},nodes=Object.keys(all),std=new Set(["Lean","Std"]),order=new Map(P.topological_order.map((m,i)=>[m,i]));
  check("only Lean/Std standard roots",same(P.standard_roots,["Lean","Std"]));
  check("complete unique topological list",P.topological_order.length===126&&order.size===126&&same([...order.keys()].sort(),nodes.slice().sort()));
  check("graph exact node set",same(Object.keys(P.graph).sort(),nodes.slice().sort()));
  let edges=0;
  for(const m of nodes){check("exact import row "+m,same(P.graph[m],all[m].imports));for(const d of P.graph[m]){check("import resolves "+m+" -> "+d,!!all[d]||std.has(d));if(all[d]){edges++;check("topological order "+m+" -> "+d,order.get(d)<order.get(m));}}}
  check("derived edge count194",edges===194,{observed:edges});
  const reached=new Set();function visit(m){if(std.has(m)||reached.has(m))return;reached.add(m);P.graph[m].forEach(visit);}visit(P.targets[1].module);
  check("physical minimal reachability",same([...reached].sort(),nodes.slice().sort()));
  function header(text,kind){
    const r=kind==="theorem"?/^theorem\s+(\w+)/m:/^example\b/m,m=r.exec(text);if(!m)throw Error("Missing "+kind);
    const a=m.index+m[0].length,b=text.indexOf(":=",a);if(b<0)throw Error("No declaration assignment");
    return{text:text.slice(a,b),name:m[1],body:text.slice(b+2)};
  }
  function argumentsOf(h){
    let i=0,out=[];while(i<h.length){while(i<h.length&&/\s/.test(h[i]))i++;if(h[i]!=="(")break;const a=++i;let n=1;while(i<h.length&&n){if(h[i]==="(")n++;else if(h[i]===")")n--;i++;}if(n)throw Error("Unbalanced header");const s=h.slice(a,i-1),k=s.indexOf(":");for(const x of s.slice(0,k).trim().split(/\s+/))out.push({name:x,type:s.slice(k+1).trim()});}return out;
  }
  function terms(s){
    const out=[];let i=0;while(i<s.length){while(i<s.length&&/\s/.test(s[i]))i++;if(i===s.length)break;const a=i;if(s[i]==="("){let d=0;do{if(s[i]==="(")d++;if(s[i]===")")d--;i++;}while(i<s.length&&d);if(d)throw Error("Unbalanced call");}else while(i<s.length&&!/\s/.test(s[i]))i++;out.push(s.slice(a,i));}return out;
  }
  for(const[k,expectedCount]of[["scalar",82],["physical",29]]){
    const C=I.contracts[k],stem=C.module.split(".").at(-1),s=files[stem+".lean"].text,a=files[stem+".full1.audit.lean"].text,im=files[stem+".imported.lean"].text;
    const sh=header(s,"theorem"),ah=header(a,"example"),binders=argumentsOf(sh.text),row=P.targets[k==="scalar"?0:1];
    check(k+" complete declaration count",(s.match(/^theorem\s/gm)||[]).length===1&&(a.match(/^example\b/gm)||[]).length===1);
    check(k+" complete header equality",norm(sh.text)===norm(ah.text)&&norm(sh.text)===norm(C.header));
    check(k+" argument count",binders.length===expectedCount,{observed:binders.length});
    const call=terms(ah.body.slice(0,ah.body.indexOf("#print")).trim());
    check(k+" full audit endpoint",call[0]===C.endpoint);
    check(k+" full audit all arguments",same(call.slice(1),binders.map(x=>x.name)));
    check(k+" source/audits match plan",same(C.source,row.source)&&same(C.audit,row.audit)&&same(C.imported_audit,row.imported_audit));
    check(k+" exact lexical imports",same([...s.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1].trim()),row.imports));
    check(k+" no holes/custom axiom/native decide",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant|#eval)\b/m.test(s.replace(/\/-[\s\S]*?-\//g,"")));
    check(k+" full source axiom query",s.includes("#print axioms "+sh.name));
    check(k+" full audit axiom query",a.includes("#print axioms "+C.endpoint));
    check(k+" separate imported audit exact",im==="import "+C.module+"\n#print axioms "+C.endpoint+"\n");
    check(k+" explicit autoImplicit false",s.includes("set_option autoImplicit false"));
  }
  const S=files["BCase100U0EightZeroNinthPhysical.lean"].text,N=norm(S),sc=files["BCase100U0EightZeroNinthScalar.lean"].text;
  check("scalar sole import Lean",/^import Lean\n/.test(sc)&&(sc.match(/^import /gm)||[]).length===1);
  check("physical original29 premises retained",N.includes("(room:9≤W)")&&N.includes("(wFifth:w4=1)")&&N.includes("(wSixth:w5=8∨w5=17)")&&N.includes("(wSeventh:w6=0)")&&N.includes("(dFifth:d4=5)")&&N.includes("(wLow5:carryw5=0)")&&N.includes("(zLow5:carryz5=1)")&&N.includes("(yLow5:carryy5=0)")&&N.includes("(dLow5:carryd5=0)")&&N.includes("(xFar5:carryx(W+2-5)=1)"));
  check("full requested conclusion",N.includes("x5=15∧4≤x6∧x6≤7∧4≤x7∧(x6=6→x7≤10)∧(x6=7→7≤x7)"));
  const pattern=I.source_pattern.text,oldBinders=argumentsOf(header(pattern,"theorem").text),newBinders=argumentsOf(header(S,"theorem").text);
  const changed=[];for(let i=0;i<oldBinders.length;i++)if(norm(oldBinders[i].type)!==norm(newBinders[i].type))changed.push(oldBinders[i].name);
  check("only room and selected W sixth/seventh premises change from pattern",same(changed,["room","wSixth","wSeventh"]));
  check("all original29 argument names identical",same(oldBinders.map(x=>x.name),newBinders.map(x=>x.name)));
  const targetCall=S.slice(S.indexOf("  exact _root_."),S.indexOf("\n#print axioms"));
  const got=terms(targetCall).slice(2),scalarNames=I.contracts.scalar.args.map(x=>x.name);
  check("physical call has all82 scalar arguments",got.length===82);
  for(let i=0;i<scalarNames.length;i++)check("same physical scalar binding "+scalarNames[i],norm(got[i]??"")===norm(I.scalar_argument_binding[scalarNames[i]]));
  let bounds=0,reverses=0;
  for(const[q,L,a,ids]of I.physical_bound_spec)for(const i of ids){bounds++;check("own bounded reflected bit "+q+i,N.includes(norm("carry_bounded "+q+" ("+L+") "+a+".2.2.1 ("+L+"-"+i+") (by omega)")));}
  for(const[q,L,a,ids]of I.physical_reverse_spec)for(const i of ids){reverses++;check("exact same-row reflected equation "+q+i,N.includes(norm("have "+q+"Far"+i+" : carry "+q+" ("+L+"-"+i+")=("+q+" "+i+"+carry "+q+" ("+L+"-"+(i+1)+"))/10")));check("original transition supplier "+q+i,N.includes(norm("(folded_carry_transition "+q+" ("+L+") "+i+" (by omega) "+a+".2.2.2.1).2")));check("room covers original column "+q+i,9+(L==="W"?0:L==="W+1"?1:2)>i);}
  check("all17 reflected bit bounds present",bounds===17&&(S.match(/carry_bounded /g)||[]).length===17);
  check("all14 transitions plus original X port present",reverses===14&&(S.match(/\(folded_carry_transition /g)||[]).length===15);
  check("original w eighth cap derives from Admissible",N.includes("havewEighthBound:w7≤18:=aw.2.2.17(byomega)"));
  check("actual ninth W G emission",N.includes("havewz9:=eightZeroNinthGrowingEmissionwW8aw(bydecide)(byomega)gw")&&N.includes("rw[mw8(byomega),wLow8]atwz9"));
  check("actual ninth Z NG emission",N.includes("havezy9:=folded_emission_no_overflowz(W+1)8(byomega)az.2.2.2.1nz")&&N.includes("rw[mz8(byomega),zLow8]atzy9"));
  check("all7 NG cells",(S.match(/:= folded_emission_no_overflow /g)||[]).length===7);
  check("all7 G cells",(S.match(/:= eightZeroNinthGrowingEmission /g)||[]).length===7);
  check("both W incoming choices retained",norm(sc).includes("(sCase:s=8∨s=17)"));
  check("exceptional ninth proof fully present",["have wEighth : w8=9 ∧ wf7=1 ∧ wf8=1","have zNinthBound : zn≤9","have zNinth : zn=9 ∧ zf9=1","have yNinth : yn=0","have yFarEight : yf8=0","have dEighth : dv=3","have exactTen : xv=10"].every(x=>sc.includes(x)));
  check("original X reflected port passed, not reconstructed",N.includes("xFar6xPort"));
  check("no fragile separate decide after rw",!/rw \[[^\n]+\]\n\s+decide\b/.test(S));
  check("fixed local fixture result7/0",I.local_fixtures.actual.passed===7&&I.local_fixtures.actual.failed===0&&I.local_fixtures.actual.rows.length===7);
  check("local phantom11 fails exactly new ninth cut",I.local_fixtures.actual.rows[6].failed.join(",")==="fy8"&&I.local_fixtures.actual.rows[6].values.xv===11);
  return{schema:"p196.eight-zero-ninth.author-checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"SOURCE_CHECK_FINDING",qualification:"Static source/API/contract/graph checks only; no Lean/native execution. Seven local fixtures were executed once separately; no saved profile or inverse graph was replayed."};
}
return checkNinthBridge;
