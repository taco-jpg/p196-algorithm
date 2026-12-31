function checkCrossHigh(I,H){
  const checks=[],ok=(id,value,detail=null)=>{checks.push({id,pass:!!value,detail});},eq=(id,a,b)=>ok(id,JSON.stringify(a)===JSON.stringify(b),JSON.stringify(a)===JSON.stringify(b)?null:{actual:a,expected:b});
  const rows=x=>Array.isArray(x)?x:Object.values(x),F=Object.fromEntries(I.files.map(f=>[f.path,f]));
  const file=p=>{if(!F[p])throw Error("missing file "+p);return F[p].body;};
  const decl=(s,n)=>{const r=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:theorem|def|abbrev)\\s+"+n+"\\b","m"),m=r.exec(s);if(!m)throw Error("missing "+n);const tail=s.slice(m.index),e=/\n(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|abbrev|lemma|macro|end|#print)\b/.exec(tail.slice(1));return e?tail.slice(0,e.index+1):tail;};
  const imports=s=>[...s.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]);
  const clean=s=>s.replace(/\s+/g," ").trim();
  for(const f of I.files)eq("pin:"+f.path,H.pin(f.body),f.pin);
  eq("old-c72-plan-pin",H.pin(I.original_c72_plan.body),I.original_c72_plan.pin);
  const plan=JSON.parse(file("dependency_plan.json")),base=JSON.parse(I.original_c72_plan.body),boundPlan=JSON.parse(file("bound_dependency_plan.json"));
  eq("literal124-count",rows(plan.providers).length,124);
  eq("canonical-provider-container-literal",plan.providers,base.providers);
  for(const r of rows(plan.providers))eq("literal-provider:"+r.module,r,base.providers[r.module]);
  eq("pending-c72-count",rows(plan.pending_providers).length,1);
  eq("pending-c72-source",rows(plan.pending_providers)[0].source,base.targets[0].source);
  eq("bound-plan-provider-rows",boundPlan.providers,base.providers);
  eq("targets-count",plan.targets.length,2);
  eq("graph-count",Object.keys(plan.graph).length,127);
  let edgeCount=0;for(const [m,ds]of Object.entries(plan.graph))for(const d of ds){if(!plan.standard_roots.includes(d)){edgeCount++;ok("dependency-present:"+m+"->"+d,!!plan.graph[d]);ok("dependency-order:"+m+"->"+d,plan.topological_order.indexOf(d)<plan.topological_order.indexOf(m));}}
  eq("project-edge-count",edgeCount,195);eq("declared-edge-count",plan.project_import_edges,195);
  eq("topological-complete",plan.topological_order.slice().sort(),Object.keys(plan.graph).sort());
  const visiting=new Set(),done=new Set();let cyclic=false;function dfs(m){if(visiting.has(m)){cyclic=true;return;}if(done.has(m)||plan.standard_roots.includes(m))return;visiting.add(m);for(const d of plan.graph[m]||[])dfs(d);visiting.delete(m);done.add(m);}for(const t of plan.targets)dfs(t.module);
  ok("acyclic",!cyclic);eq("all-nodes-reachable",done.size,127);
  const reach=(m,S=new Set())=>{if(S.has(m)||plan.standard_roots.includes(m))return S;S.add(m);for(const d of plan.graph[m])reach(d,S);return S;};
  for(const c of plan.minimal_target_closures){eq("closure:"+c.module,[...reach(c.module)].sort(),c.reachable_modules);eq("closure-count:"+c.module,reach(c.module).size,c.node_count);}
  for(const r of [...rows(plan.pending_providers),...plan.targets]){eq("source-only:"+r.module,r.status,"SOURCE_ONLY_UNCOMPILED");eq("no-object:"+r.module,r.object,null);}
  const sourceMap=Object.fromEntries(I.consulted_sources.map(x=>[x.module,x]));
  for(const s of I.consulted_sources){eq("whole-source-pin:"+s.module,H.pin(s.body),s.pin);const row=[...rows(plan.providers),...rows(plan.pending_providers),...plan.targets].find(x=>x.module===s.module);eq("whole-source-row:"+s.module,s.pin.git_blob,row.source.git_blob);}
  const apis=JSON.parse(file("used_apis.json")).apis;
  eq("whole-api-count",apis.length,29);
  for(const a of apis){eq("api-pin:"+a.module+":"+a.name,H.pin(a.declaration),a.pin);eq("api-exact-body:"+a.module+":"+a.name,decl(sourceMap[a.module].body,a.name),a.declaration);}
  const sourceNames=["BTwoOneElevenTwoFifthBound.lean","BFifteenZeroSixCrossHighReturn.lean"];
  let aliasCalls=0;for(const fn of sourceNames){const s=file(fn);ok("no-proof-hole:"+fn,!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));ok("no-unsupported-by-contra:"+fn,!/\bby_contra\b/.test(s));ok("explicit-source-only:"+fn,s.includes("SOURCE_ONLY_UNCOMPILED"));
    const t=plan.targets.find(x=>x.module.split(".").at(-1)+".lean"===fn);eq("target-source-pin:"+fn,H.pin(s),t.source);eq("target-imports:"+fn,imports(s),t.imports);eq("graph-target-imports:"+fn,plan.graph[t.module],t.imports);
    const macros=[...s.matchAll(/macro "(\w+)\[" n:ident "\]" : term => do\n  let supplier := `([^\n]+)\n  let space := `([^\n]+)/g)];
    for(const m of macros)eq("private-macro:"+fn+":"+m[1],[m[2],m[3]],I.aliases[m[1]]);
    for(const m of s.matchAll(/\b(reuse\w+)\[(\w+)\]/g)){if(!I.aliases[m[1]])continue;aliasCalls++;const[module,namespace]=I.aliases[m[1]],body=sourceMap[module].body,d=decl(body,m[2]);ok("private-call:"+fn+":"+m.index,d.startsWith("private theorem")||d.startsWith("private def"));ok("private-namespace:"+fn+":"+m.index,body.includes("namespace "+namespace));}
  }
  const targets=[
    {source:"BTwoOneElevenTwoFifthBound.lean",full:"BTwoOneElevenTwoFifthBound.full.lean",imported:"BTwoOneElevenTwoFifthBound.imported.lean",contract:"bound_contracts.json"},
    {source:"BFifteenZeroSixCrossHighReturn.lean",full:"BFifteenZeroSixCrossHighReturn.full.lean",imported:"BFifteenZeroSixCrossHighReturn.imported.lean",contract:"cross_contracts.json"}
  ];
  for(const t of targets){const c=JSON.parse(file(t.contract)),s=file(t.source),full=file(t.full),im=file(t.imported);eq("contract-source:"+t.source,c.source,H.pin(s));eq("contract-full:"+t.source,c.full_audit,H.pin(full));eq("contract-imported:"+t.source,c.imported_audit,H.pin(im));
    const endpoints=[];for(const x of c.declarations){const d=decl(s,x.name),j=d.indexOf(" := by"),header=d.slice(("theorem "+x.name).length,j);eq("literal-full-type:"+x.name,header,x.literal_type);ok("literal-full-example:"+x.name,full.includes("example"+header+" := by"));ok("full-application:"+x.name,full.includes("_root_."+x.endpoint+" "+x.arguments.join(" ")));endpoints.push(x.endpoint);}
    for(const x of c.definitions||[]){const d=decl(s,x.name),j=d.indexOf(" : Prop :=");eq("literal-predicate-header:"+x.name,d.slice(("def "+x.name).length,j),x.literal_header);eq("literal-predicate-body:"+x.name,d.slice(j+10).trim(),x.literal_body);ok("full-expanded-predicate:"+x.name,full.includes("("+x.literal_body+") := rfl"));ok("predicate-no-next-declaration:"+x.name,!/\bprivate theorem\b|#print|end Direct/.test(x.literal_body));endpoints.push(x.endpoint);}
    const fullQueries=[...full.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),importQueries=[...im.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),sourceQueries=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>c.module.slice(5)+"."+x[1]);eq("full-queries:"+t.source,fullQueries,endpoints);eq("import-queries:"+t.source,importQueries,endpoints);eq("source-queries:"+t.source,sourceQueries,endpoints);eq("query-counts:"+t.source,c.stage_query_counts,[endpoints.length,0,endpoints.length,endpoints.length]);
  }
  const B=file("BTwoOneElevenTwoFifthBound.lean"),C=file("BFifteenZeroSixCrossHighReturn.lean"),cc=JSON.parse(file("cross_contracts.json"));
  eq("expanded-predicate-fields",(cc.definitions[0].literal_body.match(/∧/g)||[]).length+1,36);
  eq("expanded-five-canonical",(cc.definitions[0].literal_body.match(/\bCanonical\b/g)||[]).length,5);
  eq("expanded-five-admissible",(cc.definitions[0].literal_body.match(/\bAdmissible\b/g)||[]).length,5);
  eq("expanded-five-fullmaps",(cc.definitions[0].literal_body.match(/∀ i,i</g)||[]).length,5);
  eq("expanded-five-widths",(cc.definitions[0].literal_body.match(/\bnextWidth\b/g)||[]).length,5);
  eq("expanded-five-heads",(cc.definitions[0].literal_body.match(/\bwordPrefix\b/g)||[]).length,5);
  for(let i=1;i<=5;i++)ok("same-clock:"+i,cc.definitions[0].literal_body.includes("(orbit 196 (t-"+i+")) r"+i+(i===1?" n":" R")));
  ok("same-bit-retained",cc.definitions[0].literal_body.includes("carry (columnSum r2 R) (R-4)=a"));
  ok("actual-final-low",cc.definitions[0].literal_body.includes("carry (columnSum r5 R) 5=1"));
  ok("actual-final-reflected",cc.definitions[0].literal_body.includes("carry (columnSum r5 R) (R-5)=0"));
  ok("width5-terminal-collision",C.includes("by_cases edge : R=5\n    · subst R\n      omega"));
  const order=["R","a","r1","r2","r3","r4","r5","width","room6","abit",...Array.from({length:5},(_,i)=>"can"+(i+1)),...Array.from({length:5},(_,i)=>"ad"+(i+1)),...Array.from({length:5},(_,i)=>"next"+(i+1)),...Array.from({length:5},(_,i)=>"map"+(i+1)),...Array.from({length:5},(_,i)=>"mode"+(i+1)),...Array.from({length:5},(_,i)=>"head"+(i+1)),"far2","low5","far5"];
  const construct=/exact ⟨R,a,r1,r2,r3,r4,r5,([\s\S]*?)⟩/.exec(decl(C,"actual_fifteen_zero_six_cross_high_history"));
  eq("whole-history-constructor",construct?"R,a,r1,r2,r3,r4,r5,"+construct[1].replace(/\s/g,""):"missing",order.join(","));
  eq("constructor-component-count",order.length,43);
  ok("original-next-width-folds",C.includes("change nextWidth q K=n at next"));
  ok("head8-growing-rejection",decl(C,"fourth_nongrowing").includes("following_bounds] q K 1 8 1"));
  ok("head4-growing-rejection",decl(C,"fifth_nongrowing").includes("growing_actual_minus_one_balance] q K 1 4 1"));
  ok("bound-all-modes",decl(B,"actual_two_one_eleven_two_fifth_upper").includes("by_cases zero : carry q K=0"));
  ok("bound-head1-actual-growing",B.includes("actual_head_one_growing_predecessor"));
  ok("bound-correct-low2",B.includes("rw [q1,low2,far2] at thirdEq"));
  ok("bound-correct-third5",B.includes("have q2 : q 2=5"));
  ok("bound-fifth15-existing-api",B.includes("following_bounds] q K 4 5 a"));
  ok("bound-growing-fifth11-existing-api",B.includes("following_bounds] q K 4 1 a"));
  ok("final-bound-same-r5",C.includes("(t-5) R (15+a) r5 roomR can5 finalHead"));
  ok("no-clock-public-hypothesis",cc.declarations.every(x=>!/\((?:late|clock|positive|ht|time)\b/.test(x.literal_type)));
  const formResults=[],mod=(x)=>x%10,half=x=>Math.floor(x/2);
  function forward(label,q,F,mode,target){
    const L=[0];for(let i=0;i<q.length;i++)L.push(Math.floor((q[i]+L[i])/10));
    for(let i=0;i<5;i++){eq(label+":reverse"+i,Math.floor((q[i]+F[i+1])/10),F[i]);const y=mode?(i===0?1+mod(q[0]):mod(q[i]+L[i])+mod(q[i-1]+F[i])):mod(q[i]+L[i])+mod(q[i]+F[i+1]);eq(label+":emission"+i,y,target[i]);}
    return L;
  }
  for(const b of [0,1])for(const u of [0,1])for(const a of [0,1]){
    const T=[15,0,6,12-4*b,16-5*b+u],A=[7,10,2,16-2*b,half(15-5*b+u)],Bv=[16,12,9,6-2*b,1+(1-b)*u+9*a],Cv=[8,6,4,13-b,half((1-b)*u+9*a)],Dv=[4,3,2,6,10*(1-b)+2*a],Ev=[2,1,11,2,15-5*b+a],label="forward:b"+b+"u"+u+"a"+a;
    forward(label+":A",A,[0,1,0,1,0,(15-5*b+u)%2],0,T);
    for(const f of[0,1])forward(label+":B:freefar5="+f,Bv,[1,1,0,0,a,f],1,A);
    forward(label+":C",Cv,[0,0,0,1,0,((1-b)*u+9*a)%2],0,Bv);
    forward(label+":D",Dv,[0,0,0,0,1-b,Cv[4]%2],0,Cv);
    const le=forward(label+":E",Ev,[0,0,1,0,1,0],0,Dv);eq(label+":final-low5",le[5],1);
    if(b===0)ok(label+":excluded-final-fifth",Ev[4]>12);else ok(label+":retained-final-fifth",Ev[4]<=12);
    formResults.push({b,u,a,heads:[T,A,Bv,Cv,Dv,Ev],final_low5:le[5],final_far5:0,excluded_by_upper12:b===0});
  }
  const ngBound=[];for(let x=0;x<=15;x++)for(const f of [0,1])if(Math.floor((x+f)/10)===1){const low=Math.floor((x+1)/10),y=mod(x+1)+mod(x+f);eq("new-bound-NG-low:"+x+":"+f,low,1);ok("new-bound-NG-upper:"+x+":"+f,y<=12);ngBound.push({x,f,output:y});}
  eq("new-NG-bound-maximum",Math.max(...ngBound.map(x=>x.output)),12);
  ok("new-NG-neutral-wrap-retained",ngBound.some(x=>x.x===9&&x.f===1&&x.output===0));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-fifteen-zero-six-cross-high-author-checks-v1",status:failed.length?"FAIL_AUTHOR_CHECKS":"PASS_AUTHOR_SOURCE_API_FORMULA_CHECKS_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,summary:{whole_consulted_sources:I.consulted_sources.length,whole_api_bodies:apis.length,private_alias_applications:aliasCalls,inherited_literal_providers:124,pending_providers:1,targets:2,reachable_nodes:127,project_edges:195,public_theorems:3,expanded_predicates:1,predicate_fields:36,original_orbit_evaluations:0,inverse_searches:0,direct_symbolic_profiles:formResults.length,native_actions:0,accepted_provider_replays:0},new_formula_forward_checks:formResults,new_ng_bound_cells:ngBound};
}
