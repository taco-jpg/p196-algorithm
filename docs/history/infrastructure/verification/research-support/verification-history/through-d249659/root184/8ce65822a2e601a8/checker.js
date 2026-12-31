function checkFourth8Sixth(I,H){
  const checks=[],ok=(id,v,detail=null)=>checks.push({id,pass:!!v,detail}),eq=(id,a,b)=>ok(id,JSON.stringify(a)===JSON.stringify(b),JSON.stringify(a)===JSON.stringify(b)?null:{actual:a,expected:b});
  const rows=x=>Array.isArray(x)?x:Object.values(x);
  const F=Object.fromEntries(I.files.map(f=>[f.path,f])),file=p=>{if(!F[p])throw Error("missing "+p);return F[p].body;};
  const decl=(s,n)=>{const m=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:theorem|def|abbrev)\\s+"+n+"\\b","m").exec(s);if(!m)throw Error("missing declaration "+n);const z=s.slice(m.index),e=/\n(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|abbrev|lemma|macro|end|#print)\b/.exec(z.slice(1));return e?z.slice(0,e.index+1):z;};
  const imports=s=>[...s.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]);
  for(const f of I.files)eq("whole-file:"+f.path,H.pin(f.body),f.pin);
  eq("original-plan",H.pin(I.original_two_target_plan.body),I.original_two_target_plan.pin);
  eq("original-history-contract",H.pin(I.original_history_contract.body),I.original_history_contract.pin);
  const P=JSON.parse(file("dependency_plan.json")),oldP=JSON.parse(I.original_two_target_plan.body),C=JSON.parse(file("contracts.json"));
  const S=file("BFifteenZeroSixEightSixthReturn.lean"),A=file("BFifteenZeroSixEightSixthReturn.full.lean"),M=file("BFifteenZeroSixEightSixthReturn.imported.lean"),T=P.targets[0];
  eq("124-original-whole-rows",P.providers,oldP.providers);eq("124-count",rows(P.providers).length,124);
  for(const r of rows(P.providers))eq("literal-row:"+r.module,r,oldP.providers[r.module]);
  eq("three-pending-rows",P.pending_providers,[...rows(oldP.pending_providers),...oldP.targets]);
  eq("one-target",P.targets.length,1);eq("target-source",T.source,H.pin(S));eq("target-full",T.audit,H.pin(A));eq("target-imported",T.imported_audit,H.pin(M));
  for(const r of [...P.pending_providers,T]){eq("source-only:"+r.module,r.status,"SOURCE_ONLY_UNCOMPILED");eq("object-null:"+r.module,r.object,null);}
  eq("source-imports",imports(S),T.imports);eq("target-graph",P.graph[T.module],T.imports);
  for(const [m,ds]of Object.entries(oldP.graph))eq("inherited-graph:"+m,P.graph[m],ds);
  eq("128-nodes",Object.keys(P.graph).length,128);eq("declared-nodes",P.node_count,128);
  eq("full-topological-order",P.topological_order.slice().sort(),Object.keys(P.graph).sort());
  let edges=0;for(const[m,ds]of Object.entries(P.graph))for(const d of ds)if(!P.standard_roots.includes(d)){edges++;ok("edge-target:"+m+"->"+d,!!P.graph[d]);ok("edge-order:"+m+"->"+d,P.topological_order.indexOf(d)<P.topological_order.indexOf(m));}
  eq("196-project-edges",edges,196);eq("declared-edges",P.project_import_edges,196);
  const active=new Set(),seen=new Set();let cycle=false;function visit(m){if(P.standard_roots.includes(m)||seen.has(m))return;if(active.has(m)){cycle=true;return;}active.add(m);for(const d of P.graph[m]||[])visit(d);active.delete(m);seen.add(m);}visit(T.module);ok("acyclic",!cycle);eq("reachable128",seen.size,128);eq("literal-minimal-closure",[...seen].sort(),P.minimal_target_closures[0].reachable_modules);
  const sources=Object.fromEntries(I.consulted_sources.map(x=>[x.module,x]));
  for(const x of I.consulted_sources){eq("supplier-source-pin:"+x.module,H.pin(x.body),x.pin);const r=[...rows(P.providers),...P.pending_providers].find(y=>y.module===x.module);eq("supplier-row-pin:"+x.module,r.source.git_blob,x.pin.git_blob);}
  const apis=JSON.parse(file("used_apis.json")).apis;eq("20-whole-used-apis",apis.length,20);
  for(const a of apis){eq("api-pin:"+a.module+":"+a.name,H.pin(a.declaration),a.pin);eq("whole-api:"+a.module+":"+a.name,decl(sources[a.module].body,a.name),a.declaration);}
  for(const m of S.matchAll(/macro "(\w+)\[" n:ident "\]" : term => do\n  let supplier := `([^\n]+)\n  let space := `([^\n]+)/g))eq("macro-binding:"+m[1],[m[2],m[3]],I.aliases[m[1]]);
  let aliasCount=0;for(const m of S.matchAll(/\b(reuseEight\w+)\[(\w+)\]/g)){aliasCount++;const [module,space]=I.aliases[m[1]],body=sources[module].body;ok("private-definition:"+m.index,decl(body,m[2]).startsWith("private theorem"));ok("private-namespace:"+m.index,body.includes("namespace "+space));ok("consulted-private-api:"+m.index,apis.some(x=>x.module===module&&x.name===m[2]));}
  ok("no-proof-hole",!/\b(sorry|admit|native_decide|unsafe)\b/.test(S));ok("no-bare-by-contra",!/\bby_contra\b/.test(S));ok("source-only-label",S.includes("SOURCE_ONLY_UNCOMPILED"));
  eq("contract-source",C.source,H.pin(S));eq("contract-full",C.full_audit,H.pin(A));eq("contract-imported",C.imported_audit,H.pin(M));
  const endpoints=[];
  for(const x of C.declarations){const d=decl(S,x.name),i=d.indexOf(" := by"),h=d.slice(("theorem "+x.name).length,i);eq("literal-public-type:"+x.name,h,x.literal_type);ok("full-type-example:"+x.name,A.includes("example"+h+" := by"));ok("full-public-application:"+x.name,A.includes("_root_."+x.endpoint+" "+x.arguments.join(" ")));endpoints.push(x.endpoint);}
  for(const x of C.definitions){const d=decl(S,x.name),i=d.indexOf(" : Prop :=");eq("literal-predicate-header",d.slice(("def "+x.name).length,i),x.literal_header);eq("literal-predicate-body",d.slice(i+10).trim(),x.literal_body);ok("full-expanded-body",A.includes("("+x.literal_body+") := rfl"));ok("no-declaration-in-body",!/\bprivate theorem\b|#print|end Direct/.test(x.literal_body));endpoints.push(x.endpoint);}
  eq("three-theorems",C.declarations.length,3);eq("one-predicate",C.definitions.length,1);
  eq("source-query-order",[...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>C.module.slice(5)+"."+m[1]),endpoints);
  eq("full-query-order",[...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints);
  eq("imported-query-order",[...M.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints);
  eq("query-contract",C.stage_query_counts,[4,0,4,4]);eq("target-query-contract",T.stage_query_counts,C.stage_query_counts);
  const oldContract=JSON.parse(I.original_history_contract.body),oldBody=oldContract.definitions[0].literal_body,special=oldBody.replace(/\bb\b/g,"1"),body=C.definitions[0].literal_body;
  eq("literal-old-specialization",C.preserved_old_history.literal_specialized_body,special);eq("old36-fields",(special.match(/∧/g)||[]).length+1,36);
  ok("whole-old-body-prefix",body.startsWith(special+" ∧\n    (a=0 →"));
  eq("same-five-old-canonical",(special.match(/\bCanonical\b/g)||[]).length,5);eq("same-five-old-full-maps",(special.match(/∀ i,i</g)||[]).length,5);eq("same-five-old-widths",(special.match(/\bnextWidth\b/g)||[]).length,5);
  const ref=decl(S,"refine_fifteen_zero_six_eight_sixth_history"),names=["R","a","r1","r2","r3","r4","r5","width","roomR","abit",...["can","ad","next","map","mode","head"].flatMap(p=>[1,2,3,4,5].map(i=>p+i)),"far2","low5","far5"];
  const destruct=/obtain ⟨([\s\S]*?)⟩ := old/.exec(ref),construct=/exact ⟨R,a,r1,r2,r3,r4,r5,([\s\S]*?)⟩\s*$/.exec(ref.trim());
  eq("all-original-witness-bindings",destruct&&destruct[1].replace(/\s/g,""),names.join(","));
  eq("all-original-constructor-bindings",construct&&"R,a,r1,r2,r3,r4,r5,"+construct[1].replace(/\s/g,""),names.concat(["window.1","window.2","earlier"]).join(","));
  ok("same-r5-call",ref.includes("(t-5) R (columnSum r5 R 5) r5 roomR small can5 selected6"));
  ok("actual-clock-subtraction",ref.includes("simpa only [Nat.sub_sub] using can6raw"));
  ok("inside-same-existential",body.indexOf("(a=0 → columnSum r5 R 5≤1)")>body.indexOf("∃ R a (r1 r2 r3 r4 r5"));
  ok("zero-bit-earlier-not-reselected",body.includes("(a=0 → ∃ r6")&&body.includes("columnSum r5 R i")&&body.includes("9+columnSum r5 R 5"));
  ok("one-bit-not-excluded",body.includes("(columnSum r5 R 5≤4 ∨ columnSum r5 R 5=9)"));
  const direct=decl(S,"actual_two_one_eleven_two_ten_low_sixth_previous");
  ok("width6-corner-derived",direct.includes("by_cases edge : n=6")&&direct.includes("adD.2.2.2.1 0")&&direct.includes("show n-1-0=5"));
  ok("actual-source-width-derived",direct.includes("have roomK : 6≤K := by omega"));
  ok("new-mode-proof-uses-lower",direct.includes("growing_two_one_eleven_two_ten_sixth_lower q K ad roomK one image5"));
  ok("next-width-let-fold",direct.includes("change nextWidth q K=n at next"));
  ok("same-width-ng",direct.includes("have same : K=n := by simpa [nextWidth,zero] using next"));
  ok("no-extra-clock-premise",!C.declarations[0].literal_type.includes("100")&&!C.declarations[2].literal_type.includes("100"));
  ok("same-actual-caller",decl(S,"actual_fifteen_zero_six_eight_sixth_history").includes("t n 1 u d room (by decide) ubit can selected"));
  const window=decl(S,"history_sixth_window");
  ok("fifth-heads-use-same-maps",window.includes("rw [map3 4 (by omega),b4,clow4,c4")&&window.includes("rw [map4 4 (by omega),c4,dlow4,d4"));
  ok("two-flat-actual-row-order",window.includes("two_flat_sixth_window (columnSum r5 R) d c R a room abit"));
  const gb=decl(S,"growing_two_one_eleven_two_ten_sixth_lower");
  ok("minus-one-carry-one-retained",gb.includes("q1,low2,far2")&&gb.includes("growing_actual_minus_one_balance"));
  ok("actual-fifth-following-bound",gb.includes("reuseEightCore[following_bounds] q K 5 9 b"));
  ok("wrapped-nine-retained",decl(S,"two_flat_sixth_window").includes("by_cases wrap : q 5=9"));
  const sixthWindows=[];
  for(let a=0;a<2;a++)for(let q=0;q<=18;q++)for(let qf=0;qf<2;qf++){
    if(Math.floor((q+qf)/10)!==0)continue;
    const r=(q+1)%10+(q+qf)%10;if(r>18)continue;
    for(let rf=0;rf<2;rf++){if(Math.floor((r+rf)/10)!==0)continue;const s=r%10+(r+rf)%10;if(s>18)continue;
      for(let sf=0;sf<2;sf++)if(Math.floor((s+sf)/10)===a)sixthWindows.push({a,q,qf,r,rf,s,sf});}}
  ok("sixth-window-profiles-nonempty",sixthWindows.length>0);
  ok("zero-window-all",sixthWindows.filter(x=>x.a===0).every(x=>x.q<=1));
  ok("one-window-all",sixthWindows.filter(x=>x.a===1).every(x=>x.q>=1&&(x.q<=4||x.q===9)));
  eq("zero-window-attained-values",[...new Set(sixthWindows.filter(x=>x.a===0).map(x=>x.q))].sort((a,b)=>a-b),[0,1]);
  eq("one-window-attained-values",[...new Set(sixthWindows.filter(x=>x.a===1).map(x=>x.q))].sort((a,b)=>a-b),[1,2,3,4,9]);
  const fifthPorts=[];for(let a=0;a<2;a++)for(let cf=0;cf<2;cf++)for(let df=0;df<2;df++)if((4*a+1)%10+(4*a+cf)%10===1+9*a&&(2*a)%10+(2*a+df)%10===4*a)fifthPorts.push({a,cf,df,dlow:Math.floor(2*a/10)});
  eq("exact-derived-fifth-ports",fifthPorts,[{a:0,cf:0,df:0,dlow:0},{a:1,cf:1,df:0,dlow:0}]);
  let gp=[];for(let f=0;f<2;f++)gp.push({source:[11],low:[0,1],far:[1,f]});
  const output=[2,1,11,2,10];
  for(let i=1;i<5;i++){const next=[];for(const p of gp)for(let x=0;x<=18;x++)for(let f=0;f<2;f++)if(Math.floor((x+f)/10)===p.far[i]&&(x+p.low[i])%10+(p.source[i-1]+p.far[i])%10===output[i])next.push({source:[...p.source,x],low:[...p.low,Math.floor((x+p.low[i])/10)],far:[...p.far,f]});gp=next;}
  ok("growing-five-profiles-nonempty",gp.length>0);
  ok("growing-first-three-exact",gp.every(p=>JSON.stringify(p.source.slice(0,3))==="[11,9,1]"&&p.low[2]===1&&p.far[2]===0));
  ok("growing-fourth-exact",gp.every(p=>p.source[3]===1+9*p.far[3]&&p.low[4]===p.far[3]));
  ok("growing-fifth-exact",gp.every(p=>p.source[4]===9+9*p.far[4]&&p.low[5]===p.far[4]));
  const g6=[];for(const p of gp)for(let x=0;x<=18;x++)for(let f=0;f<2;f++)if(Math.floor((x+f)/10)===p.far[5])g6.push({source:p.source,low:p.low,far:p.far,x,f,output:(x+p.low[5])%10+(p.source[4]+p.far[5])%10});
  ok("growing-sixth-profiles-nonempty",g6.length>0);ok("growing-sixth-lower8",g6.every(x=>x.output>=8));
  const ng=[];
  for(let s=0;s<2;s++){let ps=[{source:[],low:[0],far:[0]}];const out=[2,1,11,2,10,s];
    for(let i=0;i<out.length;i++){const next=[];for(const p of ps)for(let x=0;x<=18;x++)for(let f=0;f<2;f++)if(Math.floor((x+f)/10)===p.far[i]&&(x+p.low[i])%10+(x+f)%10===out[i])next.push({source:[...p.source,x],low:[...p.low,Math.floor((x+p.low[i])/10)],far:[...p.far,f]});ps=next;}
    eq("ng-sixth-unique:"+s,ps.length,1);for(const p of ps){eq("ng-sixth-prefix:"+s,p.source,[1,0,15,10,14,9+s]);eq("ng-low56:"+s,p.low.slice(5),[1,1]);eq("ng-far56:"+s,p.far.slice(5),[1,1-s]);ng.push({s,...p});}
    ok("width6-mirror-contradiction:"+s,2!==s);
  }
  eq("native-actions",I.qualifications.native_actions,0);eq("provider-replays",I.qualifications.provider_replays,0);eq("no-orbit-evaluation",I.qualifications.orbit_evaluations,0);eq("no-inverse-search",I.qualifications.inverse_searches,0);eq("no-complete-fourth8-claim",I.qualifications.complete_fourth8_exclusion,false);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-fourth8-sixth-author-check-result-v1",status:failed.length?"FAIL":"PASS_SOURCE_API_AND_NEW_COEFFICIENT_CHECKS_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,alias_calls:aliasCount,counts:{providers:124,pending:3,target:1,nodes:128,edges:196,full_theorems:3,predicate_bodies:1,old_fields:36,new_same_witness_implications:3},new_coefficient_evidence:{qualification:"Only these new local coefficient constraints were evaluated. This is not Lean verification, actual occurrence, an inverse-frontier search, or replay of the previous fourth12 checks.",sixth_windows:sixthWindows,fifth_ports:fifthPorts,growing_five_profiles:gp,growing_sixth_profiles:g6,nongrowing_sixth_profiles:ng},original_parent_peer:I.old_parent_peer,native_actions:0,provider_replays:0};
}