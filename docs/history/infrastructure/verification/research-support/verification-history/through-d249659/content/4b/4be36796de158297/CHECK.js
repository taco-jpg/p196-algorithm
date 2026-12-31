return function review(I,H,D){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"").trim();
 const verify=(name,x)=>check(name+" complete bytes",same(H.pin(x.body),x.pin));
 for(const [name,x]of Object.entries(I.selected))verify("selected "+name,x);
 verify("original125",I.original125);verify("original124",I.original124);
 for(const [name,x]of Object.entries(I.author_evidence))verify("author "+name,x);
 const P=JSON.parse(I.selected.plan.body),B=JSON.parse(I.original125.body),O=JSON.parse(I.original124.body);
 const target=P.targets[0],mod=target.module,ns=mod.replace(/^P196\./,""),s=I.selected.source.body,a=I.selected.full.body,im=I.selected.imported.body;
 const contracts=target.contracts,theorem=contracts.find(x=>x.kind==="theorem"),def=contracts.find(x=>x.kind==="definition");
 check("125 provider count",Object.keys(P.providers).length===125&&P.provider_count===125);
 check("zero pending",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
 check("one source-only target",P.targets.length===1&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
 check("target exact pins",same(target.source,I.selected.source.pin)&&same(target.audit,I.selected.full.pin)&&same(target.imported_audit,I.selected.imported.pin));
 check("query contract",same(target.source_stage_query_contract,[2,0,2,2]));
 check("one theorem one expanded predicate",target.full_theorem_count===1&&target.predicate_bodies===1&&contracts.length===2);
 for(const [m,row]of Object.entries(P.providers))check("literal original125 row "+m,same(row,B.providers[m]));
 for(const [m,row]of Object.entries(O.providers))check("literal original124 row "+m,same(row,P.providers[m]));
 check("exact extra provider",same(Object.keys(P.providers).filter(m=>!O.providers[m]),["P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"]));
 const f=P.providers["P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"];
 check("F894 original local authority retained",f.status==="LOCAL_FOUR_GATE_VERIFIED"&&f.authority.kind==="LOCAL_FOUR_GATE_VERIFIED"&&f.authority.canonical_pool_admission===false&&f.authority.current1073_registry_modified===false);
 check("F894 original four gates retained",same(f.authority.ordered_original_stages.map(x=>[x.kind,x.status,x.returncode]),[["compile","PASS",0],["default_replay","PASS",0],["imported_axiom_audit","PASS",0],["full_literal_audit","PASS",0]]));
 const nodes=Object.keys(P.graph),roots=new Set(P.standard_roots),rows={...P.providers,[mod]:target},pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
 check("exact graph nodes",nodes.length===126&&P.node_count===126&&same([...nodes].sort(),Object.keys(rows).sort()));
 check("topological permutation",P.topological_order.length===126&&new Set(P.topological_order).size===126&&same([...P.topological_order].sort(),[...nodes].sort()));
 let edges=0;
 for(const m of nodes){
   check("literal graph imports "+m,same(P.graph[m],rows[m].imports));
   for(const d of P.graph[m])if(!roots.has(d)){edges++;check("project edge "+m+" -> "+d,!!rows[d]&&pos[d]<pos[m]);}
 }
 check("195 project edges",edges===195&&P.project_import_edges===195);
 const reached=new Set(),visit=m=>{if(reached.has(m)||roots.has(m))return;reached.add(m);for(const d of P.graph[m])visit(d);};visit(mod);
 const cl=P.minimal_target_closures[mod];
 check("exact minimal126 closure",reached.size===126&&cl.node_count===126&&cl.project_import_edges===195&&same([...reached].sort(),[...cl.nodes].sort()));
 const imports=t=>Array.from(t.matchAll(/^import\s+([^\n]+)$/gm),m=>m[1]);
 check("source actual import header",same(imports(s),target.imports));
 check("full audit target import",same(imports(a),[mod]));check("imported audit target import",same(imports(im),[mod]));
 for(const x of I.suppliers){
   verify("supplier "+x.module,x.source);
   check("supplier exact plan source "+x.module,["bytes","sha256","git_blob"].every(k=>x.source.pin[k]===P.providers[x.module].source[k]));
   check("supplier import header "+x.module,same(imports(x.source.body),P.providers[x.module].imports));
   for(const d of x.declarations)check("whole defining API "+x.module+"."+d.name,D(x.source.body,d.name)===d.text);
 }
 const tname=theorem.name.split(".").pop(),dname=def.name.split(".").pop(),td=D(s,tname),dd=D(s,dname);
 check("whole theorem contract",norm(td.split(":=")[0])===norm("theorem "+tname+" "+theorem.header));
 check("whole predicate contract",norm(dd.split(":=")[0])===norm("def "+dname+" "+def.header)&&norm(dd.split(":=").slice(1).join(":="))===norm(def.body));
 check("literal full theorem type",norm(a.match(/example[\s\S]*?(?=:=)/)[0])===norm("example "+theorem.header));
 check("literal full theorem application",norm(a).includes(norm(theorem.name+" "+theorem.arguments)));
 check("literal predicate expanded body",norm(a.split("= (")[1].split(") := rfl")[0])===norm(def.body));
 check("predicate equality is rfl",a.includes(") := rfl"));
 check("no private helper inside predicate body",!/\b(?:private|theorem|macro)\b/.test(def.body));
 const queries=t=>Array.from(t.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),expected=[def.name,theorem.name];
 for(const [name,body]of [["source",s],["full",a],["imported",im]])check("ordered "+name+" queries",same(queries(body),expected));
 check("full audit namespace",a.includes("open "+ns));
 check("original can/head/room-only caller",norm(theorem.header)==="(tn:Nat)(d:Nat→Nat)(room:6≤n)(can:Canonical(orbit196t)dn)(head:wordPrefix(columnSumdn)6=[7,9,5,2,0,4]):SevenNineFiveTwoZeroFourEarlierAttnd");
 check("same predecessor canonical clock",def.body.includes("Canonical (orbit 196 (t-1)) e n"));
 check("same full next column map",norm(def.body).includes("∀i,i<n→nextColumns(columnSumen)ni=columnSumdni"));
 check("same nongrowing width",norm(def.body).includes("nextWidth(columnSumen)n=n")&&norm(def.body).includes("carry(columnSumen)n=0"));
 const lows=[0,0,1,1,1,1],fars=[1,1,1,1,1,1];
 for(let i=1;i<=6;i++){check("ordinary carry "+i,norm(def.body).includes("carry(columnSumen)"+i+"="+lows[i-1]));check("reflected carry "+i,norm(def.body).includes("carry(columnSumen)(n-"+i+")="+fars[i-1]));}
 check("exact retained prefix",norm(def.body).includes("wordPrefix(columnSumen)6=[3,9,12,10,9,11]"));
 check("base private namespace",s.includes("let supplier := `P196.Direct196Overflow.BFiveNineTenFifteenFourSixth")&&s.includes("let space := `Direct196Overflow.BFiveNineTenFifteenFourSixth"));
 check("Ten private namespace",s.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&s.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
 check("actual current clock precedes previous_columns",s.indexOf("have clock := actual_width_five_three")<s.indexOf("ZeroGapASecondActual.previous_columns"));
 check("local q typed admissibility",s.includes("have ad : Admissible K q := canonical_admissible _ _ _ canE"));
 check("local q width equation normalized",s.includes("change nextWidth q K=n at next"));
 check("growing width K+1=n",s.includes("have width : K+1=n := by simpa [nextWidth,one] using next"));
 check("same predecessor clock for cap",s.includes("actual_width_five_three (t-1) n e (by omega) canE")&&s.includes("actual_three_large_impossible (t-1) n e"));
 check("cap on same q0 large",s.includes("(by omega) (by omega) canE q0 large"));
 check("neutral nine alternatives preserved",s.includes("reuse795Ten[ng_zero_one_nine]")&&s.includes("rcases secondCases with"));
 check("growing first exact head7",norm(s).includes(norm("reuse795Base[growing_first] q K 7 ad")));
 check("first growing balance exact7/2",norm(s).includes(norm("growing_actual_interior_balance q K 1 7 2 1 ad")));
 check("second growing balance exact2/3",norm(s).includes(norm("growing_actual_interior_balance q K 2 2 3 (carry q (K-1)) ad")));
 check("fourth reflected index exact",s.includes("show K-1-3=K-4 by omega"));
 check("fourth uses original reflected transition",s.includes("(folded_carry_transition q K 3")&&s.includes("reverse3 emitted3"));
 check("fifth growing contradiction binding",s.includes("rw [out4,q3,far4] at emitted4"));
 check("final same witness all constructor ports",norm(s).includes(norm("⟨e,canE,ad,next,maps,zero,sourceHead,low1,low2,low3,low4',low5,low6,far1,far2,far3',far4,far5',far6⟩")));
 check("no admitted proof tokens",!/\b(?:sorry|admit|axiom)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 check("no unsupported by_contra",!/\bby_contra\b/.test(s));
 const cells=JSON.parse(I.author_evidence.cell_results.body),out=[7,9,5,2,0,4];
 check("saved local rows count2",cells.rows.length===2);
 for(let r=0;r<cells.rows.length;r++){
   const row=cells.rows[r];let lo=0,hi=0;
   for(let i=0;i<6;i++){
     const x=row.q[i],l=row.low[i],f=row.far[i];
     check("saved row"+r+" cell"+i,0<=x&&x<=18&&[0,1].includes(l)&&[0,1].includes(f)&&Math.floor((x+lo)/10)===l&&Math.floor((x+f)/10)===hi&&(x+lo)%10+(x+f)%10===out[i]);
     lo=l;hi=f;
   }
 }
 check("saved retained row/pattern",same(cells.surviving.map(r=>[r.q,r.low,r.far]),[[[3,9,12,10,9,11],lows,fars]]));
 check("saved rejected actual[3,14] row",cells.removed.length===1&&cells.removed[0].q[0]===3&&cells.removed[0].q[1]===14);
 const fourth=[];
 for(let p=0;p<2;p++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)for(let x=0;x<19;x++){
   if(10*z<=x+r&&x+r<10*z+10&&(x+p)%10+(3+9*p+z)%10===2)fourth.push({x,p,z,r});
 }
 check("independent fourth2 complete cell",same(fourth,[{x:9,p:1,z:0,r:0}]));
 const fifth=[];
 for(let b=0;b<2;b++)for(let x=0;x<19;x++){
   const lo=1-b,l=Math.floor((x+lo)/10);
   for(let r=0;r<2;r++)if(Math.floor((x+r)/10)===1&&(x+lo)%10+(x+r)%10===0)fifth.push({x,b,l,r});
 }
 check("independent fifth0 complete cell",same(fifth,[{x:9,b:0,l:1,r:1},{x:10,b:1,l:1,r:0}]));
 check("growing next emission lower9",Array.from({length:19},(_,x)=>[0,1].every(l=>(x+l)%10+9>=9)).every(Boolean));
 check("no candidate native/provider action",P.native_actions===0&&P.provider_replays===0);
 return {schema:"p196-795204-independent-source-api-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_SOURCE_ONLY_UNCOMPILED":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,independent_new_cells:{fourth_two:fourth,fifth_zero:fifth},counts:{providers:125,pending:0,targets:1,nodes:126,project_edges:edges,source_queries:2,imported_queries:2,full_queries:2,supplier_sources:I.suppliers.length,supplier_declarations:I.suppliers.reduce((n,x)=>n+x.declarations.length,0)},native_actions:0,provider_replays:0,object_acquisitions:0,old_graph_enumerations:0};
};
