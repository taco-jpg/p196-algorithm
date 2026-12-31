function check(I,sha256){
 const C=[];const ck=(name,pass,detail={})=>C.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
 const bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
 const P=I.plan.data,S=I.source,A=I.audit,T=P.target;
 ck("source pin",bytes(S)===T.source.bytes&&sha256(S)===T.source.sha256);
 ck("audit pin",bytes(A)===T.audit.bytes&&sha256(A)===T.audit.sha256);
 const originals=Object.fromEntries(I.originalPlans.map(p=>[p.sha,p.data]));
 const mismatches=[];
 for(const[m,row]of Object.entries(P.providers))for(const sha of P.provider_origin_plans[m])if(!eq(row,originals[sha]?.providers[m]))mismatches.push({m,sha});
 ck("all153 complete records literal to all declared origins",mismatches.length===0,{mismatches});
 ck("three pending exact target records",Object.values(P.pending_providers).every(r=>eq(r.original_target_record,originals[r.source_plan.blob]?.target)&&eq(r.source,r.original_target_record.source)&&eq(r.audit,r.original_target_record.audit)&&r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED"));
 const all={...P.providers,...P.pending_providers,[T.module]:T};
 ck("exact153 accepted plus3 pending and one target",Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===3&&Object.keys(all).length===157);
 const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i])),errors=[];let edges=0;
 for(const[m,deps]of Object.entries(P.graph)){if(!eq(deps,all[m]?.imports))errors.push({m,kind:"imports"});for(const d of deps)if(d.startsWith("P196.")){edges++;if(!all[d]||!(pos[d]<pos[m]))errors.push({m,d,kind:"order"});}}
 ck("exact245 resolved topological edges",edges===245&&errors.length===0,{errors,edges});
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]??[])if(d.startsWith("P196."))visit(d);}visit(T.module);
 ck("all157 modules reachable",seen.size===157&&P.topological_order.length===157&&new Set(P.topological_order).size===157);
 ck("source exact three imports",eq(S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),T.imports));
 const pred="SevenFifteenTwelveZeroEarlierAt",thm="actual_seven_fifteen_twelve_zero_history";
 ck("exact one theorem and one predicate",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[thm])&&eq([...S.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),[pred]));
 const s0=S.indexOf("def "+pred),s1=S.indexOf("\ntheorem ",s0),decl=S.slice(s0,s1).trim(),body=decl.slice(decl.indexOf(":=")+2).trim();
 const a0=A.indexOf(pred+" t n d = ("),a1=A.indexOf(") := rfl",a0);
 ck("entire expanded predicate literal",a0>=0&&ws(A.slice(a0+(pred+" t n d = (").length,a1))===ws(body));
 const th0=S.indexOf("theorem "+thm),th1=S.indexOf(":= by",th0),header=S.slice(th0+("theorem "+thm).length,th1).trim();
 ck("complete canonical/head-only imported theorem",ws(A).includes(ws("example "+header+":="+thm+" t n d can head")));
 ck("two source and audit axiom endpoints",S.match(/^#print axioms /gm)?.length===2&&A.match(/^#print axioms /gm)?.length===2);
 ck("no holes, new axioms or native_decide",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
 ck("SAME parent history called once",S.match(/have earlier := actual_seven_fifteen_twelve_growing_history/g)?.length===1);
 ck("SAME predecessor passed to both bound suppliers",S.includes("(t-1) R a l 0 m r abit lbit (by decide) mbit canR source")&&S.includes("(t-1) R (9*m) r canR chosen"));
 ck("complete ports and all original physical data retained",body.includes("SixteenAOneNextPorts")&&body.includes("nextWidth")&&body.includes("(∀ i,i<n → nextColumns")&&body.match(/actualState R/g)?.length===4&&body.includes("Canonical (orbit 196 (t-1)) r R"));
 const q=I.cp153.body,ports=q.slice(q.indexOf("def SixteenAOneNextPorts"),q.indexOf("def SixteenAOneNextPorts")+600);
 ck("four bit projections use existing complete ports order",/a < 2 ∧ l < 2 ∧ m < 2 ∧ n < 2/.test(ports));
 ck("all three pending source bodies exact",Object.entries(I.pendingSources).every(([m,b])=>bytes(b)===P.pending_providers[m].source.bytes&&sha256(b)===P.pending_providers[m].source.sha256));
 const tuples=[];
 for(const a of [0,1])for(const l of [0,1])for(const m of [0,1])for(const z of [0,1]){
  if(!(a<=l&&m<=l&&m<=z&&l<=a))continue;
  if(a===1&&l===1&&!(5<=9*m))continue;
  tuples.push({a,l,m,z,head:[16,8+9*a,4+9*l,9*m]});
 }
 ck("only three retained bit tuples",eq(tuples.map(p=>[p.a,p.l,p.m,p.z]),[[0,0,0,0],[0,0,0,1],[1,1,1,1]]));
 ck("a=l=m and a<=z on every tuple",tuples.every(p=>p.a===p.l&&p.m===p.a&&p.a<=p.z));
 ck("exact two heads and high z1",tuples.every(p=>p.a===0?eq(p.head,[16,8,4,0]):p.z===1&&eq(p.head,[16,17,13,9])));
 ck("R7 preserves only a0/z0",tuples.filter(p=>p.m===0&&p.z===p.l).every(p=>p.a===0&&p.z===0));
 ck("R8 preserves z=a",tuples.filter(p=>p.z===p.m).every(p=>p.z===p.a));
 ck("three imports remain pending/no native",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&T.status==="SOURCE_ONLY_UNCOMPILED");
 return {schema:"p196.b71512zero.author-check.v1",status:C.every(c=>c.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"FINDINGS",checks:C,passed:C.filter(c=>c.pass).length,failures:C.filter(c=>!c.pass),tuples,native_actions:0,scope:"Source-only necessary history. Neither remaining head is excluded; tuples are algebraic survivors, not actual orbit witnesses."};
}
