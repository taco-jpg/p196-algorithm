const P=JSON.parse(I.plan_text),B=JSON.parse(I.parent_plan_text),out=[],ck=(name,ok)=>out.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
for(const[n,s,p]of [["source",I.source,P.target.source],["audit",I.audit,P.target.audit]]){ck(n+" SHA256",SHA(s)===p.sha256);ck(n+" bytes",bytes(s)===p.bytes);}
ck("151 accepted rows literal",Object.keys(P.providers).length===151&&eq(P.providers,B.providers));
ck("sole pending parent literal",Object.keys(P.pending_providers).length===1&&eq(P.pending_providers[B.target.module],B.target));
ck("original authority tables unchanged",eq(P.provider_bindings,B.provider_bindings)&&eq(P.authority_tables,B.authority_tables)&&eq(P.qualifications,B.qualifications));
ck("complete153 topology",P.topological_order.length===153&&new Set(P.topological_order).size===153);
const pos=new Map(P.topological_order.map((x,i)=>[x,i]));let edges=0,bad=[];for(const[m,ns]of Object.entries(P.graph))for(const n of ns)if(n.startsWith("P196.")){edges++;if(!pos.has(n)||!pos.has(m)||pos.get(n)>=pos.get(m))bad.push([m,n]);}
ck("236 dependency edges",edges===236&&bad.length===0);
ck("three full public bodies and audits",(I.source.match(/^theorem /gm)||[]).length===3&&(I.audit.match(/^#check /gm)||[]).length===3);
ck("no unproved escape",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(I.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
for(const[m,x]of Object.entries(I.suppliers))ck("complete accepted source "+m,SHA(x.source)===x.record.source.sha256&&bytes(x.source)===x.record.source.bytes);
ck("correct fully qualified previous API",I.source.includes("_root_.Direct196Overflow.ZeroGapASecondActual.previous_columns")&&I.suppliers["P196.Direct196Overflow.ZeroGapASecondActual"].source.includes("namespace Direct196Overflow.ZeroGapASecondActual"));
ck("middle carry is SAME actual index4",I.source.includes("folded_carry_transition q 8 3")&&I.source.includes("have bit4 := carry_bounded q 8"));
ck("only two scalar equal-head cases",I.source.includes("(pick : A=2 ∨ A=4)"));
ck("current width9 enters actual predecessor extraction",I.source.includes("(can : Canonical (orbit 196 t) d 9)")&&I.source.includes("previous_columns t 9 d positive can"));
ck("nongrowth derives SAME width9",I.source.includes("have width : R=9 := by simpa [nextWidth,zero] using next"));
ck("known1121 theorem reused with ownwidth guard",I.source.includes("acceptedWidthTenHigh[actual_five_family_one_one_two_small_impossible]")&&I.source.includes("(t-1) 9 1 r (by decide) (by decide) canR previous"));
ck("whole earlier history used",I.source.includes("previous_sixteen_seventeen_thirteen_nine")&&I.source.includes("sfacts,_corner"));
ck("no width premise in final public theorem",I.source.includes("(head : wordPrefix (columnSum d n) 4=[16,17,13,9]) : 10≤n"));
ck("original parent source/audit pinned",SHA(I.parent_source)===B.target.source.sha256&&SHA(I.parent_audit)===B.target.audit.sha256);
ck("four G diagnostic profiles preserve colliding cuts",I.local_profile_rows.length===2&&I.local_profile_rows.every(p=>{const a=p.rows.filter(x=>x.mode==="G");return a.length===2&&a.every(x=>x.low[4]===1&&x.upper[4]===0)}));
ck("one exact NG source per diagnostic",I.local_profile_rows.every(p=>p.rows.filter(x=>x.mode==="NG").length===1));
ck("no native credit",I.native_actions===0&&P.native_actions===0&&P.target.object===null);
return{schema:"p196.high1617139.width-ten.author-static.v1",status:"SOURCE_ONLY_UNCOMPILED",passed:out.filter(x=>x.passed).length,failed:out.filter(x=>!x.passed).length,checks:out,independent:false,native_actions:0};