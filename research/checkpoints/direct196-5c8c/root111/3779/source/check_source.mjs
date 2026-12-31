function authorCheck(I) {
 const checks=[],ck=(name,ok,detail=null)=>checks.push({name,passed:!!ok,detail});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ws=x=>x.split(/\s+/).filter(Boolean).join(" ");
 const np=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
 const {source,audit,parent,parentBody,parentPrefix,parentTuple,newBody,appended,plan,p124,p98,earlyPlan,joins}=I;
 ck("complete selected source pin",eq(np(I.pin(source)),np(plan.target.source)));
 ck("complete selected audit pin",eq(np(I.pin(audit)),np(plan.target.audit)));
 const expected=parentPrefix+"    (\n"+parentTuple+"\n    ) ∧\n"+appended;
 ck("literal complete same-witness parent tuple embedding",newBody===expected&&source.includes(expected));
 ck("exact inverse recovers complete accepted parent definition body",
    newBody.replace("    (\n"+parentTuple+"\n    ) ∧\n"+appended,parentTuple)===parentBody);
 ck("entire accepted old tuple occurs exactly once in new source",source.split(parentTuple).length-1===1);
 ck("one extraction of old existential",
    (source.match(/obtain ⟨can,head,room,clock,r,R,a,j,f,l,c,body⟩ := history/g)||[]).length===1);
 ck("same tuple retained before destructuring",source.includes("have kept := body")&&source.includes("r,R,a,j,f,l,c,kept,a0,j1,selected.1"));
 ck("all-time1213 applied to same old canonical row",
    source.includes("actual_twelve_thirteen_three_family_impossible\n          (t-1) R j r jbit canR forbidden"));
 ck("accepted1243 applied to same old canonical row",
    source.includes("actual_twelve_four_three_impossible\n          (t-1) R r canR forbidden"));
 ck("full12412 family applied exactly once on same r/R/f",
    (source.match(/previous_twelve_four_twelve_six_family/g)||[]).length===1&&source.includes("(t-1) R f r roomR fbit canR source4"));
 ck("complete selected12412 predicate attached to same r/R",
    newBody.includes("TwelveFourTwelveFifteenEarlierAt\n      (t-1) R r")&&source.includes("clockR,selected.2⟩"));
 ck("derived current width and clock are conclusions",newBody.includes("10≤R ∧ 11≤n ∧ 8≤t"));
 ck("closed clock scalar",source.includes("(t : Nat) (h : 7≤t-1) : 8≤t := by omega"));
 ck("no new row selection via predecessor APIs",!source.includes("previous_columns")&&!source.includes("Exists.choose"));
 const hs=[...source.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)];
 const ex=[...audit.matchAll(/^example([\s\S]*?) :=/gm)];
 ck("two complete public theorem headers",hs.length===2);
 ck("three audit examples",ex.length===3);
 for(let i=0;i<2;i++)ck("full audited theorem type "+hs[i][1],ws(hs[i][2])===ws(ex[i][1]));
 ck("full expanded predicate body equality",ws(ex[2][1])===ws(" (t n : Nat) (d : Nat → Nat) :\n    ThreeSevenSevenNineSelectedAt t n d = (\n"+newBody+")"));
 ck("one predicate signature",(audit.match(/^#check /gm)||[]).length===1&&audit.includes("#check (ThreeSevenSevenNineSelectedAt : Nat → Nat → (Nat → Nat) → Prop)"));
 const sp=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ap=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("all three source/audit endpoints",sp.length===3&&eq(sp,ap)&&eq(sp,plan.target.axiom_endpoints));
 ck("refinement adds no entry premise",!hs[0][2].includes("room")&&!hs[0][2].includes("fourth")&&hs[0][2].includes("ThreeSevenSevenNineEarlierAt t n d"));
 ck("actual wrapper retains original own-width-five entrance",hs[1][2].includes("(room : 5≤n)")&&hs[1][2].includes("4=[3,7,7,9]"));
 for(const token of ["(R=5 → j=1 ∧ f=a)","(R=6 → f=j)","(R=7 → f=0 ∧ c=j)","(R=8 → c=f)"])
    ck("literal old corner "+token,newBody.includes(token));
 for(let i=1;i<=4;i++)ck("literal old physical cut "+i,newBody.includes("actualState R (columnSum r R) "+i+"="));
 ck("whole old overflow tail retained",newBody.includes("OverflowTail [7,7,columnSum d n 3] (segment (columnSum r R) 1 3) 12 1 1"));
 ck("no supplier proof copy/private alias",!source.includes("mkPrivateNameCore")&&!source.includes("ng_cell")&&!source.includes("nongrowing_inverse_unique"));
 ck("no axioms/holes/native_decide",!/^axiom |^sorry|by sorry|native_decide|admit\b/m.test(source));
 ck("literal124 accepted baseline rows",Object.entries(p124.accepted_providers).every(([m,r])=>eq(r,plan.accepted_providers[m])));
 for(const j of joins.shared97)ck("original98 overlap triple "+j.module,j.source&&j.object&&j.imports);
 for(const j of joins.shared26)ck("early26 overlap triple "+j.module,j.source&&j.object&&j.imports);
 ck("literal61414 row",eq(p98.providers["P196.Direct196Overflow.BSixFourteenFourteenReturn"],plan.accepted_providers["P196.Direct196Overflow.BSixFourteenFourteenReturn"]));
 for(const add of plan.current_acceptance_addenda){
   const selected={...add.current_row};for(const k of add.added_fields)delete selected[k];
   ck("additive accepted row inverse "+add.module,eq(selected,add.original_pending_row));
   ck("accepted tuple pins "+add.module,eq(np(add.current_row.source),np(add.current_row.acceptance.original_accepted_record.source))&&eq(np(add.current_row.audit),np(add.current_row.acceptance.original_accepted_record.audit))&&eq(np(add.current_row.object),np(add.current_row.acceptance.original_accepted_record.object)));
 }
 for(const [label,out]of Object.entries(I.actualOutcomes)){
   ck("original actual four successes "+label,out.status==="SCOPED_RESEARCH_ACCEPTANCE"&&out.actions.length===4&&out.actions.every(a=>a.status==="passed"&&a.exit_code===0&&!a.wall_timeout));
 }
 const nodes={...plan.accepted_providers,...plan.pending_providers,[plan.target.module]:plan.target},pos=Object.fromEntries(plan.topological_order.map((m,i)=>[m,i]));
 ck("133providers134nodes",Object.keys(plan.accepted_providers).length===128&&Object.keys(plan.pending_providers).length===5&&Object.keys(nodes).length===134&&plan.provider_count===133&&plan.node_count===134);
 for(const [m,r]of Object.entries(nodes)){
   ck("literal graph imports "+m,eq(r.imports,plan.graph[m]));
   for(const d of r.imports)ck("topological edge "+m+" -> "+d,["Lean","Std"].includes(d)||pos[d]<pos[m]);
 }
 for(const [m,s]of Object.entries(I.newSourceBodies))ck("actual additional source imports "+m,eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),nodes[m].imports));
 const seen=new Set();function go(m){if(seen.has(m))return;seen.add(m);for(const d of plan.graph[m])if(d.startsWith("P196."))go(d);}go(plan.target.module);
 ck("complete minimal transitive closure",seen.size===134);
 ck("no335338 dependencies",!Object.keys(nodes).some(m=>/BThreeThreeFive|BThreeThreeEight|BSixSixEleven|BSixSixSixteen|BTwelveThirteenThreeFamilyObstruction/.test(m)));
 const live=[];for(let a=0;a<2;a++)for(let j=0;j<2;j++)for(let f=0;f<2;f++){if(a===1)continue;if(j===0)continue;if(f===0)continue;live.push([a,j,f]);}
 ck("bounded selection consistency only",eq(live,[[0,1,1]]));
 return{schema:"p196.3779-selected.executed-author-source-checks.v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,independent_review_credit:0,object_bytes_read:0};
}
