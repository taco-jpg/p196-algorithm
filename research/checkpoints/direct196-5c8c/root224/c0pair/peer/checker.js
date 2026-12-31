return function(I,H,R){
const Q=[],ck=(name,pass)=>Q.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s/g,""),J=k=>JSON.parse(I[k]),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
for(const[k,p]of Object.entries(R.files))ck("input "+k,eq(H.pin(I[k]),p));
const s=I.source,f=I.full,m=I.imported,p=J("plan"),t=p.targets[0],base=J("directBasis"),tracePlan=J("tracePlan"),raw=J("raw"),traces=J("traces");
ck("ordinary proofs",!/\b(sorry|admit|sorryAx|native_decide|axiom|by_contra)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
ck("public declaration counts",[...s.matchAll(/^def /gm)].length===2&&[...s.matchAll(/^theorem /gm)].length===3);
ck("two ordinary finite obligations",(s.match(/decide \+kernel/g)||[]).length===2);
ck("query and full counts",[...s.matchAll(/^#print axioms /gm)].length===5&&[...f.matchAll(/^example\b/gm)].length===5&&[...f.matchAll(/^#print axioms /gm)].length===5&&[...m.matchAll(/^#check /gm)].length===5&&[...m.matchAll(/^#print axioms /gm)].length===5);
for(const x of t.contracts){const name=x.name.split(".").pop(),key=(x.kind==="definition"?"def ":"theorem ")+name,start=s.indexOf(key)+key.length,end=s.indexOf(":=",start);ck("source type "+name,norm(s.slice(start,end))===norm(x.header));if(x.kind==="definition"){const next=s.indexOf("\n\n",end);ck("source body "+name,norm(s.slice(end+2,next))===norm(x.body));ck("full body "+name,norm(f).includes(norm(x.name+" "+x.arguments+" = "+x.body+" := rfl")));}else{ck("full type "+name,norm(f).includes(norm("example "+x.header+" :=")));ck("full application "+name,norm(f).includes(norm(x.name+" "+x.arguments)));}ck("imported check "+name,m.includes("#check "+x.name));}
const family=t.contracts[0].body.match(/^if variant.val=0 then (.*) else (.*)$/);const heads=[JSON.parse(family[1]),JSON.parse(family[2])];ck("two intended heads",eq(heads,[[14,11,17,18,13,11,14],[14,11,17,18,4,11,1]])&&eq(heads,raw.targets));
const blocksBody=t.contracts[1].body.match(/^if variant.val=0 then (.*) else (.*)$/),blocks=[JSON.parse(blocksBody[1]),JSON.parse(blocksBody[2])];ck("Fin2 exact definitions",s.includes("(variant : Fin 2)")&&blocks.every(x=>x.length===2));
ck("unguarded actual type",norm(t.contracts[4].header)===norm("(variant : Fin 2) (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 7=familyHead variant) : False"));
for(const[k,name]of [["source","source"],["audit","full"],["imported_audit","imported"]])ck("target "+k,pinEq(t[k],H.pin(I[name])));
ck("imports exact",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports));ck("events5/0/10/5",eq(t.source_stage_query_contract,[5,0,10,5]));ck("source-only target",t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED");
ck("85 providers",Object.keys(p.providers).length===85&&p.original_provider_count===83&&p.accepted_followon_provider_count===2);
for(const[module,row]of Object.entries(base.providers))ck("literal inherited provider "+module,eq(row,p.providers[module]));
const lm="P196.Direct196Overflow.EighthBoundaryLift",lp=p.providers[lm],old=tracePlan.pending_providers[lm],inv=JSON.parse(JSON.stringify(lp));inv.status=old.status;inv.object=old.object;delete inv.authority;ck("only lift promotion fields",eq(inv,old));
const outcome=J("liftOutcome"),custody=J("custody").sources.find(x=>x.source===lp.source.git_blob);ck("lift source exact",pinEq(lp.source,outcome.source));ck("lift object exact",pinEq(lp.object,custody.object));ck("lift consumption exact",pinEq(lp.authority.source_consumption,outcome.source_consumption));ck("lift completion exact",pinEq(lp.authority.completion,outcome.completion));ck("lift report exact",pinEq(lp.authority.native_report,outcome.report));ck("lift replay prohibited",lp.authority.provider_replay_allowed===false);
ck("three pending records",Object.keys(p.pending_providers).length===3);
for(const[module,row]of Object.entries(base.pending_providers))ck("literal pending "+module,eq(row,p.pending_providers[module]));
ck("literal Trace pending",eq(tracePlan.targets[0],p.pending_providers[tracePlan.targets[0].module]));
const all={...p.providers,...p.pending_providers,[t.module]:t};ck("89 nodes",Object.keys(all).length===89);ck("exact graph keys and ordered imports",eq(Object.keys(p.graph).sort(),Object.keys(all).sort())&&Object.entries(all).every(([k,r])=>eq(p.graph[k],r.imports)));
const seen=new Set(),active=new Set();function visit(k){if(!k.startsWith("P196.")||seen.has(k))return;if(active.has(k)||!all[k])throw Error("invalid graph");active.add(k);all[k].imports.forEach(visit);active.delete(k);seen.add(k);}visit(t.module);ck("all89 reachable",seen.size===89);
const order=p.topological_order;ck("valid topology",order.length===89&&new Set(order).size===89&&Object.entries(all).every(([k,r])=>order.includes(k)&&r.imports.filter(x=>x.startsWith("P196.")).every(x=>order.indexOf(x)<order.indexOf(k))));
ck("153 edges",Object.values(p.graph).reduce((n,x)=>n+x.filter(k=>k.startsWith("P196.")).length,0)===153);

const parent=J("rawParent"),index=new Map(raw.rows.map(r=>[JSON.stringify(r.word),r]));ck("raw parent exact",pinEq(raw.original,H.pin(I.rawParent)));ck("six raw records",raw.rows.length===6);
for(const[rowIndex,row]of raw.rows.entries()){const matches=parent.nodes.filter(x=>eq(x.word,row.word));ck("exact original raw row "+rowIndex,matches.length===1&&eq(matches[0],row));ck("no filtered alternatives "+rowIndex,eq(row.all,row.edges)&&row.blocked.length===0);}
for(let v=0;v<2;v++){const paths=[];for(const a of index.get(JSON.stringify(heads[v])).all)for(const b of index.get(JSON.stringify(a)).all)for(const c of index.get(JSON.stringify(b)).all)paths.push([c,b,a,heads[v]]);ck("complete raw paths variant"+v,eq(paths,blocks[v])&&paths.length===2);ck("saved chronological paths variant"+v,eq(raw.filtered_paths[v].chronological,paths)&&raw.filtered_paths[v].missing===0);for(let j=0;j<2;j++){const matches=traces.traces.filter(x=>eq(x.chronological_heads,blocks[v][j]));ck("recorded trace "+v+"/"+j,matches.length===1&&eq(matches[0].backward_masks,[524287,1023,31,0])&&eq(matches[0].backward_digits,[Array.from({length:19},(_,i)=>i),Array.from({length:10},(_,i)=>i),[0,1,2,3,4],[]])&&matches[0].empty===true);}}
ck("trace raw pin",pinEq(traces.original_data,H.pin(I.raw)));
const pairs0=[[3,0,2],[4,0,3],[5,0,4],[6,0,5],[7,2,4],[8,1,6],[9,2,6],[10,3,6],[11,4,6],[12,5,6]],pairs1=[[3,0,2],[4,0,3],[5,0,4],[6,0,5],[7,0,6],[8,1,6],[9,2,6],[10,3,6],[11,4,6],[12,5,6]];
for(const[v,pairs]of [[0,pairs0],[1,pairs1]])for(const[n,i,j]of pairs)ck("in-width reflection"+v+"/"+n,i<n&&j<n&&n-1-i===j&&heads[v][i]!==heads[v][j]);
ck("width7 first family uses2/4",s.includes("rw [show n-1-2=4 by omega,v2,v4] at mirror"));
ck("Fin2 branches literal",s.includes("simpa only [familyHead,first,if_true] using head")&&s.includes("simpa only [familyHead,first,if_false] using head"));
ck("universal finite certificates",(s.match(/∀ variant : Fin 2/g)||[]).length===2&&s.includes("(fastPrefixPredecessors (familyHead variant)).all")&&s.includes("(recordedBlocks variant).all"));
ck("three actual predecessors",(s.match(/reuseCZeroPrevious\[previous_with_fast_head\]/g)||[]).length===3);
ck("original numeric width",s.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&s.includes("SevenColumnKernel.PalindromeBridge.canonical_unique can canE"));
ck("internal room13 clock19",s.includes("have room : 13≤n")&&s.includes("have clock : 19≤t := by omega"));
ck("same heads feed coverage",s.includes("(wordPrefix (columnSum c nC) 7) memberA memberB memberC"));
ck("SAME chronological physical maps",s.includes("three_step_empty_impossible nC nB nA n")&&["stepC.1 stepC.2","stepB.1 stepB.2","stepA.1 stepA.2"].every(x=>s.includes(x)));
ck("same terminal eighth bound",s.includes("(adD.2.2.1 7 (by omega)) emptyActual"));
ck("no invariant/clock2 call",!/\b(Mem|ActualPrefixFromTwo|wordCode|lookupC)\b/.test(s));
ck("exact existing Trace API",I.traceSource.includes("theorem three_step_empty_impossible")&&I.traceSource.includes("(room0 : 8 ≤ n0)")&&I.traceSource.includes("(lastBound : q3 7 ≤ 18)"));
ck("no native/inverse/orbit action",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.inverse_evaluations===0&&p.orbit_computations===0&&traces.new_inverse_evaluations===0);
return {schema:"P196_TWO_C0_CAPS_DISTINCT_PEER_RESULT_V1",status:Q.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FAIL",checks:Q.length,failed:Q.filter(x=>!x.pass),details:Q,qualification:"New Fin2 consumer/API/authority and immutable saved-row/trace comparisons. No inverse, scalar, orbit, Lean or provider execution. Existing Trace and factory source reviews are reused."};
};