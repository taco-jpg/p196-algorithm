return function(I,H,R){
const Q=[];function ck(n,b){Q.push({name:n,pass:!!b});}const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ns=s=>s.replace(/\s/g,""),J=k=>JSON.parse(I[k]);
for(const [k,p]of Object.entries(R.files))ck("input "+k,eq(H.pin(I[k]),p));
const s=I.source,f=I.full,i=I.imported,k=J("contracts"),p=J("plan"),a=J("actualPlan"),t=J("tracePlan"),c=J("clockPlan");
ck("imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),p.targets[0].imports));
ck("ordinary proof only",!/\b(sorry|admit|sorryAx|native_decide|axiom|by_contra)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
ck("source public counts",[...s.matchAll(/^def /gm)].length===1&&[...s.matchAll(/^theorem /gm)].length===3);
ck("source query count",[...s.matchAll(/^#print axioms /gm)].length===4);
ck("full audit counts",[...f.matchAll(/^example\b/gm)].length===4&&[...f.matchAll(/^#print axioms /gm)].length===4);
ck("imported audit counts",[...i.matchAll(/^#check /gm)].length===4&&[...i.matchAll(/^#print axioms /gm)].length===4);
for(const x of k.public_theorems){const start=s.indexOf("theorem "+x.name)+("theorem "+x.name).length;ck("source type "+x.name,ns(s.slice(start,s.indexOf(":=",start)))===ns(x.type));ck("full type "+x.name,ns(f).includes(ns("example "+x.type+":=")));ck("full application "+x.name,ns(f).includes(ns(x.name+" "+x.args)));ck("imported query "+x.name,i.includes("#check Direct196Overflow.BFourteenTwoEightNineCap."+x.name));}
ck("source definition literal",ns(s).includes(ns("def oldestCandidates : List (List Nat) := "+k.public_definitions[0].body)));
ck("full definition literal",ns(f).includes(ns("example : oldestCandidates = "+k.public_definitions[0].body+" := rfl")));
for(const [key,name]of [["source","source"],["audit","full"],["imported_audit","imported"]])ck("target "+key,eq(p.targets[0][key],H.pin(I[name])));
ck("events",eq(p.targets[0].source_stage_query_contract,[4,0,8,4]));
ck("target uncompiled",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].object===null);
ck("83 originals",Object.keys(p.providers).length===83);
for(const [m,row]of Object.entries(a.providers)){ck("source "+m,eq(row.source,p.providers[m].source));ck("object "+m,eq(row.object,p.providers[m].object));ck("whole row "+m,eq(row,p.providers[m]));}
for(const [label,plan]of [["trace",t],["clock",c]])for(const [m,row]of Object.entries(plan.providers))ck(label+" overlap "+m,eq(row,p.providers[m]));
const inherited={...a.pending_providers,[a.targets[0].module]:a.targets[0],...t.pending_providers,[t.targets[0].module]:t.targets[0],[c.targets[0].module]:c.targets[0]};
ck("six inherited rows",Object.keys(p.pending_providers).length===6);
for(const [m,row]of Object.entries(inherited))ck("inherited "+m,eq(row,p.pending_providers[m]));
const all={...p.providers,...p.pending_providers,[p.targets[0].module]:p.targets[0]};
ck("90 nodes",Object.keys(all).length===90);
ck("literal graph",eq(p.graph,Object.fromEntries(Object.entries(all).map(([m,row])=>[m,row.imports]))));
const seen=new Set(),active=new Set(),order=[];function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;if(active.has(m)||!all[m])throw Error("invalid graph "+m);active.add(m);all[m].imports.forEach(visit);active.delete(m);seen.add(m);order.push(m);}visit(p.targets[0].module);
ck("90 reachable",seen.size===90);ck("topological order",eq(order,p.topological_order));ck("155 edges",Object.values(p.graph).reduce((n,x)=>n+x.filter(y=>y.startsWith("P196.")).length,0)===155);
for(const [n,m]of [["savedOutcome","P196.Direct196Overflow.BSavedSevenPathEighthObstructions"],["liftOutcome","P196.Direct196Overflow.EighthBoundaryLift"]]){const o=J(n),z=p.actual_acceptance_overlays[m];ck(n+" source",eq(o.source,p.pending_providers[m].source));ck(n+" four gates",o.actual_completion.status==="PASS_LOCAL_ALL_FOUR_GATES"&&o.actual_completion.actual_stages===4);ck(n+" exact outcome",eq(z.outcome,H.pin(I[n])));ck(n+" no reentry",z.provider_reentry_permitted===false);}
const completion=J("clockCompletion"),overlay=p.actual_acceptance_overlays["P196.Direct196Overflow.ActualPrefixFromTwo"];ck("clock actual four gates",completion.status==="PASS_LOCAL_ALL_FOUR_GATES"&&completion.actual_stages===4&&completion.source==="9187de358d85e89f094769be886f58a236f07169");ck("clock exact completion",eq(overlay.completion,H.pin(I.clockCompletion)));ck("clock exact consumption",eq(overlay.consumption,H.pin(I.clockConsumption)));ck("clock no reentry",overlay.provider_reentry_permitted===false);
const raw=J("rows").root_rows,D=[14,2,8,9,8,18,1],A=[7,1,4,4,14,8,10],B=[3,10,11,11,16,13,14],C=[1,15,5,5,18,6,7],candidates=JSON.parse(k.public_definitions[0].body),survey=J("survey");
ck("raw first row",eq(raw[0].word,D)&&eq(raw[0].all,[A]));ck("raw second row",eq(raw[1].word,A)&&eq(raw[1].all,[B]));ck("raw thirteen last candidates",eq(raw[2].word,B)&&eq(raw[2].all,candidates)&&candidates.length===13);ck("unfiltered blocked retained",eq(raw[2].blocked,[C])&&eq(raw[2].edges,candidates.slice(1)));
const joined=[];for(const [index,w]of candidates.entries()){const hits=survey.unique_short_blocks.map((x,j)=>({x,j})).filter(({x})=>eq(x.rows,[D,A,B,w]));if(index===0){ck("sole unmatched branch",eq(w,C)&&hits.length===0);joined.push({index,oldest:w,kind:"ORIGINAL_INVARIANT_ABSENCE",wordCode:7510});}else{ck("saved empty trace "+index,hits.length===1&&hits[0].x.edges===3&&eq(hits[0].x.trace.map(x=>x.length),[20,10,5,0]));if(hits.length===1)joined.push({index,oldest:w,kind:"SAVED_EMPTY_TRACE",survey_index:hits[0].j,trace_state_counts:hits[0].x.trace.map(x=>x.length)});}}
const cov=J("coverage").rows.find(x=>eq(x.word,D));ck("saved complete coverage",cov.full_cached_paths===13&&cov.matched_saved_obstructions===12&&cov.missing===0&&eq(cov.unmatched,[[D,A,B,C]]));
const keys=[...new Set([I.keysData0,I.keysData1,I.keysTree].flatMap(x=>[...x.matchAll(/\.node\s+(\d+)\s+0\b/g)].map(m=>Number(m[1]))))];ck("4194 original keys including tree",keys.length===4194);ck("original key7510 absent",[1,15,5].reduce((n,x)=>19*n+x,1)===7510&&!keys.includes(7510));
ck("explicit Bool lookup",s.includes("(lookupC Agent124.FwdW3.fset (wordCode [1,15,5])).isSome = false"));ck("explicit Bool actual membership",s.includes("(wordCode (wordPrefix (columnSum c nC) 3))).isSome = true at actualMember"));
for(const [n,x,y]of [[3,0,2],[4,0,3],[5,0,4],[6,0,5],[7,0,6],[8,1,6],[9,2,6],[10,3,6]])ck("in-width unequal reflection n="+n,x<n&&y<n&&n-1-x===y&&D[x]!==D[y]);
ck("three actual predecessor calls",(s.match(/reuseThirdPrevious\[previous_with_fast_head\]/g)||[]).length===3);
ck("supplier private API",I.actualSource.includes("private theorem previous_with_fast_head")&&I.actualSource.includes("n≤K+1 ∧ 7≤K ∧ Admissible K (columnSum e K)"));
ck("SAME three maps",["stepC.1 stepC.2","stepB.1 stepB.2","stepA.1 stepA.2"].every(x=>s.includes(x)));
ck("chronological trace",s.includes("three_step_empty_impossible nC nB nA n"));ck("terminal coordinate bound",s.includes("(adD.2.2.1 7 (by omega)) emptyActual"));
ck("numeric bounds reused",s.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&s.includes("SevenColumnKernel.PalindromeBridge.canonical_unique can canE"));
ck("guard-free endpoint",!k.public_theorems[2].type.includes("room")&&!k.public_theorems[2].type.includes("clock"));
ck("clock bound15",s.includes("have clock : 15 ≤ t := by omega")&&k.clock2.actual_oldest_clock_lower_bound===12);
ck("five ordinary finite obligations",(s.match(/decide \+kernel/g)||[]).length===5);
ck("no new evaluations",p.native_actions===0&&p.new_inverse_evaluations===0&&p.new_orbit_evaluations===0&&p.provider_replays===0&&p.object_acquisitions===0);
return {schema:"P196_THIRD_CAP_AUTHOR_RESULT_V1",status:Q.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"FAIL",checks:Q.length,failed:Q.filter(x=>!x.pass),details:Q,cached_join:joined,qualification:"Static source/API and saved-data comparison; zero Lean, inverse, scalar, orbit, provider or native executions."};
};