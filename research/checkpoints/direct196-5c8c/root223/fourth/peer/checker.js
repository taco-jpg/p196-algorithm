return function(I,H,R){
const Q=[];const ck=(name,pass)=>Q.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s/g,""),J=k=>JSON.parse(I[k]);
for(const[k,p]of Object.entries(R.files))ck("input "+k,eq(H.pin(I[k]),p));
const s=I.source,f=I.full,im=I.imported,p=J("plan"),old=J("initialPlan"),prior=J("priorTwoPlan"),clock=J("clockPlan"),trace=J("tracePlan"),raw=J("raw");
ck("ordinary proofs",!/\b(sorry|admit|native_decide|sorryAx|axiom|by_contra)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
ck("public declaration counts",[...s.matchAll(/^def /gm)].length===1&&[...s.matchAll(/^theorem /gm)].length===4);
ck("source queries5",[...s.matchAll(/^#print axioms /gm)].length===5);
ck("full examples/queries5",[...f.matchAll(/^example\b/gm)].length===5&&[...f.matchAll(/^#print axioms /gm)].length===5);
ck("imported checks/queries5",[...im.matchAll(/^#check /gm)].length===5&&[...im.matchAll(/^#print axioms /gm)].length===5);
const types=[
["cached_tree_coverage","(a b c : List Nat) (ha : a ∈ fastPrefixPredecessors [14,11,8,9,8,9,1]) (hb : b ∈ fastPrefixPredecessors a) (hc : c ∈ fastPrefixPredecessors b) : [c,b,a,[14,11,8,9,8,9,1]] ∈ recordedBlocks","a b c ha hb hc"],
["recorded_case","(a b c : List Nat) (member : [c,b,a,[14,11,8,9,8,9,1]] ∈ recordedBlocks) : c.take 3 = [1,16,7] ∨ propagate [c,b,a,[14,11,8,9,8,9,1]] (List.range 19) = []","a b c member"],
["forbidden_oldest_prefix",": ¬ Mem Agent124.FwdW3.fset [1,16,7]",""],
["actual_fourteen_eleven_eight_nine_impossible","(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 7 = [14,11,8,9,8,9,1]) : False","t n d can head"]];
for(const[name,type,args]of types){const a=s.indexOf("theorem "+name)+("theorem "+name).length;ck("source type "+name,norm(s.slice(a,s.indexOf(":=",a)))===norm(type));ck("full type "+name,norm(f).includes(norm("example "+type+" :=")));ck("full application "+name,norm(f).includes(norm(name+" "+args)));ck("imported query "+name,im.includes("#check Direct196Overflow.BFourteenElevenEightNineCap."+name));}
const marker="def recordedBlocks : List (List (List Nat)) :=",a=s.indexOf(marker)+marker.length,body=s.slice(a,s.indexOf("\n\nset_option",a)).trim(),parts=body.split(/\s*::\s*/);
ck("recorded final empty",parts[parts.length-1]==="[]");const blocks=parts.slice(0,-1).map(JSON.parse);ck("full definition literal",norm(f).includes(norm("example : recordedBlocks = "+body+" := rfl")));ck("eleven literal blocks",blocks.length===11&&eq(blocks,raw.chronological_blocks));
ck("WORDCODE-OPEN-01 closed",s.includes("SevenColumn.Certificate.wordCode [1,16,7]"));
ck("exact source inverse",s.replace("SevenColumn.Certificate.wordCode [1,16,7]","wordCode [1,16,7]")===I.initialSource);
const inv=JSON.parse(JSON.stringify(p));inv.targets[0].source=old.targets[0].source;delete inv.source_spelling_repair;ck("exact plan inverse",eq(inv,old));
ck("repair provenance",p.source_spelling_repair.peer_finding==="WORDCODE-OPEN-01"&&eq(p.source_spelling_repair.old_source,H.pin(I.initialSource))&&eq(p.source_spelling_repair.old_plan,H.pin(I.initialPlan)));
ck("original namespace",I.originalCertificate.includes("namespace SevenColumn.Certificate")&&I.originalCertificate.includes("def wordCode (w : Word)"));
ck("no exported alias",!/^export /m.test(I.originalCodeCert)&&!/(?:def|abbrev) wordCode\b/.test(I.originalCodeCert));
ck("original Mem definition",I.originalForward.includes("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true"));
ck("original recursive prefix",I.originalActualPrefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")&&I.originalActualPrefix.includes("| n + 1 => q start :: segment q (start + 1) n"));

for(const[key,name]of [["source","source"],["audit","full"],["imported_audit","imported"]])ck("target pin "+key,eq(p.targets[0][key],H.pin(I[name])));
ck("source imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),p.targets[0].imports));ck("events5/0/10/5",eq(p.ordered_native_events,[5,0,10,5]));
ck("source-only target",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].object===null);
ck("83 original providers",Object.keys(p.providers).length===83);
for(const[m,r]of Object.entries(prior.providers)){ck("original source "+m,eq(r.source,p.providers[m].source));ck("original object "+m,eq(r.object,p.providers[m].object));ck("original whole record "+m,eq(r,p.providers[m]));}
for(const[label,parent]of [["clock",clock],["trace",trace]])for(const[m,r]of Object.entries(parent.providers))ck(label+" overlap "+m,eq(r,p.providers[m]));
ck("six new inherited records",Object.keys(p.pending_providers).length===6);
for(const[m,r]of Object.entries(prior.pending_providers))ck("new supplier exact "+m,eq(r,p.pending_providers[m]));
ck("clock supplier9187",eq(clock.targets[0],p.pending_providers[clock.targets[0].module]));
const all={...p.providers,...p.pending_providers,[p.targets[0].module]:p.targets[0]};
ck("90 nodes",Object.keys(all).length===90);ck("graph literal",eq(p.graph,Object.fromEntries(Object.entries(all).map(([m,r])=>[m,r.imports]))));
const seen=new Set(),active=new Set(),order=[];function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;if(active.has(m)||!all[m])throw Error("invalid graph");active.add(m);all[m].imports.forEach(visit);active.delete(m);seen.add(m);order.push(m);}visit(p.targets[0].module);
ck("all90 reachable",seen.size===90);ck("valid supplied topology",p.topological_order.length===90&&new Set(p.topological_order).size===90&&Object.keys(all).every(m=>p.topological_order.includes(m))&&Object.entries(all).every(([m,row])=>row.imports.filter(d=>d.startsWith("P196.")).every(d=>p.topological_order.indexOf(d)<p.topological_order.indexOf(m))));ck("155 edges",Object.values(p.graph).reduce((n,x)=>n+x.filter(m=>m.startsWith("P196.")).length,0)===155);
const idx=new Map(raw.raw_rows.map(x=>[JSON.stringify(x.word),x])),paths=[],D=raw.terminal;
for(const a of idx.get(JSON.stringify(D)).all)for(const b of idx.get(JSON.stringify(a)).all)for(const c of idx.get(JSON.stringify(b)).all)paths.push([c,b,a,D]);
ck("seven raw rows",raw.raw_rows.length===7);ck("all eleven raw paths",eq(paths,blocks));
const survey=J("survey").unique_short_blocks;let rejected=0,empty=0;
for(const[j,b]of blocks.entries()){ck("block sizes "+j,b.length===4&&b.every(w=>w.length===7));ck("same terminal "+j,eq(b[3],D));const hits=survey.filter(x=>eq(x.rows,[...b].reverse()));if(eq(b[0].slice(0,3),[1,16,7])){rejected++;ck("recorded blocked oldest "+j,idx.get(JSON.stringify(b[1])).blocked.some(w=>eq(w,b[0])));ck("no empty claim "+j,hits.length===0);}else{empty++;ck("saved empty "+j,hits.length===1&&hits[0].edges===3&&eq(hits[0].trace.map(x=>x.length),[20,10,5,0]));}}
ck("8 empty and3 rejected",empty===8&&rejected===3);const cov=J("coverage").rows.find(x=>eq(x.word,D));ck("saved completeness",cov.full_cached_paths===11&&cov.matched_saved_obstructions===8&&cov.missing===0&&cov.unmatched.length===3);
const keys=new Set([I.keysData0,I.keysData1,I.keysTree].flatMap(s=>[...s.matchAll(/\.node\s+(\d+)\s+0\b/g)].map(x=>Number(x[1]))));ck("all4194 original keys",keys.size===4194);ck("code7531 absent",[1,16,7].reduce((n,x)=>19*n+x,1)===7531&&!keys.has(7531));

for(const[n,i,j]of [[3,0,2],[4,0,3],[5,0,4],[6,0,5],[7,0,6],[8,1,6],[9,2,6],[10,3,6]])ck("in-width contradiction "+n,i<n&&j<n&&n-1-i===j&&D[i]!==D[j]);
ck("numeric width and uniqueness",s.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&s.includes("SevenColumnKernel.PalindromeBridge.canonical_unique can canE"));
ck("clock15 and width11",s.includes("have clock : 15 ≤ t := by omega")&&s.includes("have room : 11 ≤ n :="));
ck("three actual factories",(s.match(/reuseFourthPrevious\[previous_with_fast_head\]/g)||[]).length===3);
ck("oldest canonical/time retained",s.includes("(((t-1)-1)-1) nC c canC (by omega)"));
ck("chronological trace and maps",s.includes("three_step_empty_impossible nC nB nA n")&&["stepC.1 stepC.2","stepB.1 stepB.2","stepA.1 stepA.2"].every(x=>s.includes(x)));
ck("same terminal eighth bound",s.includes("(adD.2.2.1 7 (by omega)) emptyActual"));
ck("three ordinary finite obligations",(s.match(/decide \+kernel/g)||[]).length===3);
const cc=J("clockCompletion");ck("separate actual clock2 acceptance",cc.source==="9187de358d85e89f094769be886f58a236f07169"&&cc.status==="PASS_LOCAL_ALL_FOUR_GATES"&&cc.actual_stages===4);
ck("no native/inverse/scalar action",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&raw.new_inverse_evaluations===0&&raw.new_scalar_evaluations===0);
return {schema:"P196_FOURTH_CAP_DISTINCT_PEER_RESULT_V1",status:Q.every(x=>x.pass)?"PASS_SOURCE_API_REVIEW_ONLY":"OPEN_FINDING",checks:Q.length,failed:Q.filter(x=>!x.pass),details:Q,qualification:"Independent static consumer/API and literal saved-data comparisons; no Lean/provider/inverse/scalar execution. Reviewer authored inherited1902/45bbb and the separate third cap."};
};