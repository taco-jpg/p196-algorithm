const H=new Function(X.integrity)(),checks=[];function check(n,v){checks.push({name:n,pass:!!v});}const S=X.source,F=X.full,I=X.imported,P=X.plan,T=P.targets[0],C=X.contracts,ns="Direct196Overflow.COneAOneLiveParentPhysical";
check("source pin",JSON.stringify(H.pin(S))===JSON.stringify(T.source));check("full pin",JSON.stringify(H.pin(F))===JSON.stringify(T.audit));check("imported pin",JSON.stringify(H.pin(I))===JSON.stringify(T.imported_audit));
check("no proof escapes",!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S)));
check("six public definitions",(S.match(/^def /gm)||[]).length===6);check("two public theorems",(S.match(/^theorem /gm)||[]).length===2);
check("eight source queries",(S.match(/^#print axioms /gm)||[]).length===8);check("eight full queries",(F.match(/^#print axioms /gm)||[]).length===8);
check("imported query contract",(I.match(/^#check /gm)||[]).length===8&&(I.match(/^#print axioms /gm)||[]).length===8);
check("eight full examples",(F.match(/^example /gm)||[]).length===8);check("events",JSON.stringify(P.ordered_native_events)==="[8,0,16,8]");
for(const c of C){const name=c.name.split(".").pop();check("full query "+name,F.includes("#print axioms "+c.name+"\n"));check("imported query "+name,I.includes("#check "+c.name+"\n")&&I.includes("#print axioms "+c.name+"\n"));if(c.kind==="definition"){check("source definition "+name,new RegExp("def "+name+" ").test(S)&&S.includes(c.body));check("full definition "+name,F.includes(c.name+" "+c.arguments+" = "+c.body+" := rfl"));}else{check("source full theorem type "+name,S.includes("theorem "+name+" "+c.header+" := by")||S.includes("theorem "+name+"\n    "+c.header+" := by"));check("full theorem application "+name,F.includes("example "+c.header+" :=\n  "+c.name+(c.arguments?" "+c.arguments:"")+"\n"));}}
for(const [m,row]of Object.entries(X.originals))check("literal provider "+m,JSON.stringify(row)===JSON.stringify(P.providers[m]));
check("3 original providers",Object.keys(P.providers).length===3&&P.provider_count===3&&Object.keys(P.pending_providers).length===0);
const order=P.topological_order,seen=new Set();let edges=0;for(const m of order){check("topological "+m,(P.graph[m]||[]).every(q=>!q.startsWith("P196.")||seen.has(q)));seen.add(m);edges+=(P.graph[m]||[]).filter(q=>q.startsWith("P196.")).length;}
check("4nodes3edges",seen.size===4&&edges===3&&P.node_count===4&&P.project_import_edges===3);
check("only actual-prefix direct import",T.imports.length===1&&T.imports[0]==="P196.Agent104P620Witness.ActualPrefix");
check("finite Fin28 obligations",S.includes("(∀ i : Fin 28,gRow variant i.val≤18)")&&S.includes("(∀ i : Fin 28,gRow variant i.val=gRow variant (28-1-i.val))"));
check("original admissible_next reused three times",(S.match(/:= admissible_next/g)||[]).length===3);
check("full pointwise maps literal",(S.match(/\(fun _ _ => rfl\)/g)||[]).length===3);
check("actual196 not asserted",!S.includes("Canonical (orbit")&&!S.includes("orbit 196"));
check("five completed rows",X.data.results.length===5);
function norm(xs){let c=0;const d=[];for(const x of xs){d.push((x+c)%10);c=Math.floor((x+c)/10);}if(c)d.push(c);const w=d.map((x,i)=>x+d[d.length-1-i]);return{word:w,outer:c};}
function carryAt(w,k){let c=0;for(let i=0;i<k;i++)c=Math.floor((w[i]+c)/10);return c;}
const expected=[1,2,3,4,9];for(let v=0;v<5;v++){const d=X.data.results[v],g=d.G,r=norm(g),p=norm(r.word),cur=norm(p.word);
 check("G literal "+v,S.includes("["+g.join(",")+"]"));
 check("G length/bound/positivity "+v,g.length===28&&g[0]>0&&g.every(x=>x>=0&&x<=18));
 check("G symmetry "+v,g.every((x,i)=>x===g[27-i]));
 check("original seed "+v,JSON.stringify(g.slice(0,7))===JSON.stringify(X.raw.row.all[d.raw_index]));
 check("raw seed retained "+v,X.raw.row.edges.some(w=>JSON.stringify(w)===JSON.stringify(g.slice(0,7))));
 check("three full normalized rows "+v,JSON.stringify(r.word)===JSON.stringify(d.R)&&JSON.stringify(p.word)===JSON.stringify(d.P)&&JSON.stringify(cur.word)===JSON.stringify(d.C));
 check("exact modes/widths "+v,r.outer===1&&p.outer===0&&cur.outer===0&&r.word.length===29&&p.word.length===29&&cur.word.length===29);
 check("three exact heads "+v,JSON.stringify(r.word.slice(0,7))==="[1,7,7,8,14,14,9]"&&JSON.stringify(p.word.slice(0,7))==="[2,14,14,17,9,9,9]"&&JSON.stringify(cur.word.slice(0,7))==="[5,9,10,15,9,9,9]");
 check("SAME cut7 "+v,carryAt(r.word,7)===1&&carryAt(r.word,22)===0&&carryAt(p.word,7)===1&&carryAt(p.word,22)===0);
 check("target eighth "+v,r.word[7]===expected[v]&&d.value===expected[v]);
}
check("nine can exit",X.data.results[4].R[7]===9&&X.data.results[4].R[8]===9&&X.data.results[4].R[9]===2);
check("native zero",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0);

check("same raw45 parent all five",X.data.results.every(d=>d.raw_index===45&&d.parent_cache_index===14398&&JSON.stringify(d.G.slice(0,7))==="[10,15,1,16,16,7,11]"));
check("G head retained in public theorem",C[6].header.includes("wordPrefix (gRow variant) 7=[10,15,1,16,16,7,11]"));
check("same original three provider rows",JSON.stringify(P.providers)===JSON.stringify(X.old_plan.providers));
check("six complete definition headers",C.filter(c=>c.kind==="definition").every(c=>F.includes("example "+c.header.slice(0,c.header.lastIndexOf(" : "))+" :")));
for(let v=0;v<5;v++){const d=X.data.results[v],m=X.live_mask;
 check("saved parent plain live "+v,m.plain_live===true&&d.parent_pruning.plain_live===true);
 check("saved parent eighth live "+v,!!(m.eighth_mask&(1<<d.G[7]))&&d.parent_pruning.eighth_live===true);
 check("saved parent pair live "+v,!!(m.pair_masks[d.G[7]]&(1<<d.G[8]))&&d.parent_pruning.pair_live===true);
 check("completed tail reused "+v, d.G.slice(9,19).every((x,i)=>v===4?x===0:x===X.old_data.results[v].G[9+i]));
}
function proofText(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/\s+/g,"");}
let inverse=S.replaceAll("COneAOneLiveParentPhysical","COneAOnePhysicalCompletions")
 .replace(C[0].body,X.old_contracts[0].body)
 .replace(/^\s*wordPrefix \(gRow (?:variant|v)\) 7=\[10,15,1,16,16,7,11\] ∧\n/gm,"")
 .replaceAll("gHead,","").replace("rRow ⟨4,by decide⟩ 9=2","rRow ⟨4,by decide⟩ 9=1");
check("literal operative proof inverse",proofText(inverse)===proofText(X.old_source));
check("no completed forward or inverse search replay",/reuse/i.test(X.data.construction));

const failed=checks.filter(x=>!x.pass);return{schema:"P196_C1A1_LIVE_PARENT_PHYSICAL_AUTHOR_RESULT_V1",status:failed.length?"FAIL":"PASS_SOURCE_API_UNCOMPILED",checks:checks.length,failed,comparisons:checks,native_calls:0,Lean_status:"NOT_RUN"};