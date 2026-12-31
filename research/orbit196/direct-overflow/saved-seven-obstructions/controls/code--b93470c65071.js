return function review(I,H,get){
const C=[];const ck=(name,ok)=>C.push({name,ok:!!ok});const norm=s=>s.replace(/\s+/g," ").trim();const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const [name,f]of Object.entries(I.files))ck(name+" whole bytes",eq(H.pin(f.body),f.pin));
const S=I.files.source.body,F=I.files.full.body,A=I.files.imported.body,P=JSON.parse(I.files.plan.body),contracts=JSON.parse(I.files.contracts.body).contracts;
ck("exact original import only",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Agent104P620Witness.ActualPrefix"]));
ck("no proof escape token",!/(^|\s)(sorry|admit|axiom|opaque|unsafe|native_decide)(\s|$)/m.test(S));
ck("source explicitly uncompiled",S.includes("SOURCE_ONLY_UNCOMPILED"));
for(const c of contracts){const name=c.name.split(".").pop(),decl=get(S,name),head=decl.slice(0,decl.indexOf(":=")).replace(/^(def|theorem)\s+\S+\s*/,"");ck(name+" literal header",norm(head)===norm(c.header));if(c.kind==="definition")ck(name+" literal body",norm(decl.slice(decl.indexOf(":=")+2))===norm(c.body));ck(name+" full audit",F.includes(c.name)&&F.includes(c.arguments));ck(name+" imported query",A.includes(c.name));}
ck("complete seven-row admissibility",norm(get(S,"SevenRow")).includes(norm("7≤n ∧ Admissible n q ∧ wordPrefix q 7=w")));
ck("physical equality covers every target coordinate",norm(get(S,"PhysicalStep")).includes(norm("nextWidth q L=M ∧ ∀ i,i<M → nextColumns q L i=r i")));
ck("three literal original provider rows",P.provider_count===3&&eq(P.providers,I.originalProviders));
ck("no pending provider",P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0);
ck("minimal graph4 nodes3 edges",P.node_count===4&&P.reachable_node_count===4&&P.project_import_edges===3);
ck("actual ordered query event contract",eq(P.targets[0].source_stage_query_contract,[4,0,8,4]));
const bridge=get(S,"saved_bridge_three_edges_impossible"),words=[[6,0,18,14,18,1,14],[3,0,9,7,9,0,17],[1,10,9,3,4,10,8],[10,18,9,12,1,18,9]],saved=JSON.parse(I.files.entry.body).entry;
for(let j=0;j<4;j++){ck("literal saved backward index"+(10+j),eq(saved[10+j],words[j]));ck("bridge binds complete row"+j,bridge.includes("["+words[j].join(",")+"]"));ck("eighth room follows differing endpoints"+j,words[j][0]!==words[j][6]);}
const low=(w,k)=>{let c=0;for(let i=0;i<k;i++)c=Math.floor((w[i]+c)/10);return c;};
ck("A low6=0",low(words[1],6)===0);ck("B low6=1",low(words[2],6)===1);ck("B low7=0",low(words[2],7)===0);ck("C low6=1",low(words[3],6)===1);
for(const name of ["aImage6","bImage6","cImage6","aFar7","aValue7","bFar7","bValue7","cLower"])ck("retained same-row bridge obligation "+name,bridge.includes("have "+name+" :"));
ck("exact full-map eighth use B",bridge.includes("stepB.2 7"));ck("exact full-map eighth use C",bridge.includes("stepC.2 7"));
ck("source ordered audits",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["saved_bridge_three_edges_impossible","saved_cycle_four_edges_impossible","SevenRow","PhysicalStep"]));
ck("source bounded claim",S.includes("They do not exclude every predecessor of their root or establish P196."));
return {schema:"P196_ROOT_SAVED_SEVEN_BRIDGE_SOURCE_REVIEW_V1",status:C.every(x=>x.ok)?"PASS_SOURCE_REVIEW_LEAN_PENDING":"FAIL",checked:C.length,failed:C.filter(x=>!x.ok).length,checks:C,scope:"Root independently reviewed SevenRow, PhysicalStep and the three-edge bridge. Parent separately reviews shared private helpers and four-edge-cycle proof. This is not Lean execution or an all-history/root exclusion.",native_runs:0,provider_replays:0,inverse_evaluations:0};
};