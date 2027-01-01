return function(I,H){const cs=[],ck=(name,ok)=>cs.push({name,ok:!!ok}),b=I.bodies,s=b.source,p=JSON.parse(b.plan),c=JSON.parse(b.contracts),o=p.providers["P196.Direct196Overflow.COneAOneG42PairedHistory"];
for(const[k,v]of Object.entries(I.refs)){const q=H.pin(b[k]);ck("whole:"+k,["bytes","sha256","git_blob"].every(f=>q[f]===v[f]));}
ck("author350 literal",I.author_reproduction.checks===350&&I.author_reproduction.failed===0&&H.pin(JSON.stringify(I.author_reproduction,null,2)+"\n").git_blob===I.author_result.git_blob);
const oc=o.contracts[0].header.split(") :\n").slice(-1)[0].trimStart();ck("entire old conclusion",c[1].header.includes("("+oc+") ∧\n    r 8=9"));
ck("literal public theorem",s.includes(c[1].header)&&b.full.includes("example "+c[1].header+" :="));
ck("literal predicate",s.includes(c[0].body)&&b.full.includes("("+c[0].body+") := Iff.rfl"));
ck("old guards derived",s.includes("have gSeven : columnSum d n 7=16 := by omega")&&s.includes("mapH mapJ gSeven gEightCases"));
ck("future complete maps",["mapG","mapR","mapP"].every(m=>c[1].header.includes("("+m+" : ∀ k,k<n+1 →")));
ck("same physical reflected cuts",["(columnSum j J) J 9","(columnSum h H) H 9","(columnSum d n) n 9"].every(v=>s.includes("folded_carry_transition "+v)));
ck("both J/G growing and H flat",s.includes("adH.2.2.2.1 zeroH")&&s.includes("(by omega) oneJ")&&s.includes("(by omega) growingG"));
ck("new bounds output",c[1].header.includes("1≤r 9 ∧ (columnSum d n 8=2 → 3≤r 9)"));
ck("private kernels only",(s.match(/decide \+kernel/g)||[]).length===3&&!c[1].header.includes("middleWitness"));
ck("no admission",!(/\b(?:sorry|admit|axiom|native_decide)\b/).test(s));
ck("accepted-only graph",p.provider_count===88&&p.pending_provider_count===0&&p.node_count===89&&p.project_import_edges===153);
ck("original history object",o.source.git_blob==="e2d2c53fad7ac81f1690fe213d918a6cb264dd76"&&o.object.git_blob==="68530d9d2c1fc7903089f1cfb7fbfaf7fe452030");
ck("no G47 pending dependency",!Object.keys(p.graph).some(k=>k.includes("G47PairedHistory")));
ck("uncompiled explicit",p.targets[0].object===null&&p.targets[0].status==="SOURCE_ONLY_UNCOMPILED");
return{checks:cs,passed:cs.filter(c=>c.ok).length,failed:cs.filter(c=>!c.ok).length,native_calls:0,inverse_calls:0};};