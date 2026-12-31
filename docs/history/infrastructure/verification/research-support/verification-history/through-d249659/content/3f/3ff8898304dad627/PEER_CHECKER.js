return function(I,E,B,H){const rows=[],ck=(n,v)=>rows.push({name:n,passed:!!v}),norm=s=>s.replace(/\s+/g," ").trim(),canon=JSON.stringify;
for(const k of ["history","history_full","history_imported"]){ck("whole "+k,canon(H.pin(I[k].body))===canon(I[k].pin));}
ck("selected source",I.history.pin.git_blob===E.source);ck("selected full",I.history_full.pin.git_blob===E.full);ck("selected imported",I.history_imported.pin.git_blob===E.imported);ck("selected plan",H.pin(I.plans.history.body).git_blob===E.plan);
const p=JSON.parse(I.plans.history.body),old=JSON.parse(B),s=I.history.body,f=I.history_full.body,a=I.history_imported.body;
ck("provider set",canon(Object.keys(p.providers).sort())===canon(Object.keys(old.providers).sort()));for(const k of Object.keys(old.providers))ck("literal provider "+k,canon(p.providers[k])===canon(old.providers[k]));
ck("two pending suppliers explicit",canon(Object.keys(p.pending_providers).sort())===canon(E.pending.slice().sort()));ck("pending neutral pin",p.pending_providers[E.pending[0]].source.git_blob===I.references.Neutral.pin.git_blob);ck("pending cut pin",p.pending_providers[E.pending[1]].source.git_blob===I.cut.pin.git_blob);
ck("no target object",p.targets[0].object===null&&p.targets[0].status==="SOURCE_ONLY_UNCOMPILED");
const decl=[...s.matchAll(/^theorem\s+(\w+)([\s\S]*?):= by/gm)];ck("one public theorem",decl.length===1&&decl[0][1]===E.theorem);const ex=/^example([\s\S]*?):=/m.exec(f);ck("full theorem exact type",ex&&norm(ex[1])===norm(decl[0][2]));
const start=s.indexOf("def "+E.predicate),eq=s.indexOf(":=",start),end=s.indexOf("\ntheorem ",eq),pred=s.slice(eq+2,end).trim();const pe=f.indexOf(E.predicate+" t n d ="),pa=f.indexOf("(",pe),pz=f.indexOf(" := rfl",pa);ck("whole predicate rfl audit",norm(f.slice(pa+1,pz).trim().slice(0,-1))===norm(pred));
ck("axiom query counts",[s,f,a].map(x=>(x.match(/^#print axioms/gm)||[]).length).join(",")==="0,1,1");
ck("no proof escape",!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s+"\n"+f+"\n"+a));
const pos=Object.fromEntries(p.topological_order.map((m,i)=>[m,i]));let edges=0;for(const [m,ds] of Object.entries(p.graph))for(const d of ds)if(d.startsWith("P196.")){edges++;ck("dependency "+m+" -> "+d,d in p.graph&&pos[d]<pos[m]);}
ck("127nodes196edges",Object.keys(p.graph).length===127&&edges===196&&p.project_import_edges===196);
for(const [k,r] of Object.entries(I.references)){ck("reference body "+k,canon(H.pin(r.body))===canon(r.pin));if(k!=="Neutral")ck("reference accepted "+k,Object.values(old.providers).some(x=>canon(x).includes(r.pin.git_blob)));}
ck("no extra source clock or ports",norm(decl[0][2]).includes("(room : 6≤n)")&&!/\(.*(?:far4|far5|positive|clock).*:/.test(decl[0][2]));
ck("same predecessor witnesses",s.includes("∃ (e : Nat → Nat) (a b : Nat)")&&s.includes("Canonical (orbit 196 (t-1)) e n"));
ck("all-column map",s.includes("(∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i)"));
ck("original carry-vector fields",["carry (columnSum e n) 2=a","carry (columnSum e n) (n-2)=1","carry (columnSum e n) 3=1","carry (columnSum e n) (n-3)=1-a","carry (columnSum e n) 4=1-a","carry (columnSum e n) (n-4)=0","carry (columnSum e n) 5=b","carry (columnSum e n) (n-5)=a"].every(x=>pred.includes(x)));
ck("port implications not new premises",pred.includes("(carry (columnSum d n) (n-4)=0 → 11≤n)")&&pred.includes("(carry (columnSum d n) (n-5)=0 →"));
ck("all neutral source branches kept",s.includes("neutral_nine_one_zero_source_cases")&&s.includes("reuse119119Ten[ng_zero_one_nine]")&&s.includes("reuse119119Ten[ng_zero_zero_nine_bit]"));
ck("actual cut uses SAME e",s.includes("(t-1) n (q 5) e (by omega) small canE six"));
ck("remaining alternatives retained",pred.includes("a+b=1")&&pred.includes("(b=1 ∧ columnSum e n 5=9)")&&pred.includes("9≤columnSum e n 5 ∧ columnSum e n 5≤14"));
return {schema:"p196-root972-terminal-history-peer-result-v1",status:rows.every(x=>x.passed)?"STATIC_SOURCE_API_REVIEW_PASS":"FINDINGS",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,rows,native_entries:0,lean_parser_runs:0,provider_replays:0};}