return function(I,H){const rows=[],ck=(n,p)=>rows.push({name:n,pass:!!p}),js=JSON.stringify,norm=s=>s.replace(/\s+/g," ").trim();
for(const k of ["source","full","imported","plan","parent_source","parent_plan","contract"]){ck("whole "+k,js(H.pin(I[k].body))===js(I[k].pin));}
const p=I.plan.data,old=I.parent_plan.data,s=I.source.body,f=I.full.body;
for(const[k,v]of Object.entries(old.providers))ck("literal provider "+k,js(p.providers[k])===js(v));
ck("single pending parent",Object.keys(p.pending_providers).length===1&&Object.values(p.pending_providers)[0].source.git_blob===I.parent_source.pin.git_blob);
ck("counts",Object.keys(p.providers).length===124&&p.node_count===126&&p.pending_provider_count===1&&p.targets.length===1);
const pos=Object.fromEntries(p.topological_order.map((n,i)=>[n,i]));let edges=0;for(const[n,ds]of Object.entries(p.graph))for(const d of ds)if(d.startsWith("P196.")){edges++;ck("edge "+n+" -> "+d,d in p.graph&&pos[d]<pos[n]);}ck("edge count",edges===194&&p.project_import_edges===194);
const a=[...s.matchAll(/^theorem\s+(\w+)([\s\S]*?):= by/gm)],b=/^example([\s\S]*?):=/m.exec(f);ck("one public theorem",a.length===1&&a[0][1]===I.contract.data.theorem);ck("complete audited type",norm(a[0][2])===norm(b[1]));ck("exact public contract",norm(a[0][2])===norm(I.contract.data.complete_type));
ck("query counts",[s,f,I.imported.body].map(x=>(x.match(/^#print axioms/gm)||[]).length).join(",")==="0,1,1");
ck("no proof escape",!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s+"\n"+f+"\n"+I.imported.body));
for(const n of ["previous_context","growing_first","following_upper","ng_step"])ck("parent private API "+n,I.parent_source.body.includes("private theorem "+n)&&s.includes("reuse5910159Parent["+n+"]"));
for(const[k,r]of Object.entries(I.references))ck("whole API "+k,js(H.pin(r.body))===js(r.pin));
ck("accepted lower bound",I.references.GrowingRestriction.body.includes("A ≤ v+1 ∧ v ≤ A+10")&&s.includes("reverse.symm emitted).1"));
ck("same actual NG row",s.includes("source : wordPrefix q 6=[1,7,7,8,12,q 5]")&&s.includes("(t-1) n (q 5) e room sixth canE source"));
ck("final lower bound constant5",s.includes("q K 4 7 5 (carry q (K-3))")&&s.includes("following_lower q K 5 5"));
ck("all last-cell alternatives",I.cell_actual.data.rows.length===4&&I.cell_actual.data.all_x_le_one&&s.includes("carry q 6=0 ∨ carry q 6=1"));
ck("no diagnostics imported",!s.includes("cell_actual")&&!s.includes("AUTHOR"));
ck("bounded prior-art lookup",I.prior_art.data.actual.exit_code===1&&I.prior_art.data.actual.output==="");
return{schema:"p196-root972-5910159-cut-author-result-v1",status:rows.every(r=>r.pass)?"AUTHOR_SOURCE_CHECKS_PASS_UNCOMPILED":"FINDINGS",passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,rows,native_actions:0};}