return function check(I,H,getDecl){
 const c=[],ok=(name,p)=>c.push({name,pass:!!p}),norm=s=>s.replace(/\s+/g," ").trim();
 for(const [k,x]of Object.entries(I.files))ok("pin "+k,JSON.stringify(H.pin(x.body))===JSON.stringify(x.pin));
 const t=I.target,p=JSON.parse(I.files.plan.body),s=I.files.source.body,f=I.files.full.body;
 for(const [k,x]of Object.entries(I.files))if(["source","full","imported"].includes(k)){
  ok(k+" no escapes",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(x.body.replace(/\/-[\s\S]*?-\//g,"")));
  ok(k+" exact queries",JSON.stringify([...x.body.matchAll(/^#print axioms (\S+)/gm)].map(r=>r[1]))===JSON.stringify(t.query_names));
 }
 for(const ct of t.contracts){
  const d=getDecl(s,ct.name.split(".").pop()),pos=d.indexOf(":="),header=d.slice(0,pos).replace(/^(theorem|def)\s+\S+\s*/,"");
  ok(ct.name+" literal header",norm(header)===norm(ct.header));
  if(ct.kind==="theorem")ok("full caller example",norm(f).includes("example "+norm(header)+" :="));
  else{ok("literal body",norm(d.slice(pos+2))===norm(ct.body));ok("full body audit",f.replace(/\s+/g,"").includes("=("+ct.body.replace(/\s+/g,"")+"):=rfl"));}
 }
 ok("original125 literal retained",JSON.stringify(p.providers)===JSON.stringify(I.base.providers));
 ok("no pending supplier",p.pending_provider_count===0&&p.provider_count===125&&p.node_count===126&&p.project_import_edges===194);
 ok("exact target",JSON.stringify(p.targets[0])===JSON.stringify(t));
 const rows=[...Object.values(p.providers),...p.targets],pos=Object.fromEntries(p.topological_order.map((m,i)=>[m,i]));let good=true,e=0;
 for(const r of rows)for(const d of r.imports)if(d.startsWith("P196.")){e++;good&&=d in pos&&pos[d]<pos[r.module];}
 ok("closed topological DAG",good&&rows.length===126&&e===194&&new Set(p.topological_order).size===126);
 ok("own-width-six caller",t.contracts[0].header.includes("(room : 6≤n)")&&!t.contracts[0].header.includes("(ht"));
 ok("same predecessor full map",s.includes("∃ e, Canonical (orbit 196 (t-1)) e n")&&s.includes("(∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i)"));
 ok("all12 ports",t.contracts[1].body.split("carry (columnSum e n)").length-1===13);
 ok("accepted mode reused",s.includes("mode_ten_eighteen_four 15 9"));
 ok("neutral alternatives retained",s.includes("ng_zero_one_nine")&&s.includes("have choices : (q 5=4 ∧ carry q 6=0) ∨ (q 5=9 ∧ carry q 6=1)"));
 ok("source only",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_actions===0&&p.provider_replays===0&&!t.object);
 return{schema:"p196-root202-101815979-author-v1",checked:c.length,failed:c.filter(x=>!x.pass).length,checks:c,qualification:"Source contracts and dependency identities; no Lean invocation."};
};