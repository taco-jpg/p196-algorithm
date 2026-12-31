function authorCheck(I,H,D){
 const checks=[],check=(id,ok)=>checks.push({id,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const p=JSON.parse(I.plan.body),b=JSON.parse(I.base.body),u=JSON.parse(I.m203.body),c=JSON.parse(I.contracts.body);
 for(const [k,x]of Object.entries(I))if(x&&typeof x.body==="string")check("identity:"+k,eq(H.pin(x.body),x.pin));
 for(const t of c.public){const d=D(I.source.body,t.name.split(".").at(-1)),h=d.slice(d.indexOf("\n")).split(":=")[0].trim();check("public-type:"+t.name,norm(h)===norm(t.header));check("full-audit:"+t.name,norm(I.full.body).includes(norm("example "+h+" :=")));check("audit-call:"+t.name,norm(I.full.body).includes(norm(t.name+" "+t.arguments)));}
 const q=s=>[...s.matchAll(/^#print axioms ([^\n]+)/gm)].map(x=>x[1]);
 check("query-contract",q(I.source.body).length===2&&q(I.full.body).length===2&&q(I.imported.body).length===2);
 check("no-placeholder",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(I.source.body));
 check("old-cap-used-once",I.source.body.split("actual196_six_four_impossible").length===2);
 for(const [n,r]of Object.entries(p.providers))check("literal-provider:"+n,eq(r,b.providers[n]||u.providers[n]));
 const rows={...p.providers,...Object.fromEntries(p.targets.map(x=>[x.module,x]))},pos=Object.fromEntries(p.topological_order.map((x,i)=>[x,i]));
 check("count",Object.keys(p.providers).length===128&&p.node_count===129&&p.project_import_edges===199&&Object.keys(p.pending_providers).length===0);
 for(const [n,r]of Object.entries(rows)){check("declared-imports:"+n,eq(r.imports,p.graph[n]));check("closed-order:"+n,r.imports.every(x=>["Lean","Std"].includes(x)||(rows[x]&&pos[x]<pos[n])));}
 const fixtures=[
 {out:[12,8],src:[6,4],low:[0,0,0],far:[0,0,0]},
 {out:[12,17],src:[6,8],low:[0,0,0],far:[0,0,1]},
 {out:[3,11],src:[1,15],low:[0,0,1],far:[0,1,1]},
 {out:[7,3,16],src:[3,11,17],low:[0,0,1,1],far:[0,1,1,1]},
 {out:[14,7,13],src:[7,3,16],low:[0,0,0,1],far:[0,0,1,1]}
 ];
 for(const f of fixtures)check("selected-ng:"+f.out.join(","),f.src.every((x,i)=>Math.floor((x+f.low[i])/10)===f.low[i+1]&&Math.floor((x+f.far[i+1])/10)===f.far[i]&&(x+f.low[i])%10+(x+f.far[i+1])%10===f.out[i]));
 const seventeen=[],bad=[];
 for(let x=0;x<=18;x++)for(let f=0;f<2;f++)for(let r=0;r<2;r++){
  if(f===Math.floor((x+r)/10)&&17===(x+1)%10+(17+f)%10)seventeen.push({x,f,r});
  const l=Math.floor(x/10);if(1===Math.floor((x+r)/10)&&18===x%10+(x+r)%10)bad.push({x,l,r});
 }
 check("new-seventeen-cell",seventeen.length===2&&seventeen.every(x=>x.x===18));
 check("new-ng-eighteen-empty",bad.length===0);
 return {schema:"p196-fourteen-seven-thirteen-author-check-v1",status:"SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,selected_ng_fixtures:fixtures,new_seventeen_cell:seventeen,new_ng_eighteen:bad,native_actions:0,accepted_proof_replays:0,graph_enumerations:0,object_acquisitions:0};
}