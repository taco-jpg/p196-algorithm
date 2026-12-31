return function(I,get,H){
const checks=[],put=(name,pass)=>checks.push({name,pass:!!pass}),flat=s=>s.replace(/\s+/g,""),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const[k,v]of Object.entries(I.files))put("whole_pin:"+k,same(H.pin(v.body),v.pin));
const s=I.files.source.body,f=I.files.full.body,m=I.files.imported.body,p=JSON.parse(I.files.plan.body),parent=JSON.parse(I.files.parentPlan.body),c=JSON.parse(I.files.contracts.body),t=p.targets[0];
put("exact_single_parent_import",same(s.match(/^import .+$/gm),["import "+parent.targets[0].module]));put("literal_original_providers",same(p.providers,parent.providers));put("literal_pending_parent",same(p.pending_providers[parent.targets[0].module],parent.targets[0]));put("minimal_closure",p.provider_count===3&&p.pending_provider_count===1&&p.node_count===5&&p.reachable_node_count===5&&p.project_import_edges===4);
for(const[k,file]of [["source","source"],["audit","full"],["imported_audit","imported"]])put("selected_pin:"+k,same(t[k],I.files[file].pin));
for(const d of c.contracts){const name=d.name.split(".").at(-1),src=get(s,name),start=src.indexOf(name)+name.length,end=src.indexOf(d.kind==="definition"?":=":":= by",start);put("complete_header:"+name,flat(src.slice(start,end))===flat(d.header));
if(d.kind==="definition"){put("complete_body:"+name,flat(src.slice(end+2))===flat(d.body));put("full_definition:"+name,flat(f).includes(flat("= ("+d.body+") := by rfl")));}else put("full_theorem:"+name,flat(f).includes(flat("example "+d.header+" := by exact "+d.name+" "+d.arguments)));
for(const[k,body,needle]of [["source",s,"#print axioms "+name],["full",f,"#print axioms "+d.name],["imported",m,"#print axioms "+d.name]])put(k+"_query:"+name,body.includes(needle));
put("imported_check:"+name,m.includes("#check "+d.name));}
put("actual_event_counts",same([s,m,f].map(x=>(x.match(/^#(?:check|print axioms) /gm)||[]).length),[4,8,4]));
put("no_untrusted_escape",!/\b(sorry|admit|native_decide|unsafe|axiom)\b|#eval|run_tac/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
for(const name of["outer_large_overflow","folded_delay_update","folded_emission_overflow","canonical_next_overflow"])put("original_api:"+name,get(I.files.foundation.body,name).includes(name));
put("original_prefix_api",get(I.files.actualPrefix.body,"actual_forwardPrefix").includes("(hk : k ≤ L)"));
for(const needle of["actual_current_forward_collar t n d room can head","let q := columnSum d n","let e := output q","let r := columnSum e n","let f := extended r n","canonical_next_overflow (orbit 196 (t+1)) e n canE growing","have room7 : 7≤n","let gamma := carry r (n-6)","beta=1 → gamma=0","beta=0 → carry r (n-7)=gamma"])put("retained_control:"+needle,s.includes(needle));
for(const beta of[0,1])for(const gamma of[0,1]){const w=[11,9,1,11+beta,9*(1-beta),9*(1-beta)],lo=[],hi=[],lc=[0],hc=Array(7);hc[6]=gamma;
for(let i=0;i<6;i++){lo[i]=(w[i]+lc[i])%10;lc.push(Math.floor((w[i]+lc[i])/10));}
for(let i=5;i>=0;i--){hi[i]=(w[i]+hc[i+1])%10;hc[i]=Math.floor((w[i]+hc[i+1])/10);}
put("case"+beta+gamma+":growth",hc[0]===1);put("case"+beta+gamma+":low6",lc[6]===1-beta);
const image=[lo[0]+1,...lo.slice(1).map((x,i)=>x+hi[i])],expected=beta===0?[2,1,11,3,1+gamma,9*(1-gamma)]:[2,1,11,4,3,0];
put("case"+beta+gamma+":head6",same(image,expected));
const deltas=[0,1].filter(delta=>Math.floor((9*(1-beta)+delta)/10)===gamma);put("case"+beta+gamma+":conditional_reflection",beta===0?same(deltas,[gamma]):same(deltas,gamma===0?[0,1]:[]));
for(const delta of deltas){const seventh=(9*(1-beta)+lc[6])%10+(w[5]+gamma)%10;put("case"+beta+gamma+delta+":seventh",seventh===9*(1-beta)*(1-gamma));}}
return{schema:"p196-root-forward-next-peer-result-v1",status:"SOURCE_ONLY_UNCOMPILED",comparisons:checks.length,failures:checks.filter(x=>!x.pass).length,checks,native:0};}