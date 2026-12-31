return function peer(I,get,H){
const checks=[],put=(name,pass)=>checks.push({name,pass:!!pass}),flat=s=>s.replace(/\s+/g,""),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const[k,v]of Object.entries(I.files))put("pin:"+k,same(H.pin(v.body),v.pin));
const p=JSON.parse(I.files.plan.body),t=p.targets[0],s=I.files.source.body,f=I.files.full.body,m=I.files.imported.body;
put("sole_original_foundation",same(p.providers[I.foundation.module],I.foundation)&&Object.keys(p.providers).length===1);
put("no_pending",p.pending_provider_count===0);put("two_node_one_edge",p.node_count===2&&p.reachable_node_count===2&&p.project_import_edges===1);
put("literal_graph",same(p.graph,{[I.foundation.module]:I.foundation.imports,[t.module]:[I.foundation.module]}));
for(const[k,name]of[["source","source"],["audit","full"],["imported_audit","imported"]])put("selected:"+name,same(t[k],I.files[name].pin));
for(const c of t.contracts){const n=c.name.split(".").pop(),d=get(s,n),a=d.indexOf(":="),head=d.slice(d.indexOf(n)+n.length,a).trim();put("header:"+n,flat(head)===flat(c.header));put("query:"+n,m.includes("#print axioms "+c.name));if(c.kind==="definition"){put("body:"+n,flat(d.slice(a+2))===flat(c.body));put("fullbody:"+n,flat(f).includes(flat(c.body)));}else{put("fulltype:"+n,flat(f).includes(flat(c.header)));put("fullapply:"+n,flat(f).includes(flat(c.name+" "+c.arguments)));}}
for(const k of["source","full","imported"])put("3queries:"+k,(I.files[k].body.match(/^#print axioms /gm)||[]).length===3);
put("no_escapes",!/^axiom /m.test(s)&&!/\b(sorry|admit|native_decide)\b/.test(s));
put("no_current_carry",!get(s,"c_one_zero_seventh_transfer").includes("carry qCurrent"));
put("same_original_reflection",s.includes("adR.2.2.2.1")&&s.includes("adP.2.2.2.1"));
const fixtures=[];
for(let x=9;x<=14;x++)for(let B=0;B<2;B++)for(let J=0;J<2;J++){if(Math.floor((x+B)/10)!==1)continue;const y=x%10+(x+B)%10;if(Math.floor((y+J)/10)!==0)continue;const z=(y+1)%10+(y+J)%10,rLow=Math.floor(x/10),pLow=Math.floor((y+1)/10);const row=[x,y,z,rLow,pLow,B,J];const table=(x===9&&y===9&&z===9&&rLow===0&&pLow===1&&B===1&&J===0)||(x>=10&&x<=13&&y===2*(x-10)+B&&z===1+4*(x-10)+2*B+J&&rLow===1&&pLow===0)||(x===14&&B===0&&y===8&&z===17+J&&rLow===1&&pLow===0)||(x===14&&B===1&&J===0&&y===9&&z===9&&rLow===1&&pLow===1);put("scalar:"+row.join(","),table);const nine=(x===9&&y===9&&rLow===0&&pLow===1&&B===1&&J===0)||(x===12&&y===4&&rLow===1&&pLow===0&&B===0&&J===0)||(x===14&&y===9&&rLow===1&&pLow===1&&B===1&&J===0);put("nine:"+row.join(","),(z===9)===nine);fixtures.push(row);}
put("20localcases",fixtures.length===20);return{schema:"p196-root-c1a0-scalar-peer-v1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,fixtures,native:0,actual_attainability_claim:false};};