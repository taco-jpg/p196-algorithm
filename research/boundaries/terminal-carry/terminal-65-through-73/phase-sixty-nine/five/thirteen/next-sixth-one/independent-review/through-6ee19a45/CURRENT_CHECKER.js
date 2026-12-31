function reviewNextSixthCurrent(I,H){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass});
 const G=new Map(I.graph.current_graph.nodes.map(n=>[n.module,n])),A=new Map(I.registry.map(n=>[n.module,n])),S=new Map(I.selection.subjects.map(n=>[n.module,n]));
 const seen=new Set(),active=new Set(),nodes=[],missing=[],cycles=[];
 function visit(m){if(seen.has(m))return;if(active.has(m)){cycles.push(m);return;}const n=G.get(m);if(!n){missing.push(m);return;}active.add(m);for(const d of n.imports)if(d.startsWith("P196."))visit(d);active.delete(m);seen.add(m);nodes.push(n);}
 for(const s of I.index.subjects)visit(s.module);
 ck("complete",missing.length===0);ck("acyclic",cycles.length===0);
 let edges=0;const counts={},rebindings=[],old=new Map(I.api.current_boundary.nodes.map(n=>[n.module,n]));
 for(const n of nodes){const r=A.get(n.module)||S.get(n.module);counts[n.status]=(counts[n.status]||0)+1;edges+=n.imports.filter(x=>x.startsWith("P196.")).length;ck("binding "+n.module,r?pin(n.source,r.source)&&same(n.imports,r.imports):n.status.includes("DEFERRED"));if(old.has(n.module)&&!pin(old.get(n.module).source,n.source))rebindings.push({module:n.module,historical:old.get(n.module).source,current:n.source,status:n.status});}
 for(const s of I.index.subjects){ck("own unaccepted "+s.module,!A.has(s.module));ck("own deferred "+s.module,!S.has(s.module));ck("own identity "+s.module,pin(G.get(s.module)?.source,s.source));}
 const diag={return_five:{inputs:0,valid:[],bad:[]},five:{inputs:0,bad:[]},nine:{inputs:0,bad:[]},one:{inputs:0,bad:[]},late:{inputs:0,bad:[]}};
 for(let s=0;s<10;s++)for(let t=0;t<13;t++)for(let k=0;k<2;k++)for(let l=0;l<2;l++){const d=diag.return_five;d.inputs++;if(Math.floor((t+l)/10)===1&&t===s%10+2+Math.floor((s+k)/10)&&5===t%10+(t+l)%10){d.valid.push([s,t,k,l]);if(!(s===9&&t===12&&k===1&&l===1))d.bad.push([s,t,k,l]);}}
 for(let k=0;k<2;k++)for(let l=0;l<2;l++){const first=n=>(n+1)%10+(10+Math.floor((n+k)/10))%10;
 for(const n of [5,9,1]){const w=first(n),z=w%10+(w+l)%10,d=diag[n===5?"five":n===9?"nine":"one"];d.inputs++;const fail=n===5?([0,4,5,13].includes(z)&&!(w===6&&l===1&&z===13)):n===9?(Math.floor((9+k)/10)===0&&[4,13].includes(z)):([4,13].includes(z)&&!(w===2&&l===0&&z===4));if(fail)d.bad.push([k,l,w,z]);}}
 for(let s=0;s<19;s++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){const r=diag.late;r.inputs++;const t=s%10+(9+Math.floor((s+a)/10))%10,n=(t+1)%10+(t+b)%10,v=n%10+(5+Math.floor((n+c)/10))%10;if(Math.floor((s+a)/10)===1&&Math.floor((t+b)/10)===1&&Math.floor((v+d)/10)===1)r.bad.push([s,a,b,c,d,t,n,v]);}
 for(const [n,d]of Object.entries(diag))ck("arithmetic "+n,d.bad.length===0);
 return {schema:"P196_NEXT_SIXTH_CURRENT_OVERLAY_V1",status:"SOURCE_ONLY_UNCOMPILED",check_count:checks.length,findings:checks.filter(c=>!c.pass),checks,modules:nodes.length,project_edges:edges,counts,missing,cycles,rebindings,nodes,diagnostics:diag,source_invocations:0};
}