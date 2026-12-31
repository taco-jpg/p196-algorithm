(function check109559(I,H){
 const rows=[],ok=(id,v,d=null)=>rows.push({id,passed:!!v,detail:d}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),pinids=p=>({git_blob:p.git_blob||p.blob,sha256:p.sha256,bytes:p.bytes});
 for(const[k,v]of Object.entries(I))if(v&&typeof v.body==="string"&&v.pin)ok("identity:"+k,eq(H.pin(v.body),v.pin));
 const S=I.source.body,F=I.full.body,A=I.imported.body,C=JSON.parse(I.contracts.body),P=JSON.parse(I.plan.body),U=JSON.parse(I.original_authority_union.body),B=JSON.parse(I.core_plan.body);
 const decl=(src,n)=>{const re=new RegExp("^(?:private\\s+|protected\\s+)?(?:def|theorem)\\s+"+n+"\\b","m"),i=src.search(re);if(i<0)throw Error(n);const tail=src.slice(i),j=tail.slice(1).search(/\n(?:private\s+|protected\s+)?(?:def|theorem|macro|end|#print)\b/);return (j<0?tail:tail.slice(0,j+1)).trim();};
 for(const sp of I.suppliers){ok("whole-source:"+sp.module,eq(H.pin(sp.body),sp.pin));const r=P.providers[sp.module]||P.pending_providers.find(x=>x.module===sp.module);ok("supplier-selected-pin:"+sp.module,!!r&&eq(pinids(r.source),sp.pin));}
 for(const a of I.apis){const s=I.suppliers.find(x=>x.module===a.module).body;ok("whole-api:"+a.module+"."+a.name,s.includes(a.declaration)&&eq(H.pin(a.declaration),a.declaration_pin));}
 const target=P.targets[0];ok("target-module",target.module===C.module);for(const [k,v]of [["source",I.source],["audit",I.full],["imported_audit",I.imported],["contracts",I.contracts]])ok("target-pin:"+k,eq(target[k],v.pin));
 ok("two-complete-publics",C.public_theorems.length===2);for(const t of C.public_theorems){const n=t.name.split(".").at(-1),d=decl(S,n),type=d.slice(("theorem "+n).length,d.indexOf(" := by")).trim();ok("source-literal-type:"+n,norm(type)===norm(t.type));ok("full-literal-type:"+n,F.includes("example\n    "+t.type+" := by"));ok("full-exact-arguments:"+n,F.includes("exact "+t.name+" "+t.arguments.join(" ")));}
 for(const [stage,s]of [["source",S],["full",F],["imported",A]])ok("query-order:"+stage,eq(Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),C.public_theorems.map(x=>x.name)));
 ok("query-contract",eq(target.query_contract,[2,0,2,2])&&eq(C.query_contract,[2,0,2,2]));
 ok("no-proof-hole",!/\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\bby_contra\b/.test(S));
 for(const [m,r]of Object.entries(U.providers))ok("literal147-provider:"+m,eq(P.providers[m],r));
 for(const [m,r]of Object.entries(B.providers))ok("literal-old124:"+m,eq(P.providers[m],r));
 ok("one-pending-c518",P.pending_providers.length===1&&P.pending_providers[0].source.git_blob===I.suppliers.find(s=>s.module.endsWith("BFourteenNineTwoObstruction")).pin.git_blob&&P.pending_providers[0].object===null);
 const all={...P.providers,...Object.fromEntries(P.pending_providers.map(x=>[x.module,x])),...Object.fromEntries(P.targets.map(x=>[x.module,x]))};
 for(const [m,r]of Object.entries(all)){ok("graph-row:"+m,eq(P.graph[m],r.imports));for(const dep of r.imports)ok("import-present:"+m+"->"+dep,dep==="Lean"||dep==="Std"||!!all[dep]);}
 const seen=new Set(),active=new Set(),order=[];function walk(m){if(seen.has(m))return;if(active.has(m))throw Error("cycle");active.add(m);for(const x of P.graph[m])if(x.startsWith("P196."))walk(x);active.delete(m);seen.add(m);order.push(m);}walk(target.module);
 ok("minimal149-nodes",seen.size===149&&Object.keys(all).length===149&&P.node_count===149&&eq(P.topological_order,order));
 const ec=Object.values(P.graph).reduce((n,a)=>n+a.filter(x=>x.startsWith("P196.")).length,0);ok("225-project-edges",ec===225&&P.project_import_edges===225);
 ok("direct2125-only-composition",decl(S,"actual_five_four_twelve_impossible").includes("actual_five_four_twelve_nongrowing_previous")&&decl(S,"actual_five_four_twelve_impossible").includes("Actual196FiveFamilyFinalFReuse.actual_two_twelve_five_impossible\n    (t-1) n e room canE headE"));
 ok("exceptional-head10-retained",S.includes("have q0 : q 0=9")&&S.includes("have low1 : carry q 1=0")&&S.includes("next_column_overflow_outer q K"));
 ok("width6-reflection",S.includes("by_cases boundary : n=6")&&S.includes("show n-1-0=5 by omega"));
 ok("same-source-clock",S.includes("(t-1) K e (by omega) canE headE"));ok("same-output-map",S.includes("nextColumns q K 5=columnSum d n 5 := mapsE 5"));
 ok("neutral-nine-old-api",S.includes("reuse109559Ten[ng_zero_zero_nine_bit]")&&S.includes("(q 1) (carry q 2) (carry q (K-2)) 1"));
 const ngLayers=[ [{q:[],low:0,far:0}] ];for(const y of [10,9,5]){const out=[];for(const r of ngLayers.at(-1))for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){if(Math.floor((x+b)/10)!==r.far)continue;if((x+r.low)%10+(x+b)%10!==y)continue;out.push({q:[...r.q,x],low:Math.floor((x+r.low)/10),far:b});}ngLayers.push(out);}
 ok("new-NG-three-cell",ngLayers.at(-1).length===1&&eq(ngLayers.at(-1)[0],{q:[5,4,12],low:1,far:1}));
 const start=[];for(let x=0;x<=18;x++)for(let low=0;low<=1;low++)for(let far=0;far<=1;far++)if(10+10*low===x+1&&Math.floor((x+far)/10)===1)start.push({q:[x],low,far,lows:[low],fars:[far]});
 const gLayers=[start];for(const y of [9,5,5,9]){const out=[];for(const r of gLayers.at(-1))for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){if(Math.floor((x+b)/10)!==r.far)continue;if((x+r.low)%10+(r.q.at(-1)+r.far)%10!==y)continue;const lo=Math.floor((x+r.low)/10);out.push({q:[...r.q,x],low:lo,far:b,lows:[...r.lows,lo],fars:[...r.fars,b]});}gLayers.push(out);}
 ok("new-G-five-cell",gLayers.at(-1).length===1&&eq(gLayers.at(-1)[0],{q:[9,9,15,9,9],low:1,far:0,lows:[0,0,1,1,1],fars:[1,1,0,0,0]}));
 const sixth=[];for(const r of gLayers.at(-1))for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)if(Math.floor((x+b)/10)===r.far)sixth.push({source_sixth:x,reverse_sixth:b,output:(x+r.low)%10+(r.q.at(-1)+r.far)%10});
 ok("new-sixth-lower",sixth.length===19&&sixth.every(x=>9<=x.output));ok("wrapped-nine-retained",sixth.some(x=>x.source_sixth===9&&x.reverse_sixth===0&&x.output===9));
 ok("no-native-custody-action",I.native===0&&I.object_acquisitions===0&&I.provider_replays===0);
 return {schema:"p196-ten-nine-five-five-nine-sixth-author-check-v1",status:rows.some(x=>!x.passed)?"CHECK_FAILURE":"PASS_SOURCE_STATIC_AND_NEW_LOCAL_CELLS_NATIVE_NOT_RUN",checks:rows,passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,new_local_cells:{ng_layers:ngLayers,growing_layers:gLayers,sixth},qualifications:["The finite local profiles are not actual-occurrence witnesses.","No old graph, provider proof, native certificate or saved orbit was reevaluated.","Historical original authority and raw-log custody gaps are inherited literally."]};
})