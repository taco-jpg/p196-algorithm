function rootIndependentMixedFiniteReview(inp) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,details){checks.push({id,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Object.assign(new Error(id),{checks});}
 const {data,prior,graph,files,index,api,H,leftRows,terminalDomains}=inp;
 const idx=new Map(index.files.map(f=>[f.module,f])),modules=new Map(files.map(f=>[f.module,f]));
 const namespace="W20ScalarT240.Terminal22PersistentTwoColumnFourCut",declarations=[],declarationMap=new Map();
 function parseDecls(text,module){const starts=[...text.matchAll(/^(def|theorem)\s+([A-Za-z0-9_]+)\b/gm)];return starts.map((m,i)=>{
  let chunk=text.slice(m.index,starts[i+1]?.index??text.length).split(/^#print axioms /m)[0].split(/^end /m)[0].trimEnd();
  const j=chunk.indexOf(":=");if(j<0)throw Error("declaration delimiter");return{module,name:m[2],kind:m[1],full:chunk,type:chunk.slice(0,j).trimEnd(),body:chunk.slice(j+2).trim()};});}
 function parseTree(body){const ts=body.match(/\.empty|\.node|[\(\)\[\],]|\d+/g)||[];let p=0;
  function row(){if(ts[p++]!=="[")throw Error("row");const q=[];while(ts[p]!=="]"){q.push(Number(ts[p++]));if(ts[p]===",")p++;else if(ts[p]!=="]")throw Error("row separator");}p++;return q;}
  function go(){if(ts[p]===".empty"){p++;return[];}if(ts[p++]!=="("||ts[p++]!==".node")throw Error("node");const a=go(),q=row(),b=go();if(ts[p++]!==")")throw Error("node close");return[...a,q,...b];}
  const rows=go();if(p!==ts.length)throw Error("tree tail");return rows;}
 let prints=0,bytes=0;
 for(const f of files){const pin=H.pin(f.text),record=idx.get(f.module);check("source:"+f.module,eq(pin,record.pin));bytes+=pin.bytes;
  const imports=[...f.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);check("imports:"+f.module,eq(imports,record.imports));
  check("namespace:"+f.module,f.text.includes("namespace "+namespace+"\n")&&f.text.endsWith("end "+namespace+"\n"));
  check("forbidden:"+f.module,!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(f.text)&&!f.text.includes("skipKernel"));
  for(const dep of imports)if(modules.has(dep))check("order:"+f.module+":"+dep,index.build_order.indexOf(dep)<index.build_order.indexOf(f.module));
  const ds=parseDecls(f.text,f.module);declarations.push(...ds);for(const d of ds){check("unique:"+d.name,!declarationMap.has(d.name));declarationMap.set(d.name,d);}
  const pp=[...f.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);prints+=pp.length;
  check("print-local:"+f.module,pp.every(n=>ds.some(d=>d.name===n&&d.kind==="theorem")));
  check("every-theorem-print:"+f.module,eq(pp,ds.filter(d=>d.kind==="theorem").map(d=>d.name)));
 }
 check("source-count",files.length===145);check("source-bytes",bytes===1138209);check("prints",prints===663);check("declarations",declarations.length===1441);
 const selectedNames=new Set(["oneGuard","seed","base","seed_pair_cover","scalar_extension_cover","seed_tail_nonscalar","exceptional_width13_step","emptyOne53","emptyTwo53"]);
 for(let s=22;s<=53;s++)for(const n of["aTree","aAt","priorTree","priorAt","oneTree","oneAt","twoTree","twoAt"])selectedNames.add(n+s);
 for(let s=22;s<=52;s++)for(const n of["oneStep","twoStep"])selectedNames.add(n+s);
 check("API-count",api.records.length===327&&selectedNames.size===327);const fullAPI=[];
 for(const r of api.records){const n=r.qualifiedName.slice(namespace.length+1),d=declarationMap.get(n);
  check("API-name:"+n,selectedNames.delete(n)&&r.qualifiedName===namespace+"."+n&&!!d&&d.module===r.module);
  check("API-source:"+n,eq(r.source,idx.get(d.module).pin));
  for(const k of["full","type","body"]){check("API-text:"+n+":"+k,r.declaration[k]===d[k]);check("API-pin:"+n+":"+k,eq(r.declaration[k+"_pin"],H.pin(d[k])));}
  fullAPI.push({...d,source:idx.get(d.module).pin,full_pin:H.pin(d.full),type_pin:H.pin(d.type),body_pin:H.pin(d.body)});
 }
 check("API-complete",selectedNames.size===0);
 const oldLevels=new Map(graph.source_stages.map(l=>[l.phase,l])),oneLevels=new Map(data.one_levels.map(l=>[l.phase,l])),twoLevels=new Map(data.two_levels.map(l=>[l.phase,l]));
 const priorRows=new Map(),oneRows=new Map(),twoRows=new Map(),phaseCounts=[],key=q=>q.join(",");
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;};
 for(let s=22;s<=53;s++){const expectedDepth=13-(Math.floor((s+3)/4)-6);
  for(const[kind,levels]of[["one",oneLevels],["two",twoLevels]]){const L=levels.get(s),rows=L.nodes.map(n=>n.row);check("phase-present:"+kind+s,L.phase===s);
   for(let i=0;i<rows.length;i++){const q=rows[i],n=L.nodes[i],extra=kind==="one"?[n.extra]:[n.first_extra,n.second_extra];
    check("row-shape:"+kind+s+":"+i,q.length===expectedDepth+(kind==="two"?1:0)&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
    check("row-old-prefix:"+kind+s+":"+i,eq(q,oldLevels.get(s).states[n.old_index].concat(extra)));}
   const literal=parseTree(declarationMap.get((kind==="one"?"aTree":"twoTree")+s).body);
   check("tree-members:"+kind+s,eq(literal,rows.slice().sort(cmp)));check("tree-distinct:"+kind+s,new Set(literal.map(key)).size===literal.length);
   (kind==="one"?oneRows:twoRows).set(s,new Set(literal.map(key)));}
  const pr=prior.flatMap(d=>(d.levels.find(l=>l.phase===s)?.nodes||[]).map(n=>n.row));priorRows.set(s,new Set(pr.map(key)));
  check("prior-tree-reference:"+s,declarationMap.get("priorTree"+s).body===(s<=45?"Terminal22TenOneFiveEighteenColumn.fTree"+s:".leaf .empty"));
  check("one-tree-reference:"+s,declarationMap.get("oneTree"+s).body===".join priorTree"+s+" (.leaf aTree"+s+")");
  phaseCounts.push({phase:s,new_one:oneRows.get(s).size,new_two:twoRows.get(s).size,prior_one:priorRows.get(s).size});}
 check("one-total",phaseCounts.reduce((a,r)=>a+r.new_one,0)===12536);check("two-total",phaseCounts.reduce((a,r)=>a+r.new_two,0)===842);check("prior-total",phaseCounts.reduce((a,r)=>a+r.prior_one,0)===26048);
 let oneParts=0,twoParts=0;
 for(let s=22;s<=52;s++)for(const kind of["one","two"]){const parts=declarations.filter(d=>new RegExp("^"+kind+"Rows"+s+"_\\d{3}$").test(d.name)).sort((a,b)=>a.name.localeCompare(b.name)),rows=[];
  for(const d of parts){const q=JSON.parse(d.body);check("part-size:"+d.name,q.length>0&&q.length<=32);rows.push(...q);const theorem=declarationMap.get(d.name.replace("Rows","Part"));
   const claim=kind==="one"?"forestStepClaim "+s+" "+d.name+" oneTree"+(s+1)+" (oneGuard "+(s+1)+")":"projectedTreeStepClaim "+s+" "+d.name+" oneTree"+(s+1)+" twoTree"+(s+1)+" (oneGuard "+(s+1)+")";
   check("part-proposition:"+d.name,theorem.type.replace(/\s+/g," ")==="theorem "+theorem.name+" : "+claim);
   check("part-proof:"+d.name,theorem.body==="by\n  unfold "+(kind==="one"?"forestStepClaim":"projectedTreeStepClaim")+"\n  decide +kernel");}
  if(kind==="one")oneParts+=parts.length;else twoParts+=parts.length;
  check("all-partition-rows:"+kind+s,eq(rows,(kind==="one"?oneLevels:twoLevels).get(s).nodes.map(n=>n.row).sort(cmp)));
  const st=declarationMap.get(kind+"Step"+s),claim=kind==="one"?"forestStepClaim "+s+" oneAt"+s+" oneTree"+(s+1)+" (oneGuard "+(s+1)+")":"projectedTreeStepClaim "+s+" twoAt"+s+" oneTree"+(s+1)+" twoTree"+(s+1)+" (oneGuard "+(s+1)+")";
  check("combined-proposition:"+kind+s,st.type.replace(/\s+/g," ")==="theorem "+st.name+" : "+claim);
  if(kind==="one"&&s<=44)check("reuse-prior-proof:"+s,st.body.includes("extend_right "+s+" Terminal22TenOneFiveEighteenColumn.fAt"+s)&&st.body.includes("Terminal22TenOneFiveEighteenColumn.step"+s));}
 check("part-counts",oneParts===406&&twoParts===34);
 const norm=(q,c)=>{const digits=[];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};};
 const lr=t=>leftRows[t%8],cut=t=>Math.floor((t+3)/4),adv=t=>t%4===0?1:0;
 const lowPort=(t,j)=>norm(lr(t).slice(0,j%20),norm(lr(t).concat(lr(t)),0).carry).carry;
 const highPort=(t,j)=>norm(lr(t).slice(j%20).reverse(),norm(lr(t).slice().reverse().concat(lr(t).slice().reverse()),0).carry).carry;
 const highDigit=(t,j)=>(lr(t)[j%20]+highPort(t,j+1))%10;
 function raw(s,q,c){const l=norm(q,lowPort(s,cut(s))).digits,h=norm(q.slice().reverse(),c).digits.reverse();return l.map((x,i)=>x+(s%2===1?h[i]:i===0?highDigit(s,cut(s)+19):h[i-1]));}
 function edge(s,q,c,r,z){return s<240&&q.length>0&&q.every(x=>x<=18)&&z.every(x=>x<=18)&&c<=1&&norm(q.slice().reverse(),c).carry===highPort(s,cut(s))&&(adv(s)!==1||r[0]===lr((s+1)%240)[cut(s)%20]);}
 function headDomain(s){return s%80===25?[6,8]:s%80===26?[12,17]:s%80===27?[9,14]:s%80===45?[4,9]:[lr(s)[cut(s)%20]];}
 const terminalSets=new Map(Object.entries(terminalDomains).map(([s,qs])=>[Number(s),new Set(qs.map(key))]));
 const pairs=new Set(["10,2","10,4","10,5","10,6","10,7","14,10","14,11","14,12","14,14","14,15"]);
 function oldGuard(s,q){if(!headDomain(s).includes(q[0]??0))return false;
  if(s===27&&!eq(q.slice(0,7),[14,13,6,4,6,5,2]))return false;if(s===36&&(q[4]??0)!==13)return false;
  if(s===45&&(!terminalSets.get(45).has(key(q.slice(0,4)))||eq(q.slice(0,4),[4,5,10,9])))return false;
  if(s>=45&&s<=53&&!terminalSets.get(s).has(key(q.slice(0,s<=48?4:s<=52?3:2))))return false;
  if(s===53&&!pairs.has([q[1]??0,q[2]??0].join(",")))return false;return true;}
 const hasOne=(s,q)=>oneRows.get(s).has(key(q))||priorRows.get(s).has(key(q));
 const transitions=[],counts={one_choices:0,two_choices:0,edge_rejected:0,guard_rejected:0,one_targets:0,two_targets:0,recorded_edges:0,absent_edges:0};
 for(const[kind,levels]of[["one",oneLevels],["two",twoLevels]])for(let s=22;s<=52;s++){
  const L=levels.get(s),emap=new Map(L.edges.map(e=>[e.source+":"+e.eta,e]));check("distinct-edge-records:"+kind+s,emap.size===L.edges.length);
  for(let i=0;i<L.nodes.length;i++)for(let c=0;c<2;c++){
   counts[kind+"_choices"]++;const q=L.nodes[i].row,r=raw(s,q,c),z=r.slice(adv(s)),small=kind==="one"?z:z.slice(0,-1),okEdge=edge(s,q,c,r,z),okGuard=oldGuard(s+1,small.slice(0,-1)),hitOne=hasOne(s+1,small),hitTwo=kind==="two"&&twoRows.get(s+1).has(key(z)),e=emap.get(i+":"+c);
   check("physical-closure:"+kind+s+":"+i+":"+c,!okEdge||!okGuard||hitOne||hitTwo);
   if(!okEdge)counts.edge_rejected++;else if(!okGuard)counts.guard_rejected++;else if(hitOne)counts.one_targets++;else if(hitTwo)counts.two_targets++;
   if(e){counts.recorded_edges++;check("record-phase:"+kind+s+":"+i+":"+c,e.phase===s+1);let target;
    if(e.kind==="prior_one")target=oldLevels.get(e.phase).states[e.old_index].concat([e.extra]);else target=(e.kind==="new_one"?oneLevels:twoLevels).get(e.phase).nodes[e.target].row;
    check("record-actual-target:"+kind+s+":"+i+":"+c,eq(target,e.kind==="new_two"?z:small));
    const suffix=q.slice(oldLevels.get(s).states[L.nodes[i].old_index].length);
    check("record-same-carry:"+kind+s+":"+i+":"+c,e.old_carry===norm(suffix.slice().reverse(),c).carry);
    if(kind==="two")check("record-inner-carry:"+s+":"+i+":"+c,e.inner_carry===Math.floor((q[q.length-1]+c)/10));
   }else{counts.absent_edges++;check("absent-not-premise:"+kind+s+":"+i+":"+c,!okEdge||!okGuard);}
   transitions.push({kind,phase:s,source:i,carry:c,edge:okEdge,guard:okGuard,one:hitOne,two:hitTwo,recorded:!!e});
  }}
 check("choice-total",counts.one_choices+counts.two_choices===26756);check("record-total",counts.recorded_edges===21892);check("absent-total",counts.absent_edges===4864);
 const seeds=data.seeds.map(x=>x.row),bases=[0,80,160],scalar=t=>[8,16,14,10,2,4][t%6];
 check("four-seed-literal",eq(JSON.parse(declarationMap.get("seed").body.match(/^\((\[[\s\S]*\]) : List \(List Nat\)\)\.getD i.val \[\]$/)[1]),seeds));
 check("base-literal",declarationMap.get("base").body==="([0,80,160] : List Nat).getD j.val 0");
 check("one-guard-alias",declarationMap.get("oneGuard").body==="Terminal22TenOneEightEighteenNextColumn.extendedGuard s q");
 for(let i=0;i<4;i++){for(let x=0;x<19;x++)for(let y=0;y<19;y++)check("seed-pair:"+i+":"+x+":"+y,hasOne(22,seeds[i].concat([x]))||twoRows.get(22).has(key(seeds[i].concat([x,y]))));
  for(let j=0;j<3;j++){check("seed-scalar-cover:"+i+":"+j,hasOne(22,seeds[i].concat([scalar(bases[j]+22)]))||(i===0&&j===1));check("seed-tail:"+i+":"+j,seeds[i][11]!==scalar(bases[j]+22));}}
 for(let c=0;c<2;c++)check("exceptional-short-width:"+c,raw(22,seeds[0].concat([8]),c)[12]===10);
 check("empty53",oneRows.get(53).size===0&&priorRows.get(53).size===0&&twoRows.get(53).size===0);
 check("empty-source-proofs",declarationMap.get("emptyOne53").body==="by\n  rfl"&&declarationMap.get("emptyTwo53").body==="by\n  rfl");
 return{schema:"P196.root-mixed145-independent-source-math-api-review.v1",status:"SOURCE_MATH_API_PEER_CLOSED_NOT_INVOKED",counts:{checks:checks.length,sources:files.length,source_bytes:bytes,declarations:declarations.length,full_APIs:fullAPI.length,prints,one_parts:oneParts,two_parts:twoParts,...counts},checks,full_API:fullAPI,phase_counts:phaseCounts,transitions,qualification:"No feasibility search, native compiler or prior proof replay. Exact saved source bytes reconstructed, parsed and independently compared. All26756 new carry slots evaluated from the actual Spec/partialEdgeB/guard definitions; absent graph edges never enter a proof premise. Existing forest proofs are reused, not re-established. Kernel acceptance pending."};
}