function auditProofAssembly(ownApi,calledApi,literals,bindings,readLiteral) {
 const checks=[],failures=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.trim().replace(/\s+/g," ");
 const rec=new Map(ownApi.records.map(r=>[r.name,r]));
 function check(id,pass,detail){const x={id,pass:!!pass};if(!pass)x.detail=detail;checks.push(x);if(!pass)failures.push(x);}
 const windowNames=[],stepNames=[];
 for(const kind of ["dead","live"])for(const p of bindings.initial.parts[kind]){
   const name=p.name+"Window",r=rec.get(name),dst=kind==="dead"?"deadForest57":"fullForest57";
   windowNames.push(name);
   check(name+".type",!!r&&norm(r.type)===`theorem ${name} : windowClaim6 ${p.name} ${dst}`);
   check(name+".kernel_proof",r&&norm(r.body)==="by unfold windowClaim6 decide +kernel");
 }
 for(const p of bindings.step_parts){
   const r=rec.get(p.theorem);stepNames.push(p.theorem);
   check(p.theorem+".type",!!r&&norm(r.type)===`theorem ${p.theorem} : forestStepClaim ${p.phase} ${p.source_part} ${p.destination} (LatePrefixTransport.headGuard ${p.phase+1})`);
   check(p.theorem+".kernel_proof",r&&norm(r.body)==="by unfold forestStepClaim decide +kernel");
 }
 check("parts.window67",windowNames.length===67);
 check("parts.step166",stepNames.length===166);
 function parseAppendBody(body,s,dst){
   const ts=body.match(/[A-Za-z_][A-Za-z0-9_.]*|[0-9]+|[()]/g)??[];let pos=0;const used=[];
   function need(t){if(ts[pos++]!==t)throw Error("expected "+t);}
   function expr(){
     if(ts[pos]==="("){pos++;const a=expr();need(")");return a;}
     const t=ts[pos++];
     if(t==="PrefixTreeForest.append_sources"){
       need(String(s));need("_");need("_");need(dst);need("(");need("LatePrefixTransport.headGuard");need(String(s+1));need(")");
       return["join",expr(),expr()];
     }
     const p=bindings.step_parts.find(p=>p.theorem===t);if(!p||p.phase!==s||p.destination!==dst)throw Error("invalid aggregate certificate "+t);
     used.push(t);return literals[p.source_part+"Forest"].shape;
   }
   const shape=expr();if(pos!==ts.length)throw Error("aggregate leftover");return{shape,used};
 }
 for(let s=57;s<=72;s++){
   for(const [label,kind,dst] of [["Dead","dead","deadForest"+(s+1)],["Extra","extra","fullForest"+(s+1)]]){
     const name="step"+label+s,r=rec.get(name);
     check(name+".type",norm(r.type)===`theorem ${name} : forestStepClaim ${s} ${kind}At${s} ${dst} (LatePrefixTransport.headGuard ${s+1})`);
     const fs=literals[kind+"Forest"+s];
     if(fs.rows.length===0)check(name+".empty_proof",norm(r.body)==="by unfold forestStepClaim intro c rfl");
     else{try{const a=parseAppendBody(r.body,s,dst);check(name+".exact_join_shape",eq(a.shape,fs.shape));check(name+".each_part_once",eq(a.used,bindings.step_parts.filter(p=>p.phase===s&&p.source_part.startsWith(kind)).map(p=>p.theorem)));}catch(e){check(name+".aggregate_parse",false,String(e));}}
   }
   const r=rec.get("stepFull"+s);
   check("stepFull"+s+".type",norm(r.type)===`theorem stepFull${s} : forestStepClaim ${s} fullAt${s} fullForest${s+1} (LatePrefixTransport.headGuard ${s+1})`);
   check("stepFull"+s+".preserved_destination_extension",norm(r.body)===`by exact PrefixTreeForest.append_sources ${s} deadAt${s} extraAt${s} fullForest${s+1} (LatePrefixTransport.headGuard ${s+1}) (PrefixTreeForest.extend_right ${s} deadAt${s} deadForest${s+1} extraForest${s+1} (LatePrefixTransport.headGuard ${s+1}) stepDead${s}) stepExtra${s}`);
 }
 function parseWindow(body,dst){
   const ts=body.match(/[A-Za-z_][A-Za-z0-9_.]*|[0-9]+|[()]/g)??[];let pos=0;const used=[];
   function need(t){if(ts[pos++]!==t)throw Error("window expected "+t);}
   function expr(){
     if(ts[pos]==="("){pos++;const a=expr();need(")");return a;}
     const t=ts[pos++];
     if(t==="Terminal22Selected16Remaining7Depth6FiniteSupport.window_append_sources"){need("_");need("_");const d=ts[pos++];if(d!=="_"&&d!==dst)throw Error("window destination mismatch");return expr().concat(expr());}
     const r=rec.get(t),m=r?.type.match(/windowClaim6\s+(\w+)\s+(\w+)/);if(!m||m[2]!==dst)throw Error("window leaf "+t);used.push(t);return literals[m[1]];
   }
   const rows=expr();if(pos!==ts.length)throw Error("window leftover");return{rows,used};
 }
 for(const [name,dst,literal,kind] of [["windowDead","deadForest57","dead53","dead"],["windowLive","fullForest57","surviving53","live"]]){
   const r=rec.get(name);check(name+".type",norm(r.type)===`theorem ${name} : windowClaim6 ${literal} ${dst}`);
   try{const a=parseWindow(r.body,dst);check(name+".source_partition",eq(a.rows,literals[literal]));check(name+".each_part_once",eq(a.used,bindings.initial.parts[kind].map(p=>p.name+"Window")));}catch(e){check(name+".parse",false,String(e));}
 }
 for(const kind of ["dead","full"]){
   const map=rec.get(kind+"Forests"),next=rec.get(kind+"NextSteps"),cert=rec.get(kind+"Certificate");
   const cases=[...map.full.matchAll(/^\s+\|\s+(\d+) => (\w+)$/gm)].map(m=>[Number(m[1]),m[2]]);
   check(kind+".phase_map",eq(cases,Array.from({length:17},(_,i)=>[i+57,kind+"Forest"+(i+57)]))&&map.full.endsWith("| _ => .leaf .empty"));
   check(kind+".all_next_steps",eq([...next.body.matchAll(/· exact (\w+)/g)].map(m=>m[1]),Array.from({length:16},(_,i)=>"step"+(kind==="dead"?"Dead":"Full")+(i+57))));
   check(kind+".bounded_range",next.type.includes("57 ≤ s → s ≤ 72")&&next.body.includes("by omega")&&[...next.body.matchAll(/s = (\d+)/g)].map(m=>Number(m[1])).join(",")===Array.from({length:16},(_,i)=>i+57).join(","));
   const expected=`def ${kind}Certificate : Certificate6 ${kind==="dead"?"dead53":"srcs53"} where forests := ${kind}Forests firstWindow := ${kind==="dead"?"windowDead":"windowFull"} nextSteps := ${kind}NextSteps`;
   check(kind+".certificate_fields",norm(cert.full)===expected);
 }
 const lex=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;};
 const trees=ownApi.records.filter(r=>r.kind==="def"&&r.type.endsWith(": PrefixTree "));
 for(const r of trees){const rows=literals[r.name].rows;check(r.name+".ordered_bounded_literal_tree",rows.length<=16&&rows.every(q=>q.length===rows[0].length&&q.every(v=>Number.isInteger(v)&&v>=0&&v<=18))&&rows.every((q,i)=>i===0||lex(rows[i-1],q)<0));}
 check("trees.count167",trees.length===167);
 const old=readLiteral(calledApi.records.filter(r=>r.source.git_blob==="93a2c7bead9ab1750cedfd781c070fc16ca97a7c"));
 const oldSeven=old.read("surviving53"),extensions=oldSeven.flatMap(q=>Array.from({length:19},(_,n)=>q.concat([n])));
 check("canonical.rfl_source6_order",eq(literals.srcs53,extensions));
 const extensionDef=calledApi.records.find(r=>r.name==="extensions6");
 check("canonical.exact_extension_definition",norm(extensionDef.body)==="srcs.flatMap fun q => (List.range 19).map fun x => q ++ [x]",norm(extensionDef.body));
 const remaining=ownApi.records.filter(r=>r.kind==="theorem"&&!windowNames.includes(r.name)&&!stepNames.includes(r.name)&&!/^step(?:Dead|Extra|Full)\d+$/.test(r.name));
 return{schema:"p196-depth6-concrete-independent-proof-assembly-comparison-v1",counts:{checks:checks.length,failures:failures.length,window_parts:windowNames.length,step_parts:stepNames.length,aggregate_phases:16,private_trees:trees.length,remaining_manual_theorems:remaining.length},checks,failures,manual_declarations:remaining.map(r=>({name:r.name,source:r.source,full_pin:r.full_pin})),qualification:"Literal and proof-assembly comparison only; no Lean decision procedure or physical predicate is executed."};
}
