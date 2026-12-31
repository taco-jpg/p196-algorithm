"use strict";
function run(input,origin,snapshot,H) {
  const checks=[],failures=[];
  function check(label,ok,detail=null){const row={label,ok:!!ok};if(detail!==null)row.detail=detail;checks.push(row);if(!ok)failures.push(row);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const source=input.source,audit=input.audit,plan=JSON.parse(input.plan_text);
  const srcs=snapshot.provider_sources,targets=plan.targets;
  const sourceImports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/).filter(x=>x&&!x.startsWith("--")));
  const pin=(s,p)=>H.utf8(s).length===p.bytes&&H.sha256(s)===p.sha256;
  check("selected source bytes/hash",pin(source,targets[0].source));
  check("selected audit bytes/hash",pin(audit,targets[0].audit));
  check("source only status",plan.status==="SOURCE_ONLY_UNCOMPILED");
  check("only actual canonical and exact head public hypotheses",source.includes(input.contract.theorem_header));
  check("one complete public theorem",eq([...source.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]),["previous_five_one_fifteen_fourteen"]));
  check("one public predicate",eq([...source.matchAll(/^def\s+(\S+)/gm)].map(x=>x[1]),["FiveOneFifteenFourteenEarlierAt"]));
  check("exact expanded predicate in source",source.includes(input.contract.predicate_declaration));
  check("exact expanded predicate in audit",audit.includes("  ("+input.contract.predicate_body.trim()+") := rfl"));
  check("complete typed theorem audit",audit.includes(input.contract.audit_theorem));
  check("complete typed predicate audit",audit.includes(input.contract.audit_predicate));
  for(const n of [...targets[0].theorem_endpoints,...targets[0].definition_endpoints]){
    check("source axiom print "+n,source.includes("#print axioms "+n));
    check("audit axiom print "+n,audit.includes("#print axioms "+n));
  }
  check("no admission or custom axiom",!/\b(sorry|admit)\b|^\s*axiom\s/m.test(source+audit));
  check("no unavailable bare by_contra",!/\bby_contra\b/.test(source));
  check("no reserved prefix binder",!/\((?:\s*)prefix\s*:|(?:have|let)\s+prefix\s*[:=]/.test(source));
  check("only accepted project import",eq(sourceImports(source),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
  check("no pending mathematical parent",Object.keys(plan.pending_providers).length===0&&plan.pending_provider_count===0);
  check("124 providers",Object.keys(plan.providers).length===124&&plan.accepted_provider_count===124);
  check("125 project nodes",Object.keys(plan.graph).length===125&&plan.node_count===125);
  for(const [m,row] of Object.entries(plan.providers)){
    check("literal origin row "+m,eq(row,origin.providers[m]));
    check("whole accepted source bytes/hash "+m,typeof srcs[m]==="string"&&pin(srcs[m],row.source));
    check("actual import list "+m,eq(sourceImports(srcs[m]),row.imports));
    check("recorded graph edges "+m,eq(plan.graph[m],row.imports));
  }
  check("target graph imports",eq(plan.graph[targets[0].module],targets[0].imports));
  const active=new Set(),done=new Set(),missing=[],cycle=[];
  function visit(m){if(!m.startsWith("P196."))return;if(active.has(m)){cycle.push(m);return;}if(done.has(m))return;
    if(!plan.graph[m]){missing.push(m);return;}active.add(m);for(const n of plan.graph[m])visit(n);active.delete(m);done.add(m);}
  visit(targets[0].module);
  check("closed project graph",missing.length===0,missing);
  check("acyclic project graph",cycle.length===0,cycle);
  check("minimal project closure",done.size===125);
  const positions=Object.fromEntries(plan.topological_order.map((m,i)=>[m,i]));
  check("topological order",Object.entries(plan.graph).every(([m,a])=>a.filter(x=>x.startsWith("P196.")).every(d=>positions[d]<positions[m])));
  check("193 exact project edges",Object.values(plan.graph).reduce((s,a)=>s+a.filter(x=>x.startsWith("P196.")).length,0)===193);
  check("standard Lean/Std roots",eq([...new Set(Object.values(plan.graph).flat().filter(x=>!x.startsWith("P196.")))].sort(),["Lean","Std"]));
  const apiNames=new Set();
  for(const a of input.accepted_apis){
    const row=plan.providers[a.module];
    check("API module in exact closure "+a.name,!!row);
    check("API defining source pin "+a.name,!!row&&a.source_pin.git_blob===row.source.git_blob&&a.source_pin.sha256===row.source.sha256);
    check("complete literal API body "+a.name,typeof srcs[a.module]==="string"&&srcs[a.module].includes(a.declaration));
    apiNames.add(a.name);
  }
  const aliases=[...source.matchAll(/accepted51514(Ten|Low|Last)\[([A-Za-z0-9_]+)\]/g)];
  for(const group of ["Ten","Low","Last"]){
    const names=[...new Set(aliases.filter(x=>x[1]===group).map(x=>x[2]))];
    check("all "+group+" private aliases bound",names.length>0&&names.every(n=>apiNames.has(n)),names);
  }
  check("official private name constructor",source.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  check("accepted inverse referenced eight times",(source.match(/accepted51514Ten\[ng_old_inverse\]/g)||[]).length===8);
  check("accepted plus-nine referenced twice",(source.match(/accepted51514Last\[growing_plus_nine_balance\]/g)||[]).length===2);
  check("two nongrowing canonical row selections",(source.match(/^\s+actual_nongrowing_four_relation /gm)||[]).length===2);
  check("one head-one canonical row selection",(source.match(/^\s+actual_head_one_growing_predecessor /gm)||[]).length===1);
  check("no raw predecessor reselection",!source.includes("previous_columns"));
  check("66 preserved conjuncts",input.contract.fields.length===66);
  for(const [prop,name] of input.contract.fields){
    check("predicate conjunct "+name,input.contract.predicate_body.includes(prop));
  }
  for(const p of ["12≤n","6≤t","11≤W","3≤t-3","W+1=n","(c=0 → b=0 ∧ f=0)"]){
    check("derived boundary retained "+p,input.contract.predicate_body.includes(p));
  }
  check("let-q width/carry normalized",source.includes("change nextWidth q W=n at nextW")&&source.includes("change carry q W=1 at oneW"));
  check("same v/u width argument",source.includes("three_rows_force_oldest_width q (columnSum v n)")&&source.includes("(columnSum u n) n W c f adW adV adU"));
  check("no new helper proof copies",!/^private (?:theorem|def) (?:ng_cell|ng_old_inverse|growing_plus_nine_balance|growing_source_balance|actual_head_one_growing_predecessor)\b/m.test(source));
  const div=x=>Math.floor(x/10),mod=x=>x%10,bits=[0,1];
  function ng(head){
    let states=[{source:[],low:[],far:[],lo:0,hi:0}];
    for(const y of head){const next=[];for(const st of states)for(let x=0;x<=18;x++)for(const far of bits){
      const low=div(x+st.lo);
      if(div(x+far)===st.hi&&mod(x+st.lo)+mod(x+far)===y)
        next.push({source:[...st.source,x],low:[...st.low,low],far:[...st.far,far],lo:low,hi:far});}states=next;}
    return states.map(({source,low,far})=>({source,low,far}));
  }
  function growing(head){
    let states=[];
    for(let x=1;x<=18;x++)for(const far of bits){const low=div(x);if(1+mod(x)===head[0]&&div(x+far)===1)
      states.push({source:[x],low:[low],far:[far],lo:low,hi:far,prev:x});}
    for(const y of head.slice(1)){const next=[];for(const st of states)for(let x=0;x<=18;x++)for(const far of bits){
      const low=div(x+st.lo);
      if(div(x+far)===st.hi&&mod(x+st.lo)+mod(st.prev+st.hi)===y)
        next.push({source:[...st.source,x],low:[...st.low,low],far:[...st.far,far],lo:low,hi:far,prev:x});}states=next;}
    return states.map(({source,low,far})=>({source,low,far}));
  }
  const scalar=[[5,1,15,14],[2,10,17,6],[1,5,8,13]].map(head=>({head,nongrowing:ng(head),growing:growing(head)}));
  check("complete scalar reproduction",eq(scalar,input.scalar_results));
  check("51514 unique nongrowing and no growing",scalar[0].nongrowing.length===1&&eq(scalar[0].nongrowing[0],{source:[2,10,17,6],low:[0,1,1,0],far:[1,1,0,1]})&&scalar[0].growing.length===0);
  check("21176 unique nongrowing and no growing",scalar[1].nongrowing.length===1&&eq(scalar[1].nongrowing[0],{source:[1,5,8,13],low:[0,0,0,1],far:[0,0,1,0]})&&scalar[1].growing.length===0);
  check("15813 raw nongrowing violates positive first source",scalar[2].nongrowing.length===1&&scalar[2].nongrowing[0].source[0]===0);
  const predicted=[];
  for(const a of bits)for(const b of bits)for(const c of bits)for(const f of bits)if(c!==0||(b===0&&f===0))
    predicted.push({source:[10,4+9*a,4+9*b,9+9*c],low:[1,a,b,c],far:[a,b,c,f]});
  check("all ten growing profiles retained",eq(scalar[2].growing,predicted)&&predicted.length===10);
  let smallRows=[];
  for(let E=0;E<=18;E++)for(const c of bits)for(const f of bits)for(const e of bits){
    const Y=mod(E+c)+mod(9+9*c+f),Z=2*mod(E+e);
    if((c!==0||f===0)&&e===div(E+c)&&f===div(E+e)&&Y<=9)smallRows.push({E,c,f,e,Y,Z});
  }
  check("width10 center scalar forces Y9 Z0",smallRows.length>0&&smallRows.every(x=>x.Y===9&&x.Z===0),smallRows);
  check("even fifth residue bound",[0,2,4,6,8].every(E=>bits.every(c=>bits.every(f=>c===0&&f!==0||9<=mod(E+c)+mod(9+9*c+f)))));
  function image(q){const c=[0];for(const x of q)c.push(div(x+c[c.length-1]));let d=q.map((x,i)=>mod(x+c[i]));if(c[q.length])d.push(c[q.length]);return{carries:c,q:d.map((x,i)=>x+d[d.length-1-i])};}
  const admissible=q=>q.length>0&&q[0]>0&&q.every((x,i)=>x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));
  const ex=input.failed_approaches.width12_rows;
  check("all five boundary rows locally admissible",ex.every(admissible));
  for(let i=0;i<4;i++)check("exact local image "+i,eq(image(ex[i]).q,ex[i+1]));
  check("retained width12 branch is nonempty locally",ex[0].length===11&&ex[3].length===12&&eq(ex[3].slice(0,4),[5,1,15,14]));
  function completions(head,R){
    const base=Array(R).fill(null);
    for(let i=0;i<head.length;i++)for(const j of [i,R-1-i]){
      if(j<0||j>=R)return[];
      if(base[j]!==null&&base[j]!==head[i])return[];base[j]=head[i];
    }
    let rows=[base];
    for(let i=0;i<R;i++){
      if(rows[0]?.[i]!==null)continue;
      const j=R-1-i,nn=[];
      for(const a of rows)for(let x=0;x<=18;x++){if(i===j&&x%2)continue;const b=a.slice();b[i]=x;b[j]=x;nn.push(b);}rows=nn;
    }
    return rows.filter(admissible);
  }
  const heads=[...new Map(predicted.map(x=>[x.source.join(","),x.source])).values()];
  const widthResults=[];
  for(let W=7;W<=12;W++){
    const levels=[0,0,0,0];
    for(const head of heads)for(const q of completions(head,W)){
      let v=image(q).q;
      if(!eq(v.slice(0,4),[1,5,8,13]))continue;levels[0]++;
      let u=image(v).q;if(!eq(u.slice(0,4),[2,10,17,6]))continue;levels[1]++;
      let d=image(u).q;if(!eq(d.slice(0,4),[5,1,15,14]))continue;levels[2]++;
      let next=image(d).q;if(!eq(next.slice(0,4),[10,3,11,9]))continue;levels[3]++;
    }
    widthResults.push({W,levels});
  }
  check("exact bounded coupled-width counts",eq(widthResults,input.width_results),widthResults);
  check("all W7..10 three-map cases excluded",widthResults.filter(x=>x.W<11).every(x=>x.levels[2]===0));
  check("W11 and W12 remain live locally",widthResults.filter(x=>x.W>=11).every(x=>x.levels[2]>0));
  check("explicit no actual-occurrence promotion",input.failed_approaches.qualification==="Local admissibility is not actual orbit occurrence.");
  check("zero native and replay counts",["native_actions","accepted_provider_rebuilds","accepted_provider_replays","object_acquisitions","restoration_actions","original_transition_queries"].every(k=>plan[k]===0));
  return {schema:"p196-five-one-fifteen-fourteen-author-checks-v1",
    status:failures.length?"AUTHOR_CHECK_FINDINGS":"SOURCE_ONLY_UNCOMPILED_AUTHOR_CHECKS_PASS",
    passed:checks.length-failures.length,failed:failures.length,checks,failures,
    assessments:input.assessments,counts:{accepted_providers:124,project_nodes:125,project_edges:193,full_theorems:1,predicates:1,growing_profiles:10},
    native_actions:0,accepted_proof_replays:0,object_reads:0,source_mutations_by_checker:0};
}
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("fs"),crypto=require("crypto");
  const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  const origin=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
  const snapshot=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
  const H={utf8:s=>Buffer.from(s,"utf8"),sha256:s=>crypto.createHash("sha256").update(s,"utf8").digest("hex")};
  const out=run(input,origin,snapshot,H);process.stdout.write(JSON.stringify(out,null,2)+"\n");process.exitCode=out.failed?1:0;
}
