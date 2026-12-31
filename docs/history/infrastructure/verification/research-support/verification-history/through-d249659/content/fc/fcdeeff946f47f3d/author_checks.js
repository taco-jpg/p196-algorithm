"use strict";
function run(I,O,S,H){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(label,ok,detail)=>{const x={label,ok:!!ok};if(detail!==undefined)x.detail=detail;checks.push(x);};
 const P=JSON.parse(I.plan_text),PP=JSON.parse(I.parent.plan_text),srcs=S.provider_sources;
 const pin=(s,p)=>H.utf8(s).length===p.bytes&&H.sha256(s)===p.sha256;
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 check("source-only packet",P.status==="SOURCE_ONLY_UNCOMPILED");
 for(let i=0;i<2;i++){
  const prefix=i?"thin":"core",t=P.targets[i],s=I[prefix+"_source"],a=I[prefix+"_audit"];
  check(prefix+" source identity",pin(s,t.source));check(prefix+" full audit identity",pin(a,t.audit));
  check(prefix+" exact source imports",eq(imports(s),t.imports));
  check(prefix+" no admissions",!/\b(sorry|admit)\b|^\s*axiom\s/m.test(s+a));
  check(prefix+" no bare by_contra",!/\bby_contra\b/.test(s));
  check(prefix+" no reserved prefix binder",!/(?:have|let)\s+prefix\s*[:=]|\(prefix\s*:/.test(s));
  for(const n of [...t.theorem_endpoints,...t.definition_endpoints]){
   check(prefix+" source axiom print "+n,s.includes("#print axioms "+n));
   check(prefix+" audit axiom print "+n,a.includes("#print axioms "+n));
  }
 }
 const source=I.core_source+"\n"+I.thin_source;
 for(const c of I.contracts){
   check("complete public header "+c.name,source.includes(c.header));
   check("complete typed audit "+c.name,(I.core_audit+"\n"+I.thin_audit).includes(c.audit));
   check("canonical and exact head-only entry "+c.name,c.header.includes("(can : Canonical (orbit 196 t) d n)")&&c.header.includes("(head : wordPrefix (columnSum d n) 4=")&&!/\((?:room|clock|wide|ht|hL)\s*:/.test(c.header));
 }
 check("full3 theorem count",[...source.matchAll(/^theorem\s+/gm)].length===3);
 check("one new predicate",[...source.matchAll(/^def\s+/gm)].length===1);
 check("exact pending parent source",pin(I.parent.source,PP.targets[0].source));
 check("exact pending parent audit",pin(I.parent.audit,PP.targets[0].audit));
 check("literal pending parent row",eq(P.pending_providers[PP.targets[0].module],PP.targets[0]));
 check("parent not admitted",PP.targets[0].status==="SOURCE_ONLY_UNCOMPILED");
 check("original parent predicate retained",I.parent.source.includes(I.inverse.parent_declaration));
 check("entire old inner body one conjunct",I.thin_source.includes("    (\n"+I.inverse.parent_inner_body+"\n    ) ∧ a+b≤1"));
 check("selected predicate body exact",I.thin_source.includes(I.inverse.selected_predicate_body));
 check("full expanded rfl audit",I.thin_audit.includes("  ("+I.inverse.selected_predicate_body.trim()+") := rfl"));
 check("inverse restores original body",I.inverse.selected_predicate_body.replace("    (\n"+I.inverse.parent_inner_body+"\n    ) ∧ a+b≤1",I.inverse.parent_inner_body)===I.inverse.parent_predicate_body);
 check("one parent selection",(I.thin_source.match(/_root_\.Direct196Overflow\.BFiveOneFifteenFourteenReturn\.previous_five_one_fifteen_fourteen/g)||[]).length===1);
 check("same w contradiction",I.thin_source.includes("actual_ten_thirteen_thirteen_eighteen_impossible (t-3) W w canWFixed bad"));
 check("no predecessor reselection in thin",!I.thin_source.includes("previous_columns")&&!I.thin_source.includes("actual_nongrowing_four_relation"));
 check("old body returned unchanged",I.thin_source.includes("u,v,w,W,a,b,c,f,retained,selected"));
 check("138 literal accepted rows",Object.keys(P.providers).length===138);
 for(const [m,r]of Object.entries(P.providers)){
  check("literal origin "+m,eq(r,O.providers[m]));
  check("source bytes/hash "+m,typeof srcs[m]==="string"&&pin(srcs[m],r.source));
  check("actual source imports "+m,eq(imports(srcs[m]),r.imports));
  check("graph row "+m,eq(P.graph[m],r.imports));
 }
 const active=new Set(),seen=new Set(),fail=[];
 function visit(m){if(!m.startsWith("P196."))return;if(active.has(m)){fail.push("cycle "+m);return;}if(seen.has(m))return;
  if(!P.graph[m]){fail.push("missing "+m);return;}active.add(m);seen.add(m);for(const n of P.graph[m])visit(n);active.delete(m);}
 for(const t of P.targets)visit(t.module);
 check("closed acyclic141-node graph",fail.length===0&&seen.size===141,fail);
 check("exact213 project edges",Object.values(P.graph).reduce((n,a)=>n+a.filter(x=>x.startsWith("P196.")).length,0)===213);
 function closure(m){const v=new Set();function f(x){if(!x.startsWith("P196.")||v.has(x))return;v.add(x);for(const y of P.graph[x])f(y);}f(m);return v;}
 const coreNodes=closure(P.targets[0].module),thinNodes=closure(P.targets[1].module);
 check("core139 has no pending mathematical parent",coreNodes.size===139&&!coreNodes.has(PP.targets[0].module));
 check("thin141 includes exact parent",thinNodes.size===141&&thinNodes.has(PP.targets[0].module));
 const idx=Object.fromEntries(P.topological_order.map((x,i)=>[x,i]));
 check("topological order",Object.entries(P.graph).every(([m,a])=>a.filter(x=>x.startsWith("P196.")).every(x=>idx[x]<idx[m])));
 for(const a of I.apis){
  check("API exact source "+a.name,P.providers[a.module]?.source.git_blob===a.source_pin.git_blob);
  check("whole literal consulted API "+a.name,srcs[a.module]?.includes(a.declaration));
 }
 const wanted=[...source.matchAll(/accepted51514Selected(?:Ten|Band|Eighteen)\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]);
 check("all direct private references bound",wanted.every(n=>I.apis.some(x=>x.name===n)),[...new Set(wanted)]);
 for(const [module,space]of [
  ["P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
  ["P196.Actual196BandP1EscapeRestriction","Actual196BandP1EscapeRestriction"],
  ["P196.Actual196FourteenSourceEighteenBranch","Actual196FourteenSourceEighteenBranch"]]){
  check("private supplier namespace "+space,srcs[module].includes("namespace "+space+"\n")&&I.core_source.includes("let space := "+String.fromCharCode(96)+space));
 }
 check("public Slice05 namespace",srcs["P196.Actual196FourteenSourceNineReturnSlice05"].includes("namespace Actual196FourteenSourceNineReturnSlice\n"));
 check("official private-name construction",I.core_source.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 check("no copied accepted generic proofs",!/^private (?:theorem|def) (?:ng_cell|ng_old_inverse|nongrowing_eighteen_source|five_six_high_forward_nongrowing|ten_thirteen_forward_nongrowing)\b/m.test(I.core_source));
 check("existing eighteen contradiction directly consumed",I.core_source.includes("exact nongrowing_eighteen_upper_one_impossible"));
 check("existing eighteen inverse directly consumed",I.core_source.includes("accepted51514SelectedEighteen[nongrowing_eighteen_source]"));
 check("existing two modes directly consumed",I.core_source.includes("accepted51514SelectedBand[five_six_high_forward_nongrowing]")&&I.core_source.includes("accepted51514SelectedBand[ten_thirteen_forward_nongrowing]"));
 check("scope of older band terminal not applicable",[0,1].every(j=>[0,1].every(u=>6+j+9*u!==13)));
 const div=x=>Math.floor(x/10),mod=x=>x%10,bits=[0,1];
 function ng(head){
  let a=[{source:[],low:[],far:[],lo:0,hi:0}];
  for(const y of head){let b=[];for(const s of a)for(let x=0;x<=18;x++)for(const f of bits){const l=div(x+s.lo);
   if(div(x+f)===s.hi&&mod(x+s.lo)+mod(x+f)===y)b.push({source:[...s.source,x],low:[...s.low,l],far:[...s.far,f],lo:l,hi:f});}a=b;}
  return a.map(({source,low,far})=>({source,low,far}));
 }
 function growing(head){
  let a=[];for(let x=1;x<=18;x++)for(const f of bits){const l=div(x);if(1+mod(x)===head[0]&&div(x+f)===1)a.push({source:[x],low:[l],far:[f],lo:l,hi:f,prev:x});}
  for(const y of head.slice(1)){let b=[];for(const s of a)for(let x=0;x<=18;x++)for(const f of bits){const l=div(x+s.lo);
   if(div(x+f)===s.hi&&mod(x+s.lo)+mod(s.prev+s.hi)===y)b.push({source:[...s.source,x],low:[...s.low,l],far:[...s.far,f],lo:l,hi:f,prev:x});}a=b;}
  return a.map(({source,low,far})=>({source,low,far}));
 }
 const scalar=[[5,6,16,18],[10,13,13,18]].map(head=>({head,nongrowing:ng(head),growing:growing(head)}));
 check("exact scalar evidence reproduced",eq(scalar,I.scalar));
 check("56618 no raw mode",scalar[0].nongrowing.length===0&&scalar[0].growing.length===0);
 check("10131318 same56618 unique source",eq(scalar[1].nongrowing,[{source:[5,6,16,18],low:[0,0,1,1],far:[0,1,1,1]}])&&scalar[1].growing.length===0);
 const profiles=growing([1,5,8,13]),kept=profiles.filter(x=>x.far[0]+x.far[1]<=1),removed=profiles.filter(x=>x.far[0]+x.far[1]>1);
 check("exact two out of ten profiles removed",profiles.length===10&&kept.length===8&&removed.length===2&&removed.every(x=>eq(x.source,[10,13,13,18])));
 check("final f both values remain when c1",[0,1].every(f=>kept.some(x=>x.far[2]===1&&x.far[3]===f)));
 check("width12 old example remains",kept.some(x=>eq(x.source,I.parent_width12_example.slice(0,4))));
 check("zero native/replay/restoration",["native_actions","accepted_provider_rebuilds","accepted_provider_replays","object_acquisitions","restoration_actions","original_transition_queries"].every(k=>P[k]===0));
 const failures=checks.filter(x=>!x.ok);
 return {schema:"p196-51514-selected-author-checks-v1",status:failures.length?"AUTHOR_SOURCE_FINDINGS":"SOURCE_ONLY_UNCOMPILED_AUTHOR_CHECKS_PASS",passed:checks.length-failures.length,failed:failures.length,checks,failures,assessments:I.assessments,counts:{full_theorems:3,predicates:1,accepted_providers:138,pending_parents:1,targets:2,project_nodes:141},native_actions:0,accepted_proof_replays:0,object_reads:0,source_mutations_by_checker:0};
}
if(typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),crypto=require("crypto"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));
 const H={utf8:s=>Buffer.from(s,"utf8"),sha256:s=>crypto.createHash("sha256").update(s,"utf8").digest("hex")};
 const result=run(read(process.argv[2]),read(process.argv[3]),read(process.argv[4]),H);
 process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
}
