return function checkOldestW(I) {
  const H=new Function(I.hash_library)(), P=new Function(I.lean_contract_parser)();
  const checks=[]; const add=(name,ok,detail=null)=>checks.push({name,passed:!!ok,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), norm=P.norm;
  const src=I.selected.source.content, full=I.selected.audit.content, imported=I.selected.importedAudit.content;
  const C=JSON.parse(I.selected.contracts.content), plan=JSON.parse(I.selected.plan.content);
  for(const [key,x] of Object.entries(I.selected))add("selected exact bytes "+key,eq(H.pin(x.content),x.pin));
  add("contract selected source",eq(C.source,I.selected.source.pin));
  add("contract full audit",eq(C.audit,I.selected.audit.pin));
  add("contract imported audit",eq(C.imported_audit,I.selected.importedAudit.pin));
  const target=plan.targets[0], mod=C.module, space=mod.replace(/^P196\./,"");
  add("one selected target",plan.targets.length===1&&target.module===mod);
  add("target selected source/audits",eq(target.source,C.source)&&eq(target.audit,C.audit)&&eq(target.imported_audit,C.imported_audit));
  add("three public theorems/two predicates",(src.match(/^theorem\s/gm)||[]).length===3&&(src.match(/^def\s/gm)||[]).length===2&&C.full_theorems===3&&C.predicate_bodies===2);
  add("source-only qualification",plan.status.includes("SOURCE_ONLY")&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null&&I.native_actions===0);
  add("no theorem holes or custom axioms",!/\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|unsafe)\s/m.test(src));
  add("known tactic readiness",!/\bby_contra\b|\b(?:let|have)\s+prefix\b/.test(src));
  add("explicit Lean private-name mechanism",src.startsWith("import Lean\n")&&src.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  const ex=P.examples(full);
  add("five complete audit assertions",ex.length===5);
  const names=Object.keys(C.theorems);
  names.forEach((name,i)=>{
    add("full theorem type "+name,norm(P.signature(src,name))===norm(C.theorems[name]));
    add("literal audit type "+name,norm(ex[i].slice(0,ex[i].indexOf(":=")))===norm(C.theorems[name]));
    add("audit applies exact endpoint "+name,ex[i].includes("_root_."+space+"."+name+" "));
  });
  Object.entries(C.predicates).forEach(([name,v],i)=>{
    add("full predicate declaration "+name,P.decl(src,"def",name)===v.declaration);
    add("full predicate body "+name,P.body(P.decl(src,"def",name))===v.body);
    const expected=i===0?"(t n a u : Nat) (d : Nat → Nat) : "+name+" t n a u d = ("+v.body+")":"(t n u : Nat) (d : Nat → Nat) : "+name+" t n u d = ("+v.body+")";
    add("literal expanded predicate audit "+name,norm(ex[i+3].slice(0,ex[i+3].lastIndexOf(":=")))===norm(expected));
  });
  const endpoints=[...target.theorem_endpoints,...target.definition_endpoints];
  for(const [key,s]of [["source",src],["full audit",full],["imported audit",imported]]){
    const prints=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    add("all five axiom endpoints "+key,eq(prints,endpoints));
  }
  const old=I.normalization.original_source,N=I.normalization.record;
  let forward=old,backward=src;
  for(let k=0;k<N.exact_before.length;k++){
    add("normalization unique input "+k,forward.split(N.exact_before[k]).length===2);
    forward=forward.replace(N.exact_before[k],N.exact_after[k]);
    backward=backward.replace(N.exact_after[k],N.exact_before[k]);
  }
  add("normalization exact forward/inverse",forward===src&&backward===old&&H.pin(old).git_blob===N.original);
  for(const name of names)add("normalization full type unchanged "+name,P.signature(old,name)===P.signature(src,name));
  for(const name of Object.keys(C.predicates))add("normalization predicate unchanged "+name,P.decl(old,"def",name)===P.decl(src,"def",name));
  const B=JSON.parse(I.parent_plans.literal124.content), O=JSON.parse(I.parent_plans.original135915.content);
  add("literal124 parent body pin",eq(H.pin(I.parent_plans.literal124.content),I.parent_plans.literal124.pin));
  add("original135915 parent body pin",eq(H.pin(I.parent_plans.original135915.content),I.parent_plans.original135915.pin));
  add("exact124 provider count",Object.keys(plan.providers).length===124);
  for(const [m,r] of Object.entries(plan.providers))add("literal original provider "+m,eq(r,B.providers[m]));
  const pn="P196.Direct196Overflow.BThirteenFiveNineFifteenReturn",pending=plan.pending_providers[pn];
  add("one unchanged pending135915 row",Object.keys(plan.pending_providers).length===1&&eq(pending,I.parent_plans.inherited_pending_row.row));
  add("pending original target row preserved",eq(pending.original_target_row,O.targets[pn]));
  add("pending qualification retained",pending.status==="SOURCE_ONLY_UNCOMPILED"&&pending.object===null);
  const all={...plan.providers,...plan.pending_providers,[mod]:target}, roots=new Set(plan.standard_roots);
  const topo=plan.topological_order, pos=new Map(topo.map((m,i)=>[m,i]));
  add("126 exact project nodes",Object.keys(all).length===126&&Object.keys(plan.graph).length===126&&new Set(topo).size===126);
  let edges=0,closed=true,ordered=true;
  for(const [m,r]of Object.entries(all)){
    add("literal source import metadata "+m,eq(plan.graph[m],r.imports));
    for(const d of r.imports)if(!roots.has(d)){
      edges++;if(!all[d])closed=false;if(!(pos.get(d)<pos.get(m)))ordered=false;
    }
  }
  add("closed acyclic194 project edges",closed&&ordered&&edges===194&&plan.project_import_edges===194);
  const reach=new Set(); function visit(m){if(reach.has(m))return;reach.add(m);for(const d of all[m].imports)if(!roots.has(d))visit(d);}
  visit(mod);
  add("minimal126 target closure",reach.size===126&&eq(topo.filter(m=>reach.has(m)),plan.minimal_target_closures[mod]));
  add("source imports exact",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports));
  const refs=new Map(I.references.map(r=>[r.key,r]));
  for(const r of I.references){
    add("consulted complete API source pin "+r.key,eq(H.pin(r.content),r.pin)&&r.pin.git_blob===all[r.module].source.git_blob);
    add("consulted actual source imports "+r.key,eq([...r.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),all[r.module].imports));
    for(const a of r.apis)add("consulted literal API header "+r.key+"."+a.name,r.content.includes(a.header)&&new RegExp("\\b(?:theorem|def)\\s+"+a.name+"\\b").test(a.header));
  }
  const privateUses={Ten:new Set(),Old:new Set()};
  for(const m of src.matchAll(/reuseWTwo(Ten|Old)\[([A-Za-z0-9_]+)\]/g))privateUses[m[1]].add(m[2]);
  for(const [kind,key]of [["Ten","ten"],["Old","old135915"]]){
    const r=refs.get(key);
    add("exact private module/namespace "+kind,src.includes("let supplier := `"+r.module)&&src.includes("let space := `"+r.module.replace(/^P196\./,"")));
    for(const name of privateUses[kind])add("private API exists "+kind+"."+name,r.apis.some(a=>a.name===name&&a.private));
  }
  const inverse=I.same_W_inverse, oldBody=P.body(P.decl(refs.get("old135915").content,"def","ThirteenFiveNineFifteenEarlierAt"));
  add("original complete history inverse",oldBody===inverse.unchanged_lead+inverse.unchanged_inner);
  add("same W whole original86 fields",P.splitAnd(inverse.unchanged_inner).length===86&&inverse.field_bindings.length===86);
  add("same W literal body retained",C.predicates.ThirteenFiveNineFifteenTwoPredecessorsAt.body===inverse.unchanged_lead+"    (\n"+inverse.unchanged_inner+"\n    ) ∧\n    "+inverse.appended);
  const expectedFields={0:"a<2",2:"11≤W",55:"Canonical (orbit 196 (t-3)) w W",62:"wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u]"};
  for(const [i,text] of Object.entries(expectedFields))add("same W selected field "+i,inverse.field_bindings[+i].literal_field===text);
  const thin=P.decl(src,"theorem","refine_thirteen_five_nine_fifteen_two_predecessors");
  add("refiner uses supplied SAME witness",thin.includes("have retained := oldBody")&&thin.includes("(t-3) W a u w (by omega) aBit ubit canW headW")&&thin.includes("y,K,z,R,w,W,a,k,retained,continuation"));
  add("no ancestor reselection in refiner",!thin.includes("previous_columns")&&!thin.includes(".previous_thirteen_five_nine_fifteen"));
  const entry=P.decl(src,"theorem","previous_thirteen_five_nine_fifteen_two_predecessors");
  add("original entry calls parent once",(entry.match(/\.previous_thirteen_five_nine_fifteen\b/g)||[]).length===1);
  const F=I.core_fields;
  add("core full field counts",eq(Object.fromEntries(Object.entries(F).map(([k,v])=>[k,v.length])),{top:6,shared:36,nongrowing:22,growing:26}));
  for(const [group,fields] of Object.entries(F))for(let i=0;i<fields.length;i++)add("literal core field "+group+"."+i,C.predicates.TwelveSecondThirteenNineEarlierAt.body.includes(fields[i]));
  const core=P.decl(src,"theorem","previous_twelve_second_thirteen_nine");
  add("two canonical predecessor selections",(core.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===2);
  add("width uses existing pending helper",core.includes("reuseWTwoOld[oldest_width_corners]")&&core.includes("have roomR : 9≤R := by omega"));
  add("oldest own clock supplies t5",core.includes("actual_width_five_three (t-2) R z")&&F.top.includes("5≤t")&&F.shared.includes("3≤t-2"));
  add("nongrowth first head12",core.includes("forward_head_gt_ten_nongrowing p K adY")&&core.includes("have sameY : K=n"));
  add("second mode remains a full disjunction",core.includes("by_cases zeroZ : carry q R=0")&&core.includes("apply Or.inl")&&core.includes("apply Or.inr"));
  add("a0 G rejected only by output bound",src.includes("growing_output_bounds 6 1 1 A a")&&core.includes("growing_six_one_impossible u _ raw"));
  add("G lift uses existing balance APIs",src.includes("growing_actual_equal_balance q K 1 6 1")&&src.includes("growing_actual_interior_balance q K 2 0 6 p")&&src.includes("growing_actual_interior_balance q K 3 6 (3+5*b) j"));
  add("G next carry order is retained",src.includes("have reverse1 : SevenColumn.carry (9*p) j=p")&&F.growing.includes("p≤j"));
  add("both raw NG histories plus raw G tail",F.shared.some(s=>s.startsWith("NoOverflow"))&&F.nongrowing.some(s=>s.startsWith("NoOverflow"))&&F.growing.some(s=>s.startsWith("OverflowTail")));
  for(const [g,fs]of [["shared",F.shared],["nongrowing",F.nongrowing],["growing",F.growing]]){
    add("five actual cuts "+g,fs.filter(s=>s.startsWith("actualState")).length===5);
    add("ten exact physical ports "+g,fs.filter(s=>s.startsWith("carry ")).length===(g==="shared"||g==="nongrowing"?11:10));
    add("terminal fifth and reverse sixth "+g,fs.filter(s=>s.startsWith("SevenColumn.carry")).length===2);
    add("coupled sixth emission "+g,fs.filter(s=>s.startsWith("columnSum ")).length===1);
  }
  const D=JSON.parse(I.saved_diagnostic.content);
  add("saved diagnostic exact identity",eq(H.pin(I.saved_diagnostic.content),I.saved_diagnostic.pin)&&D.records.length===4);
  const canon=xs=>xs.map(x=>JSON.stringify(x)).sort();
  const seteq=(a,b)=>eq(canon(a),canon(b));
  const valid=(out,p,growing)=>{
    if(p.q.length!==5||p.low.length!==6||p.far.length!==6)return false;
    if(p.low[0]!==0||p.far[0]!==Number(growing))return false;
    for(let i=0;i<5;i++){
      if(p.low[i+1]!==Math.floor((p.q[i]+p.low[i])/10))return false;
      if(p.far[i]!==Math.floor((p.q[i]+p.far[i+1])/10))return false;
      const y=growing?(p.q[i]+p.low[i])%10+(i===0?1:(p.q[i-1]+p.far[i])%10):(p.q[i]+p.low[i])%10+(p.q[i]+p.far[i+1])%10;
      if(y!==out[i])return false;
    }
    return p.q.every(x=>x>=0&&x<=18)&&p.low.every(x=>x===0||x===1)&&p.far.every(x=>x===0||x===1);
  };
  let growthCount=0;
  for(const rec of D.records){
    const {a,u}=rec,expected=[];
    for(let b=0;b<2;b++)if(a!==0||b===1)expected.push({q:[6,1+5*a,16-10*a,9+5*b,10*a+u],low:[0,0,0,1-a,b,a],far:[0,0,1-a,1,a,1-b]});
    add("complete first formula a"+a+"u"+u,seteq(expected,rec.first.NG)&&rec.first.G.length===0);
    add("first original equations a"+a+"u"+u,rec.first.NG.every(p=>valid(rec.W,p,false)));
    for(const row of rec.second){
      const b=(row.Q.q[3]-9)/5;
      const ng={q:[3,3*a,18-15*a,6+3*a*b-2*a,10+5*a-10*a*b],low:[0,0,0,1-a,0,1-a*b],far:[0,0,1-a,0,1-a*b,u]};
      const tag="a"+a+"b"+b+"u"+u;
      add("complete second NG formula "+tag,seteq([ng],row.NG));
      add("second NG original equations "+tag,row.NG.every(p=>valid(row.Q.q,p,false)));
      const g=[];
      if(a===1)for(let p=0;p<2;p++)for(let j=0;j<2;j++)if(p<=j)for(let c=0;c<2;c++)for(let f=0;f<2;f++)for(let h=0;h<2;h++)
        g.push({q:[15,9*p,6+9*j,3+5*b+9*c,7+u-5*b+9*f],low:[0,1,p,j,c,f],far:[1,p,j,c,f,h]});
      add("complete second G formula "+tag,seteq(g,row.G));
      add("second G original equations "+tag,row.G.every(p=>valid(row.Q.q,p,true)));
      if(a===1)add("both terminal bits retained "+tag,row.G.length===24&&new Set(row.G.map(p=>JSON.stringify(p.q))).size===12);
      growthCount+=row.G.length;
    }
  }
  add("all96 saved G profiles retained",growthCount===96);
  add("discarded q1=11 reverse-carry contradiction",[0,1].every(z=>Math.floor((11+z)/10)===1));
  add("no raw object or native operation",I.native_actions===0&&I.accepted_provider_replays===0&&I.object_acquisitions===0&&plan.native_actions===0&&plan.accepted_provider_replays===0&&plan.object_acquisitions===0);
  return {schema:"p196-oldest-W-two-predecessors-author-checks-v1",qualification:I.qualification,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,selected_source:I.selected.source.pin,selected_plan:I.selected.plan.pin,finite_scope:{saved_profiles_only:true,new_inverse_enumeration:false,growing_profiles:growthCount},native_actions:0};
};
