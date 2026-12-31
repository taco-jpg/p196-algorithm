function review(I) {
  const H = new Function(I.utilities.hash.body)();
  const D = new Function("return "+I.utilities.declaration.body)();
  const checks=[];
  const ok=(id,value,detail)=>checks.push({id,pass:!!value,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g,"");
  const clean=s=>s.replace(/\/--?[\s\S]*?-\//g,"").trim();
  const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  const publicNames=s=>[...s.matchAll(/^(?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);
  const printNames=(s,ns)=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:ns+"."+x[1]);
  const header=(s,name)=>D(s,name).slice(0,D(s,name).indexOf(":=")).replace(new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b"),"").trim();
  const pin=(id,x)=>{const p=H.pin(x.body);ok("pin:"+id,eq(p,x.pin),{expected:x.pin,actual:p});};
  const files=[];
  for(const [key,m] of Object.entries(I.selected))for(const kind of ["source","full","imported","plan"])files.push([key+"."+kind,m[kind]]);
  files.push(["original.core",I.original.core],["original124",I.old124]);
  for(const [k,v] of Object.entries(I.original.plans))files.push(["original.plan."+k,v]);
  for(const [k,v] of Object.entries(I.baseline))files.push(["baseline."+k,v]);
  for(const [k,v] of Object.entries(I.repair))files.push(["repair."+k,v]);
  for(const [k,v] of Object.entries(I.authorMaps))files.push(["authorMap."+k,v]);
  for(const [k,v] of Object.entries(I.utilities))files.push(["utility."+k,v]);
  for(const a of I.apis)files.push(["api."+a.module,a.source]);
  for(const o of I.official)files.push(["official."+o.name,o]);
  files.forEach(([id,x])=>pin(id,x));
  const old=JSON.parse(I.old124.body),basePlan=JSON.parse(I.baseline.plan.body);
  ok("baseline.literal124",eq(basePlan.providers,old.providers));
  const expected={core:[125,193,0,2,0,[2,0,2,2]],diagonal:[127,196,2,2,1,[3,0,3,3]],width:[126,194,1,1,0,[1,0,1,1]]};
  const planObjects={};
  for(const [key,m] of Object.entries(I.selected)){
    const p=JSON.parse(m.plan.body),t=p.targets[0];planObjects[key]=p;
    const ex=expected[key],pending=p.pending_providers;
    ok(key+".identity",t.module===m.module&&t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
    for(const [field,kind] of [["source","source"],["audit","full"],["imported_audit","imported"]])ok(key+".target."+field,eq(t[field],m[kind].pin));
    ok(key+".target.imports",eq(imports(m.source.body),t.imports));
    ok(key+".own.graph",eq(p.graph[m.module],t.imports));
    ok(key+".providers.literal",eq(p.providers,old.providers));
    ok(key+".counts",p.provider_count===124&&p.node_count===ex[0]&&p.project_import_edges===ex[1]&&Object.keys(pending).length===ex[2]&&p.targets.length===1);
    ok(key+".source-only",p.native_actions===0&&/SOURCE|PENDING|UNCOMPILED/.test(p.status));
    ok(key+".queries.declared",eq(p.stage_query_counts,ex[5]));
    ok(key+".endpoint.counts",t.full_theorems===ex[3]&&t.predicate_bodies===ex[4]);
    const ordered=[...t.theorem_endpoints,...t.definition_endpoints];
    ok(key+".source.prints",eq(printNames(m.source.body,m.namespace),ordered));
    ok(key+".full.prints",eq(printNames(m.full.body,m.namespace),ordered));
    ok(key+".imported.prints",eq(printNames(m.imported.body,m.namespace),ordered));
    ok(key+".full.only-own-import",eq(imports(m.full.body),[m.module]));
    ok(key+".imported.only-own-import",eq(imports(m.imported.body),[m.module]));
    ok(key+".public.inventory",eq(publicNames(m.source.body).slice().sort(),ordered.map(n=>n.split(".").pop()).sort()));
    ok(key+".no-placeholder",!/\b(?:sorry|admit|axiom)\b/.test(m.source.body.replace(/^#print axioms.*$/gm,"")));
    const examples=m.full.body.split(/^example\b/m).slice(1);
    ok(key+".full.example-count",examples.length===ex[3]+ex[4]);
    t.theorem_endpoints.forEach((n,j)=>{
      const name=n.split(".").pop(),h=header(m.source.body,name),ah=examples[j].slice(0,examples[j].indexOf(":=")).trim();
      ok(key+".full.literal-type."+name,norm(h)===norm(ah));
      ok(key+".full.application."+name,new RegExp("\\b"+name+"\\b").test(examples[j].slice(examples[j].indexOf(":=")+2)));
    });
    for(const [name,row] of Object.entries(p.providers)){
      ok(key+".literal-row."+name,eq(row,old.providers[name]));
      ok(key+".project-imports."+name,eq(p.graph[name].filter(s=>s.startsWith("P196.")),row.imports.filter(s=>s.startsWith("P196."))));
    }
    const all={...p.providers,...pending,...Object.fromEntries(p.targets.map(t=>[t.module,t]))},g=p.graph;
    ok(key+".graph.node-domain",eq(Object.keys(g).sort(),Object.keys(all).sort()));
    const topo=p.topological_order,pos=Object.fromEntries(topo.map((n,i)=>[n,i]));
    ok(key+".topology.domain",new Set(topo).size===ex[0]&&eq([...topo].sort(),Object.keys(g).sort()));
    let edges=0,joined=true,orderedGraph=true;
    for(const [n,ds] of Object.entries(g))for(const d of ds){
      if(d.startsWith("P196.")){edges++;if(!g[d])joined=false;if(!(pos[d]<pos[n]))orderedGraph=false;}
      else if(!p.standard_roots.includes(d))joined=false;
    }
    ok(key+".graph.edges",edges===ex[1]);
    ok(key+".graph.closed",joined);
    ok(key+".graph.acyclic-order",orderedGraph);
    const seen=new Set();function walk(n){if(seen.has(n)||!g[n])return;seen.add(n);g[n].forEach(walk);}walk(m.module);
    ok(key+".graph.minimal",seen.size===ex[0]);
    for(const [n,row] of Object.entries(pending))ok(key+".pending.no-object."+n,row.object===null&&row.status==="SOURCE_ONLY_UNCOMPILED");
  }
  const core=I.selected.core.source.body,original=I.original.core.body;
  const before="by rw [x9,s0]; decide",after="by rw [x9,s0] <;> decide";
  ok("repair.original-single-site",original.split(before).length===2);
  ok("repair.selected-single-site",core.split(after).length===2);
  ok("repair.forward",original.replace(before,after)===core);
  ok("repair.inverse",core.replace(after,before)===original);
  ok("repair.byte-delta",I.selected.core.source.pin.bytes===I.original.core.pin.bytes+3);
  for(const key of Object.keys(I.selected)){
    const p=planObjects[key],o=JSON.parse(I.original.plans[key].body);
    if(key==="core")o.targets[0].source=I.selected.core.source.pin;
    else o.pending_providers[I.selected.core.module].source=I.selected.core.source.pin;
    ok("repair.only-plan-source."+key,eq(o,p));
  }
  for(const name of planObjects.core.targets[0].theorem_endpoints.map(x=>x.split(".").pop()))ok("repair.public-type."+name,header(original,name)===header(core,name));
  const baseName="TwoFourteenFourteenSeventeenNineSixthEarlierAt",newName="TwoFourteenFourteenSeventeenNineSixthDiagonalAt";
  const baseDef=clean(D(I.baseline.source.body,baseName).split(":=").slice(1).join(":="));
  const newDef=clean(D(I.selected.diagonal.source.body,newName).split(":=").slice(1).join(":="));
  ok("diagonal.entire-old-body-inverse",norm(newDef)===norm(baseDef+"∧ (c=1 → b=a)"));
  const predicateExample=I.selected.diagonal.full.body.split(/^example\b/m)[3];
  const prefix=newName+" t n c d =";
  const ep=predicateExample.indexOf(prefix),end=predicateExample.indexOf(":= rfl");
  const rhs=predicateExample.slice(ep+prefix.length,end).trim();
  ok("diagonal.full-expanded-body",rhs.startsWith("(")&&rhs.endsWith(")")&&norm(rhs.slice(1,-1))===norm(newDef));
  ok("diagonal.same-existential",newDef.includes("∃ e a b,")&&!newDef.includes("∃ e'"));
  const diag=I.selected.diagonal.source.body;
  ok("diagonal.same-constructor-prefix",diag.includes("zero,raw,source5,low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,\n    cut1,cut2,cut3,cut4,cut5,branches,diagonal"));
  ok("diagonal.c-zero-retained",newDef.includes("(c=0 ∧ wordPrefix")&&newDef.includes("12-a"));
  ok("diagonal.c-one-a1b1-retained",newDef.includes("9+5*a,9+5*b")&&newDef.includes("a≤b"));
  ok("diagonal.only-cross-profile-used",diag.includes("have a0 : a=0 := by omega")&&diag.includes("have b1 : b=1 := by omega")&&diag.includes("[1,7,7,8,9,14]"));

  const apiMap=new Map();
  for(const a of I.apis){
    ok("api.source-selected."+a.module,old.providers[a.module].source.git_blob===a.source.pin.git_blob);
    for(const d of a.declarations){
      ok("api.whole-declaration."+a.module+"."+d.name,D(a.source.body,d.name)===d.body);
      apiMap.set(a.module+"."+d.name,d.body);
    }
  }
  for(const m of Object.values(I.selected))for(const n of publicNames(m.source.body))apiMap.set(m.module+"."+n,D(m.source.body,n));
  apiMap.set("P196.Direct196Overflow.BTwoFourteenFourteenSeventeenNineSixth.previous_two_fourteen_fourteen_seventeen_nine_sixth",D(I.baseline.source.body,"previous_two_fourteen_fourteen_seventeen_nine_sixth"));
  for(const c of I.expectedCalls){
    ok("binding.source."+c.name,I.selected[c.source].source.body.includes(c.fragment));
    ok("binding.api."+c.name,apiMap.has(c.module+"."+c.api));
  }
  const bt=String.fromCharCode(96);
  ok("private-namespace.exact",core.includes("let supplier := "+bt+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&core.includes("let space := "+bt+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  const ten=I.apis.find(a=>a.module==="P196.Direct196Overflow.BTenEighteenZeroNineReturn");
  for(const n of ["growing_emission","growing_next_cut"])ok("private-exact."+n,D(ten.source.body,n).startsWith("private theorem "+n));
  ok("core.width-q-normalized",core.includes("change nextWidth q K=n at next\n  change carry q K=1 at one"));
  ok("core.current-six-reflection",core.includes("have six : n=6")&&core.includes("n-1-1=4")&&core.includes("current1,current4"));
  ok("core.actual-clock-derived",core.includes("actual_width_four_positive (t-1) K e")&&core.includes("have clock2 : 2≤t := by omega"));
  ok("core.full-tail.physical-terminal",core.includes("actual_overflowTail q K 1 5")&&core.includes("show K-1+1=K")&&core.includes("tailOutput,q0,low1"));
  ok("core.sixth.reverse.index",core.includes("show K-1-5=K-6")&&core.includes("z=(q 5+k)/10"));
  ok("core.sixth.cut.true",core.includes("actualState K (columnSum e K) 6=")&&core.includes("Int.ofNat ((columnSum e K 5+k)%10),true"));
  ok("core.neutral9-both-ports",core.includes("s=0 ∧ z=1 ∧ k=1")&&core.includes("[10,6+9*p,1+9*a,7+9*r,2,9]")&&core.includes("carry (columnSum e K) 6=0"));
  const balanceSites=[[1,1,6,1],[2,6,1,"p"],[3,1,7,"a"],[4,7,2,"r"]];
  for(const [i,A,B,p] of balanceSites){
    ok("math.balance-base."+i,A+B===[7,7,8,9][i-1]&&1<=B&&B<=8&&i<6);
    ok("math.reverse-index."+i,6-i+1===7-i&&core.includes("K-"+i+"+1"));
  }
  const width=I.selected.width.source.body;
  for(let K=6;K<=10;K++){
    const i=K-6;
    ok("width.reflection-index."+K,K-1-i===5&&width.includes("show K-1-"+i+"=5"));
  }
  const forms=[[10,0],[6,9],[1,9],[7,9],[2,0]];
  forms.forEach(([a,b],j)=>ok("width.no-reflected-nine."+String(j+6),b===0?a!==9:(9-a)%b!==0));
  ok("width.odd-center",11-1-5===5&&9%2===1&&width.includes("ad.2.2.2.2 5"));
  ok("width.carry-collision",12-6===6&&width.includes("show K-6=6")&&width.includes("low6,k1"));
  ok("width.final-shift",width.includes("have wideK : 13≤K")&&width.includes("width,roomK")&&header(width,"actual_one_seven_seven_eight_nine_twelve_width").endsWith("14≤n"));
  const evidence=Object.fromEntries(I.official.map(x=>[x.name,x.body]));
  ok("tactic.official-rw-close",evidence.officialTacticsBody.includes("try (with_reducible rfl)"));
  ok("tactic.official-sequential",evidence.officialBuiltinBody.includes("partial def evalSepTactics"));
  ok("tactic.numeric-div-reduction",evidence.officialWhnfBody.includes(bt+bt+"Nat.div => reduceBinNatOp Nat.div a1 a2"));
  ok("tactic.selected-remaining-goal-combinator",core.includes(after)&&!core.includes(before));
  const basePeer=JSON.parse(I.baseline.peerReport.body);
  ok("baseline.closed-distinct-peer",basePeer.status==="PASS_SOURCE_API_REVIEW_UNCOMPILED"&&basePeer.actual_checks.passed===335&&basePeer.actual_checks.failed===0);
  ok("baseline.peer-exact-source",eq(basePeer.selected.source,I.baseline.source.pin));
  ok("baseline.peer-reused-not-reexecuted",I.scope.accepted_proof_replays===0&&I.scope.old_inverse_or_graph_enumerations===0);
  return {schema:"p196.env17789.independent-whole-source-api-check.v1",status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_API":"REVIEW_CHECK_FAILURE",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:I.scope,qualification:"JavaScript static/source/API/metadata checks only. No Lean elaboration, native execution, provider replay, object acquisition, or old graph/inverse enumeration."};
}
return review(I);
