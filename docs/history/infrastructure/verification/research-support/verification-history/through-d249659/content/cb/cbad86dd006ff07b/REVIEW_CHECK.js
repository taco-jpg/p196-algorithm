return function review(input,H,getDecl) {
  const checks=[];
  const norm=s=>s.replace(/\s+/g," ").trim();
  const test=(name,ok)=>checks.push({name,pass:!!ok});
  const compact=s=>s.replace(/\s+/g,"");
  const withoutComments=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const queries=(s,ns)=>[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
  for(const m of input.modules) {
    for(const kind of ["source","full","imported"]) {
      test(m.module+" "+kind+" exact bytes",samePin(H.pin(m[kind].body),m[kind].pin));
      test(m.module+" "+kind+" no proof escape",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b|debug\.skipKernelTC/.test(withoutComments(m[kind].body)));
      test(m.module+" "+kind+" ordered axiom queries",JSON.stringify(queries(m[kind].body,m.namespace))===JSON.stringify(m.queries));
    }
    test(m.module+" source namespace",m.source.body.includes("namespace "+m.namespace));
    test(m.module+" literal audit example count",(m.full.body.match(/^example\b/gm)||[]).length===m.contracts.length);
    test(m.module+" imported audit has no substitute proof",!/^example\b|^(?:theorem|def|axiom)\b/m.test(m.imported.body));
    for(const c of m.contracts) {
      const d=getDecl(m.source.body,c.short),cut=d.indexOf(":="),head=d.slice(0,cut).replace(/^(?:theorem|def)\s+\S+\s*/,"");
      test(c.name+" source full public type",norm(head)===norm(c.header));
      if(c.kind==="theorem") {
        test(c.name+" literal complete audit type",norm(m.full.body).includes("example "+norm(c.header)+" :="));
      } else {
        test(c.name+" source complete predicate",norm(d.slice(cut+2))===norm(c.body));
        test(c.name+" audit complete predicate",compact(m.full.body).includes("=("+compact(c.body)+"):=rfl"));
      }
    }
  }
  for(const item of input.plans) {
    const p=JSON.parse(item.body),nodes=Object.keys(p.graph),order=p.topological_order;
    test(item.name+" exact plan bytes",samePin(H.pin(item.body),item.pin));
    test(item.name+" actual node count",nodes.length===p.node_count);
    test(item.name+" topological node identity",order.length===nodes.length&&new Set(order).size===nodes.length&&order.every(x=>x in p.graph));
    const pos=Object.fromEntries(order.map((x,j)=>[x,j]));
    let edges=0,valid=true;
    for(const n of nodes) for(const q of p.graph[n]) if(q.startsWith("P196.")) {edges++;valid&&=q in pos&&pos[q]<pos[n];}
    test(item.name+" complete acyclic project edges",valid&&edges===p.project_import_edges);
    const rows=[...Object.values(p.providers||{}),...Object.values(p.pending_providers||{}),...(Array.isArray(p.targets)?p.targets:Object.values(p.targets||{}))];
    test(item.name+" literal row module partition",new Set(rows.map(x=>x.module)).size===nodes.length&&rows.every(x=>x.module in p.graph));
    for(const m of input.modules) {
      const r=rows.find(x=>x.module===m.module); if(!r)continue;
      const src=m.source.pin;
      test(item.name+" "+m.module+" selected source binding",samePin(r.source,src));
      const imports=[...m.source.body.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
      test(item.name+" "+m.module+" complete source imports",JSON.stringify(imports)===JSON.stringify(r.imports));
      test(item.name+" "+m.module+" no invented object",!r.object);
    }
    for(const [target,c] of Object.entries(p.minimal_target_closures||{})) {
      const reach=new Set();function walk(n){if(reach.has(n))return;reach.add(n);for(const q of p.graph[n]||[])if(q.startsWith("P196."))walk(q);}
      walk(target); let e=0;for(const n of reach)e+=(p.graph[n]||[]).filter(x=>x.startsWith("P196.")).length;
      test(item.name+" "+target+" minimal closure",reach.size===(c.node_count??c.nodes)&&e===(c.project_import_edges??c.project_edges)&&(c.modules??c.nodes).length===reach.size&&(c.modules??c.nodes).every(x=>reach.has(x)));
    }
  }
  for(const a of input.apis) {
    test(a.module+" original source binding",samePin(H.pin(a.source.body),a.source.pin));
    for(const d of a.declarations) test(a.module+"."+d.name+" literal original declaration",getDecl(a.source.body,d.name)===d.body);
  }
  test("original older-return source exact bytes",samePin(H.pin(input.oldR.body),input.oldR.pin));
  const old=input.oldR.body,newR=input.modules.find(x=>x.module.endsWith("BNineNineFifteenSelectedSecondOlderReturn")).source.body;
  const oldD=getDecl(old,"NineNineFifteenSelectedOlderAt").split(":=")[1];
  const newD=getDecl(newR,"NineNineFifteenSelectedSecondOlderAt").split(":=")[1];
  test("NineNineFifteen entire old predicate retained",norm(newD).startsWith(norm(oldD)+" ∧"));
  const first=input.modules.find(x=>x.module.endsWith("BTwoSevenEightSelectedFirstPort")).source.body;
  const cut=input.modules.find(x=>x.module.endsWith("BTwoSevenEightSelectedFourthCut")).source.body;
  const firstD=getDecl(first,"TwoSevenEightSelectedFiveAt").split(":=")[1];
  const cutD=getDecl(cut,"TwoSevenEightSelectedFourthCutAt").split(":=")[1];
  test("Fourth cut entire old first-port predicate retained",norm(cutD)===norm(firstD)+" ∧ (B=6 → b=0 → r=1)");
  return {schema:"p196.root194.first-port-independent-source-review.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"REVIEW_FINDING",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,provider_replays:0,source_changes:0,qualification:"Literal source, public-type, predicate, and dependency checks only. No Lean execution or kernel acceptance."};
};