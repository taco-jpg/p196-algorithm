return function reviewSixth15(I,H) {
  const checks=[];
  function need(ok,label,detail=null){checks.push({label,pass:!!ok,...(detail===null?{}:{detail})});}
  const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  function canon(x){return Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;}
  const ws=s=>s.replace(/\s+/g," ").trim();
  function imports(s){return s.split(/\r?\n/).filter(x=>/^import\s/.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));}
  function header(s,name){const mark="theorem "+name;const p=s.indexOf(mark);if(p<0)throw Error("missing theorem "+name);return s.slice(p+mark.length,s.indexOf(":=",p)).trim();}
  function binders(h){const a=[];let d=0,start=0;for(let i=0;i<h.length;i++){if(h[i]==="("){if(d===0)start=i+1;d++;}else if(h[i]===")"){d--;if(d===0){const g=h.slice(start,i);const c=g.indexOf(":");if(c<0)throw Error("untyped binder");a.push(...g.slice(0,c).trim().split(/\s+/));}}}if(d!==0)throw Error("unbalanced header");return a;}
  const P=JSON.parse(I.files["DEPENDENCY_PLAN.json"].text),Parent=JSON.parse(I.inherited_parent_plan.text),M=JSON.parse(I.source_packet.text);
  const fixed={
    "BCase100SixthFifteenScalar.lean":"da1b50475cbaf48b803f7ce3d2005e3bfd9b796c",
    "BCase100SixthFifteenScalar.full1.audit.lean":"4b52ef4f73f54dd01fc3ff4c89b32105f89ecab6",
    "BCase100SixthFifteenPhysical.lean":"088b5ba619f949f88acd9e29c27a7ed023680055",
    "BCase100SixthFifteenPhysical.full1.audit.lean":"aefb6ee800b5f96728bc70a276739f36c8a57184",
    "BCase100SixthFifteenScalar.imported.lean":"5819f13e68a2bd388d2db940395ca7d308bd654a",
    "BCase100SixthFifteenPhysical.imported.lean":"c0d1254d73f4bcd2f6b7e5ec1601241f9da5fd4a",
    "DEPENDENCY_PLAN.json":"7227dd25ca1dbaafbbe5a19c493e53020096babf"
  };
  need(I.schema==="p196.sixth15.distinct-peer.inputs.v1","exact input schema");
  for(const [path,f] of Object.entries(I.files)){
    need(same(H.pin(f.text),f.pin),path+" complete UTF8 identity");
    const r=M.files.find(x=>x.path===path);
    need(!!r&&["bytes","sha256","git_blob"].every(k=>r[k]===f.pin[k]),path+" author packet binding");
    if(fixed[path])need(f.pin.git_blob===fixed[path],path+" assigned exact identity");
  }
  need(H.pin(I.source_packet.text).git_blob==="daf694636776c84b3273a25caab6990ba8a90730","assigned complete source packet");
  need(H.pin(I.inherited_parent_plan.text).git_blob==="e1cd82712d54c269e5cbd1b9f1e3ee37ef006207","exact inherited parent plan");
  const specs=[
    ["BCase100SixthFifteenScalar","sixth_fifteen_scalar_impossible",39],
    ["BCase100SixthFifteenPhysical","physical_sixth_fifteen_impossible",28]
  ];
  const headers={};
  for(const [mod,name,count] of specs){
    const s=I.files[mod+".lean"].text,a=I.files[mod+".full1.audit.lean"].text,im=I.files[mod+".imported.lean"].text;
    const fq="Direct196Overflow."+mod+"."+name;
    const h=header(s,name),ah=a.slice(a.indexOf("example")+7,a.indexOf(":=",a.indexOf("example"))).trim(),bs=binders(h);
    headers[mod]={full_header:h,binder_names:bs,binder_count:bs.length};
    need(ws(h)===ws(ah),mod+" literal complete type audit");
    need(bs.length===count,mod+" complete argument count",bs.length);
    const call=a.slice(a.indexOf(":=",a.indexOf("example"))+2,a.indexOf("#print")).trim();
    need(ws(call)===fq+" "+bs.join(" "),mod+" full ordered application");
    need((s.match(/^theorem /gm)||[]).length===1,mod+" one public theorem");
    need((a.match(/^example\b/gm)||[]).length===1,mod+" one full example");
    need((s.match(/^#print axioms /gm)||[]).length===1&&s.includes("#print axioms "+name),mod+" own axiom query");
    need((a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+fq),mod+" full-audit axiom query");
    need(im==="import P196.Direct196Overflow."+mod+"\n#print axioms "+fq+"\n",mod+" separate imported full endpoint query");
    need(!/\b(sorry|admit|axiom|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),mod+" no placeholder/custom axiom/native_decide token");
    need(s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"),mod+" explicit elaboration settings");
    const module="P196.Direct196Overflow."+mod,row=P.pending_providers[module]||P.targets.find(x=>x.module===module);
    need(!!row&&same(imports(s),row.imports)&&same(imports(s),P.graph[module]),mod+" actual imports match plan and graph");
    need(row.status==="SOURCE_ONLY_UNCOMPILED"&&row.full_theorem_count===1&&row.definition_count===0,mod+" source-only full1/no predicate metadata");
    need(same(row.source,I.files[mod+".lean"].pin)&&same(row.audit,I.files[mod+".full1.audit.lean"].pin)&&same(row.imported_audit,I.files[mod+".imported.lean"].pin),mod+" source/full/imported tuple");
    need(same(row.theorem_endpoints,[fq]),mod+" exact endpoint");
  }
  const mods=Object.keys(P.providers),nodes=Object.keys(P.graph),std=new Set(P.standard_roots),rank=new Map(P.topological_order.map((m,i)=>[m,i]));
  need(mods.length===124,"124 inherited providers");
  need(Object.keys(P.pending_providers).length===1&&P.targets.length===1,"one pending scalar plus one physical target");
  need(nodes.length===126&&P.node_count===126,"126 project nodes");
  need(rank.size===126&&P.topological_order.length===126,"unique complete topological list");
  need(same(P.standard_roots,["Lean","Std"]),"exact standard roots");
  for(const m of mods){
    need(same(P.providers[m],Parent.providers[m]),m+" literal inherited complete row");
    need(same(P.providers[m].imports,P.graph[m]),m+" inherited imports match graph");
    need(P.providers[m].object!==null&&!!P.providers[m].authority,m+" original object metadata and qualification retained");
  }
  let edges=0;
  for(const [m,ds] of Object.entries(P.graph)){
    need(rank.has(m),m+" topological member");
    need(new Set(ds).size===ds.length,m+" no duplicate imports");
    for(const d of ds){need(std.has(d)||rank.has(d),m+" resolved import "+d);if(!std.has(d)){edges++;need(rank.get(d)<rank.get(m),m+" dependency order "+d);}}
  }
  need(edges===194&&P.project_import_edges===194,"194 exact project edges");
  const reach=new Set();function visit(m){if(std.has(m)||reach.has(m))return;reach.add(m);for(const d of P.graph[m]||[])visit(d);}
  visit(P.targets[0].module);need(reach.size===126&&nodes.every(m=>reach.has(m)),"complete minimal physical-target closure");
  for(const [m,f] of Object.entries(I.called_api_sources)){
    need(same(H.pin(f.text),f.pin),m+" whole called source identity");
    need(["bytes","sha256","git_blob"].every(k=>P.providers[m].source[k]===f.pin[k]),m+" selected row source binding");
    need(same(imports(f.text),P.graph[m]),m+" actual called-source imports");
  }
  const F=I.called_api_sources["P196.Foundations.LychrelDigitSums"].text,T=I.called_api_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].text,physical=I.files["BCase100SixthFifteenPhysical.lean"].text;
  const api={
    carry_bounded:"(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1",
    folded_carry_transition:"(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
    folded_emission_no_overflow:"(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
    growing_emission:"(p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) : nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10"
  };
  for(const [name,h] of Object.entries(api))need(ws(header(name==="growing_emission"?T:F,name))===ws(h),"exact defining API "+name);
  need(ws(F).includes(ws("def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")),"Admissible .2.2.1 bounds and .2.2.2.1 symmetry projections");
  need(ws(F).includes(ws("def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10")),"exact recursive physical carry");
  need(physical.includes("let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&physical.includes("let name := \u0060Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission")&&physical.includes("Lean.mkPrivateNameCore supplier name"),"exact official private-name alias");
  for(const row of [["w","W",5],["d","W+1",5],["z","W+1",6],["y","W+1",6],["d","W+1",6],["x","W+2",6],["x","W+2",5]]){
    const [q,L,i]=row;need(physical.includes("folded_carry_transition "+q+" ("+L+") "+i),"physical reverse transition "+q+"/"+i);
  }
  for(const text of ["(room : 7≤W)","(xFar5 : carry x (W+2-5)=1)","simpa only [Nat.sub_sub,Nat.reduceAdd,xFar5] using h.symm","(carry w (W-6)) (carry z (W+1-6)) (carry y (W+1-6))","(carry z (W+1-7)) (carry y (W+1-7))","wz zy yd dx xPort zBound zy7 yd7 dx7 zFar6 yFar6 dFar6 xFar6"])need(physical.includes(text),"physical required normalization/application: "+text);

  // Exhaust only this new scalar theorem's finite independent variables.
  // All eight unbounded outputs are fixed by the displayed emission equalities.
  // The only remaining free non-bit variable zt is bounded by the public zbound.
  const count={all:0,xport:0,fz:0,fy:0,fd:0,fx:0},rows=[],stage={sixths:new Set(),z:new Set(),y:new Set(),d:new Set()};
  const maxima={zt:0,yt:0,dt:0,xt:0};let forced=true,zb=true,yb=true,db=true,xb=true;
  for(let bits=0;bits<512;bits++)for(let zt=0;zt<=15;zt++){
    const [wf6,zf6,yf6,df6,xf6,zf7,yf7,df7,xf7]=Array.from({length:9},(_,i)=>(bits>>i)&1);
    const zs=15%10+(1+Math.floor((15+wf6)/10))%10;
    const ys=(zs+1)%10+(zs+zf6)%10,ds=ys%10+(ys+yf6)%10;
    const xs=ds%10+(5+Math.floor((ds+df6)/10))%10;
    const yt=(zt+Math.floor((zs+1)/10))%10+(zt+zf7)%10;
    const dt=(yt+Math.floor(ys/10))%10+(yt+yf7)%10;
    const xt=(dt+Math.floor(ds/10))%10+(ds+df6)%10;
    count.all++;
    if(Math.floor((xs+xf6)/10)!==1)continue;
    count.xport++;stage.sixths.add(JSON.stringify({zs,ys,ds,xs,zf6,yf6,xf6}));
    forced&&=zs===7&&ys===16&&ds===13&&xs===9&&zf6===1&&yf6===1&&xf6===1;
    if(zf6!==Math.floor((zt+zf7)/10))continue;
    count.fz++;stage.z.add(JSON.stringify({zt,zf7,yt}));zb&&=yt<=11;maxima.zt=Math.max(maxima.zt,zt);maxima.yt=Math.max(maxima.yt,yt);
    if(yf6!==Math.floor((yt+yf7)/10))continue;
    count.fy++;stage.y.add(JSON.stringify({yt,yf7,dt}));yb&&=dt<=4;maxima.dt=Math.max(maxima.dt,dt);
    if(df6!==Math.floor((dt+df7)/10))continue;
    count.fd++;stage.d.add(JSON.stringify({dt,df7,df6,xt}));db&&=df6===0;xb&&=xt<=8;maxima.xt=Math.max(maxima.xt,xt);
    if(xf6!==Math.floor((xt+xf7)/10))continue;
    count.fx++;rows.push({zs,ys,ds,xs,zt,yt,dt,xt,wf6,zf6,yf6,df6,xf6,zf7,yf7,df7,xf7});
  }
  need(count.all===8192,"complete new-scalar finite-domain coverage");
  need(count.xport>0&&forced,"sixth equations and original reverse fifth force [7,16,13,9], zf6=yf6=xf6=1");
  need(count.fz>0&&zb,"reverse Z sixth plus zt<=15 gives yt<=11, including zt=9 boundary");
  need(count.fy>0&&yb,"reverse Y sixth gives dt<=4");
  need(count.fd>0&&db&&xb,"reverse D sixth gives df6=0 and xt<=8");
  need(count.fx===0,"final physical reverse X sixth contradicts xf6=1");
  need([...stage.z].some(s=>JSON.parse(s).zt===9),"neutral-nine Z boundary retained");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.sixth15.distinct-peer.actual.v1",status:failed.length?"FINDINGS_SOURCE_ONLY":"PASS_SOURCE_API_STATIC_NATIVE_PENDING",checks,passed:checks.length-failed.length,failed:failed.length,findings:failed,headers,scalar:{domain:"nine bits and zt=0..15; derived outputs uniquely fixed; not an orbit enumeration",counts:count,stage_profiles:Object.fromEntries(Object.entries(stage).map(([k,v])=>[k,[...v].map(JSON.parse)])),maxima,full_models:rows},qualifications:{Lean_executed:false,Python_executed:false,provider_object_reads:0,provider_proof_replays:0,old_inverse_layers:0,author_forward_diagnostic_reexecuted:false,all124_source_bodies_rereviewed:false}};
};
