return function reviewU1Seventh(I,H) {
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
    "BCase100SeventhThreeTwelveScalar.lean":"f1fe4b9f41fe02010e7ab6ee0320076d877698e0",
    "BCase100SeventhThreeTwelveScalar.full1.audit.lean":"909ced0799fdc6447121b0aa133ed1d731499c8e",
    "BCase100SeventhThreeTwelvePhysical.lean":"ed4e9b41b231bd1dbe2912dca87289fd47d4b8ed",
    "BCase100SeventhThreeTwelvePhysical.full1.audit.lean":"f79099bcc883184cb1068bfef42b2bbb7e494d3d",
    "BCase100SeventhThreeTwelveScalar.imported.lean":"9fd9e44754bc3fc6af78d7822e6c808fd59c34ef",
    "BCase100SeventhThreeTwelvePhysical.imported.lean":"5f0594f6b059de81a6c33ceda46018edb3dbd781",
    "DEPENDENCY_PLAN.json":"6f672be6df376831c4ee6ae2ecd457e7f2c14d16"
  };
  need(I.schema==="p196.u1-seventh.distinct-peer.inputs.v1","exact input schema");
  for(const [path,f] of Object.entries(I.files)){
    need(same(H.pin(f.text),f.pin),path+" complete UTF8 identity");
    const r=M.files.find(x=>x.git_blob===f.pin.git_blob);
    need(!!r&&["bytes","sha256","git_blob"].every(k=>r[k]===f.pin[k]),path+" author packet binding");
    if(fixed[path])need(f.pin.git_blob===fixed[path],path+" assigned exact identity");
  }
  need(H.pin(I.source_packet.text).git_blob==="e91b44c0e01e4f4d8501795d07473f61a13bafa1","assigned complete source packet");
  need(H.pin(I.inherited_parent_plan.text).git_blob==="7227dd25ca1dbaafbbe5a19c493e53020096babf","exact inherited parent plan");
  const specs=[
    ["BCase100SeventhThreeTwelveScalar","seventh_three_twelve_scalar_impossible",56],
    ["BCase100SeventhThreeTwelvePhysical","physical_seventh_three_twelve_impossible",29]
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
  const F=I.called_api_sources["P196.Foundations.LychrelDigitSums"].text,T=I.called_api_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].text,physical=I.files["BCase100SeventhThreeTwelvePhysical.lean"].text;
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
  for(const [q,L,i] of [["w","W",5],["w","W",6],["z","W+1",6],["z","W+1",7],["y","W+1",6],["y","W+1",7],["d","W+1",5],["d","W+1",6],["x","W+2",6],["x","W+2",5]])need(physical.includes("folded_carry_transition "+q+" ("+L+") "+i),"physical reverse transition "+q+"/"+i);
  for(const text of ["(room : 8≤W)","(wFifth : w 4=3)","(dFifth : d 4=14)","(dLow5 : carry d 5=1)","(xFar5 : carry x (W+2-5)=1)","simpa only [Nat.sub_sub,Nat.reduceAdd,xFar5] using h.symm","(carry z (W+1-6)) (carry z (W+1-7)) (carry z (W+1-8))","(carry y (W+1-6)) (carry y (W+1-7)) (carry y (W+1-8))","wFar6 wz6 wz7 zBound zy6 zy7 zy8 yd6 yd7 dx6 dx7","zFar6 zFar7 yFar6 yFar7 dFar6 xFar6 xPort"])need(physical.includes(text),"physical exact port/application: "+text);
  need(!imports(I.files["BCase100SeventhThreeTwelvePhysical.lean"].text).some(x=>x.includes("SixthFifteen")),"no earlier sixth15 target imported");
  need(P.parent_plan==="7227dd25ca1dbaafbbe5a19c493e53020096babf","exact literal-provider parent-plan identity");
  const counts={all:0,fw:0,fz6:0,fy6:0,fz7:0,fy7:0,fd6:0,fx6:0,xPort:0};
  const pairs=new Set(),neutral=new Set(),finalProfiles=new Set();let zpair=true,firstY=true,reverseRestriction=true,dbound=true,finalX=true;
  const maxima={zv:0,conditional_yv:0,dt:0,xt:0};
  // Complete free-variable domain: four (s,t) pairs, twelve bits, zv=0..13.
  // Every other natural output is uniquely fixed by a displayed emission.
  for(const s of [7,16])for(const t of [3,12])for(let mask=0;mask<4096;mask++)for(let zv=0;zv<=13;zv++){
    const [wf6,wf7,zf6,zf7,zf8,yf6,yf7,yf8,df6,df7,xf6,xf7]=Array.from({length:12},(_,i)=>(mask>>i)&1);
    const zs=s%10+(3+Math.floor((s+wf6)/10))%10;
    const zt=(t+Math.floor(s/10))%10+(s+wf6)%10;
    const ys=(zs+1)%10+(zs+zf6)%10;
    const yt=(zt+Math.floor((zs+1)/10))%10+(zt+zf7)%10;
    const yv=(zv+Math.floor((zt+Math.floor((zs+1)/10))/10))%10+(zv+zf8)%10;
    const ds=ys%10+(ys+yf6)%10;
    const dt=(yt+Math.floor(ys/10))%10+(yt+yf7)%10;
    const xs=(ds+1)%10+(14+Math.floor((ds+df6)/10))%10;
    const xt=(dt+Math.floor((ds+1)/10))%10+(ds+df6)%10;
    counts.all++;
    if(wf6!==Math.floor((t+wf7)/10))continue;counts.fw++;
    zpair&&=zs===10&&zt===10;pairs.add(JSON.stringify({s,t,zs,zt}));
    if(zf6!==Math.floor((zt+zf7)/10))continue;counts.fz6++;
    firstY&&=zf6===1&&ys===2&&yt===1+zf7;
    if(yf6!==Math.floor((yt+yf7)/10))continue;counts.fy6++;
    firstY&&=yf6===0&&ds===4;
    if(zf7!==Math.floor((zv+zf8)/10))continue;counts.fz7++;
    if(zf7===1){reverseRestriction&&=yv<=8;maxima.conditional_yv=Math.max(maxima.conditional_yv,yv);if(zv===9)neutral.add(JSON.stringify({zv,zf8,yv}));}
    if(yf7!==Math.floor((yv+yf8)/10))continue;counts.fy7++;
    if(zf7===1)reverseRestriction&&=yf7===0;
    dbound&&=dt<=4;maxima.dt=Math.max(maxima.dt,dt);
    if(df6!==Math.floor((dt+df7)/10))continue;counts.fd6++;
    finalX&&=df6===0&&xs===9&&xt<=8;maxima.xt=Math.max(maxima.xt,xt);maxima.zv=Math.max(maxima.zv,zv);
    if(xf6!==Math.floor((xt+xf7)/10))continue;counts.fx6++;
    finalX&&=xf6===0;finalProfiles.add(JSON.stringify({zs,zt,ys,yt,ds,dt,xs,xt,xf6}));
    if(Math.floor((xs+xf6)/10)!==1)continue;counts.xPort++;
  }
  need(counts.all===229376,"complete new u1 scalar finite domain");
  need(counts.fw>0&&zpair&&pairs.size===4,"all four sixth/seventh cases force Z6=Z7=10");
  need(counts.fy6>0&&firstY,"same reverse-sixth constraints force Y6=2,D6=4");
  need(counts.fz7>0&&counts.fy7>0&&reverseRestriction,"reverse-seventh implication retains Z8=9 and gives Yfar7=0 when Zfar7=1");
  need(neutral.size>0,"neutral-nine eighth boundary retained");
  need(dbound&&maxima.dt===4,"both Zfar7 branches yield D7<=4");
  need(counts.fx6>0&&finalX,"X6=9,X7<=8,reverse-sixth X=0");
  need(counts.xPort===0,"original X reverse fifth one is impossible");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.u1-seventh.distinct-peer.actual.v1",status:failed.length?"FINDINGS_SOURCE_ONLY":"PASS_SOURCE_API_STATIC_NATIVE_PENDING",checks,passed:checks.length-failed.length,failed:failed.length,findings:failed,headers,scalar:{domain:"four (s,t) pairs, twelve bits, zv=0..13; all other outputs derived; no old profiles or actual orbit evaluated",counts,pairs:[...pairs].map(JSON.parse),neutral_boundary:[...neutral].map(JSON.parse),final_profiles:[...finalProfiles].map(JSON.parse),maxima},qualifications:{Lean_executed:false,Python_executed:false,provider_object_reads:0,provider_proof_replays:0,old_inverse_layers:0,prior_sixth15_scalar_reexecuted:false,consumer_peer_not_duplicated:true}};
};
