"use strict";
function verifyFirstZeroIncoming(input, U) {
  if (!U) throw new Error("Pass the exact P196RawDataBytes utility pinned in the complete input.");
  const checks=[];
  function ck(name, pass, detail) {
    checks.push({name,pass:!!pass,detail:detail===undefined?null:detail});
    if (!pass) throw new Error("FAIL: "+name);
  }
  function ident(s){return U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function idok(raw,expected){return same(ident(raw),expected);}
  function imports(s){return [...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);}
  function publicHeader(s){
    const m=/^theorem ([A-Za-z0-9_]+)\n/m.exec(s);
    if(!m)throw new Error("Missing public theorem");
    const e=s.indexOf(" := by",m.index);
    if(e<0)throw new Error("Missing full theorem boundary");
    return s.slice(m.index,e);
  }
  function caller(h){
    let p=0,b=0;
    for(let i=h.indexOf("\n");i<h.length;i++){
      const c=h[i];
      if(c==="(")p++;else if(c===")")p--;
      else if(c==="[")b++;else if(c==="]")b--;
      if(c===":"&&p===0&&b===0)return h.slice(h.indexOf("\n"),i);
    }
    throw new Error("Caller boundary");
  }
  function terms(line){return line.slice(line.indexOf("⟨")+1,line.lastIndexOf("⟩")).split(",").map(x=>x.trim());}
  function applyStage(before,s) {
    if(before.slice(s.position,s.position+s.old.length)!==s.old)throw new Error("Positioned old span");
    return before.slice(0,s.position)+s.new+before.slice(s.position+s.old.length);
  }
  ck("complete input schema",input.schema==="p196-first00-incoming-complete-input-v1");
  ck("byte utility exact",idok(input.byte_utility.raw,input.byte_utility.identity));
  ck("byte utility selected",input.byte_utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const artifacts=new Map(input.artifacts.map(x=>[x.role,x]));
  const api=JSON.parse(artifacts.get("api").body),types=JSON.parse(artifacts.get("types").body),closure=JSON.parse(artifacts.get("closure").body);
  ck("scope two full endpoints",api.modules===2&&api.endpoints===2&&api.explicit_arguments===27);
  ck("full arities",same(api.targets.map(x=>x.arity),[9,18]));
  ck("source only",api.status==="SOURCE_ONLY_UNCOMPILED"&&closure.runtime===null&&closure.base===null);
  ck("all full sources materialized",input.sources.length===54);
  const sources=new Map();
  for(const s of input.sources){
    ck("source exact "+s.module,idok(s.body,{bytes:s.bytes,computed_git_blob:s.computed_git_blob,sha256:s.sha256}));
    ck("source imports "+s.module,same(imports(s.body),s.imports));
    if(sources.has(s.module))throw new Error("Duplicate module "+s.module);
    sources.set(s.module,s);
  }
  ck("all artifacts exact",input.artifacts.every(x=>idok(x.body,x.identity)));
  ck("complete inverse exact",idok(input.inverse.raw,input.inverse.identity));
  const inv=JSON.parse(input.inverse.raw);
  ck("seven full creation pairs",inv.creation_pairs.length===7);
  for(const p of inv.creation_pairs){
    ck("creation full bytes "+p.path,idok(p.before,p.before_identity)&&idok(p.after,p.after_identity));
    ck("creation forward and inverse "+p.path,applyStage(p.before,p.forward)===p.after&&applyStage(p.after,p.inverse)===p.before);
    const a=input.artifacts.find(x=>x.path===p.path);
    ck("creation materialization "+p.path,!!a&&a.body===p.after);
  }
  ck("five exact header/constructor transforms",inv.transforms.length===5);
  for(const t of inv.transforms){
    ck("derivation "+t.name,idok(t.before,t.before_identity)&&idok(t.after,t.after_identity)&&applyStage(t.before,{position:t.position,old:t.old,new:t.new})===t.after&&applyStage(t.after,t.inverse)===t.before);
  }
  const initial=inv.inherited_initial_segment;
  ck("bounded inherited triple initialization",initial.before.split(initial.exact_change.old).length===2&&initial.before.replace(initial.exact_change.old,initial.exact_change.new)===initial.after);
  const donor=sources.get("P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveNineEightIncoming");
  const helper=donor.body.slice(donor.body.indexOf("private theorem same_nongrowing_cell_balance"),donor.body.indexOf("\ntheorem five_two"));
  ck("complete literal helper",helper===inv.literal_helper.complete_body&&idok(helper,inv.literal_helper.identity));
  const gen=api.targets[0],act=api.targets[1],g=sources.get(gen.module).body,a=sources.get(act.module).body;
  ck("generic helper reuse",g.includes(helper));
  ck("generic initial reuse",g.includes(initial.after));
  for(let i=0;i<api.targets.length;i++){
    const t=api.targets[i],s=sources.get(t.module),aud=input.artifacts.find(x=>x.path===t.audit_path);
    const short=t.endpoint.slice(t.endpoint.lastIndexOf(".")+1);
    ck("complete source header "+t.module,publicHeader(s.body)===t.full_public_header);
    ck("complete audit header "+t.module,!!aud&&aud.body.includes(t.full_imported_header+" := by"));
    ck("full audit application "+t.module,aud.body.includes("exact @"+t.endpoint+"\n    "+t.explicit_arguments.map(x=>x.name).join(" ")));
    ck("full printed endpoint "+t.module,aud.body.includes("#print axioms "+t.endpoint));
    ck("source and audit API identity "+t.module,idok(s.body,t.source)&&idok(aud.body,t.audit));
    ck("complete types duplicate "+t.module,same(types.types[i].full_public_header,t.full_public_header)&&same(types.types[i].full_imported_header,t.full_imported_header)&&same(types.types[i].explicit_arguments,t.explicit_arguments));
    ck("one public theorem "+t.module,(s.body.match(/^theorem /gm)||[]).length===1&&(s.body.match(/^private theorem /gm)||[]).length===(i===0?1:0));
    ck("no new proof escapes "+t.module,!/\b(sorry|admit|native_decide|by_contra)\b/.test(s.body)&&!/^axiom\b/m.test(s.body));
    ck("uncompiled API "+t.module,t.native_result===null&&t.object===null&&t.base===null);
    ck("exact declared arity "+t.module,t.explicit_arguments.length===t.arity);
    ck("exact ordinary source options "+t.module,s.body.includes("set_option autoImplicit false")&&s.body.includes("set_option Elab.async false")&&s.body.includes("set_option maxHeartbeats 4000000"));
  }
  ck("generic nine unchanged finite edge roles",same(gen.explicit_arguments.map(x=>x.name),["u","t","U","T","hu","hWidth","hEdge","hT","hHead"]));
  ck("generic target room seven",gen.full_public_header.includes("(hT : 7 ≤ T)"));
  const parent=sources.get("P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestFirstZeroProfile");
  ck("exact actual188 parent",parent.computed_git_blob==="2223b362e1f991ccdac5739ddadc6d3596aa68c7");
  const ph=publicHeader(parent.body);
  ck("unchanged all18 actual callers",caller(ph)===caller(act.full_public_header));
  const h1=inv.transforms[0],h2=inv.transforms[1];
  ck("literal entire old return",h1.before===ph&&h2.before===h1.after&&h2.after===act.full_public_header&&h2.position===h2.before.length-3&&h2.old==="");
  const parentLine=parent.body.split("\n").find(x=>x.startsWith("  exact ⟨hPrior, hAge, hFirst, d,"));
  const currentLine=a.split("\n").find(x=>x.startsWith("  exact ⟨hPrior, hAge, hFirst, d,"));
  const pt=terms(parentLine),ct=terms(currentLine);
  ck("parent selected188 and same outer three",pt.length===191&&same(pt.slice(0,3),["hPrior","hAge","hFirst"]));
  ck("all188 retained in order",ct.length===194&&same(ct.slice(0,pt.length),pt));
  ck("three same-z appendices",same(ct.slice(pt.length),["hZCoefficients","hZLowEight","hZHighEight"]));
  const witness=["d","p","e","f","q","v","V","a","b","c","h","i","u","U","z","Z"];
  ck("same16 witnesses",same(api.parent.same_witnesses,witness)&&witness.every(x=>pt.includes(x)&&ct.includes(x)));
  ck("new selected191 exact",api.parent.selected_terms_before===188&&api.parent.selected_terms_after===191);
  ck("no new caller or selected witness",api.parent.new_caller_premises===0&&!/\bobtain\s+⟨(?:r|s),/.test(a));
  ck("same z to u direct application",a.includes("    (columnSum z Z) (columnSum u U) Z U\n    hRetained176 hRetained177 hRetained178 hRetained168 hUSeven"));
  ck("retained z canonical time",ph.includes("Canonical (orbit 196 (t-23)) z Z"));
  ck("retained u canonical time",ph.includes("Canonical (orbit 196 (t-22)) u U"));
  ck("retained physical edge",ph.includes("(∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j)"));
  ck("retained width room",ph.includes("23 ≤ U ∧")&&ph.includes("7 ≤ U ∧"));
  const target=[5,2,3,12,4,9,4],co=[2,11,1,6,2,4,12],lo=[0,0,1,0,0,0,0,1],hi=[0,1,0,0,0,0,1,0];
  ck("three exact conclusion arrays",gen.full_public_header.includes("[2,11,1,6,2,4,12]")&&gen.full_public_header.includes("[0,0,1,0,0,0,0,1]")&&gen.full_public_header.includes("[0,1,0,0,0,0,1,0]"));
  for(let i=0;i<7;i++){
    ck("displayed coefficient and low transition "+i,lo[i+1]===Math.floor((co[i]+lo[i])/10));
    ck("displayed reflected transition "+i,hi[i]===Math.floor((co[i]+hi[i+1])/10));
    ck("displayed physical balance "+i,target[i]+10*(lo[i+1]+hi[i])===2*co[i]+lo[i]+hi[i+1]);
  }
  for(let i=3;i<7;i++){
    const n=i+1;
    ck("normalized low successor "+i,g.includes("change carry u "+n+" = (u "+i+" + carry u "+i+") / 10 at hLow"+n));
    ck("normalized reflected successor "+i,g.includes("change carry u (U-"+i+") = (u "+i+" + carry u (U-"+n+")) / 10 at hHigh"+i));
    ck("normalized emission successor "+i,g.includes("change nextColumns u U "+i+" + 10 * (carry u "+n+" + carry u (U-"+i+")) ="));
    ck("actual finite bounds "+i,g.includes("have b"+i+" := hu.2.2.1 "+i+" (by omega)")&&g.includes("have bL"+n+" := carry_bounded u U hu.2.2.1 "+n+" (by omega)")&&g.includes("have bH"+n+" := carry_bounded u U hu.2.2.1 (U-"+n+") (Nat.sub_le U "+n+")"));
  }
  ck("complete graph54/80",closure.node_count===54&&closure.edge_count===80&&closure.nodes.length===54&&closure.edges.length===80);
  ck("unique complete topological order",new Set(closure.topological_order).size===54);
  const pos=new Map(closure.topological_order.map((m,i)=>[m,i]));
  for(const s of input.sources){
    const n=closure.nodes.find(x=>x.module===s.module);
    ck("graph record "+s.module,!!n&&n.source.computed_git_blob===s.computed_git_blob&&same(n.imports,s.imports));
    ck("topological dependencies "+s.module,s.imports.every(x=>x==="Std"||pos.has(x)&&pos.get(x)<pos.get(s.module)));
  }
  const graphEdges=input.sources.flatMap(s=>s.imports.filter(x=>x!=="Std").map(x=>s.module+" -> "+x)).sort();
  ck("exact graph edges",same(graphEdges,closure.edges.map(x=>x.from+" -> "+x.to).sort()));
  ck("no mixed source node",sources.get("P196Research82.Source35OriginalRowIdentification").computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
  ck("effective current d4 source",sources.get("P196Research82.Source35RetainedDonorFifth").computed_git_blob==="d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd");
  ck("effective stage15 binder repair",sources.get("P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible").computed_git_blob==="829795348d9a806c05d88c48f8745f137b978ae3");
  ck("both historical repair origins retained",input.historical_source_versions.length===2&&input.historical_source_versions.every(x=>idok(x.body,x.identity)));
  ck("aba7 native pending explicit",closure.owner82_nine.source_supplier==="aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade"&&closure.owner82_nine.status==="NATIVE_PENDING_UNTIL_ACTUAL_OWNER_ADMISSION");
  ck("zero runtime/ref/provider operations",input.operations.native===0&&input.operations.provider_intake===0&&input.operations.ref_changes===0&&input.operations.accepted_replay===0);
  return {schema:"p196-first00-incoming-author-checks-v1",status:"PASS_SOURCE_DATA_ONLY",checks_passed:checks.length,failures:0,
    scope:{sources:2,full_endpoints:2,explicit_arguments:27,closure_nodes:54,closure_edges:80,old_selected_terms:188,new_selected_terms:191,same_witnesses:16},
    qualification:"Exact source/interface/data/assembly checks only; no Lean execution, mathematical kernel acceptance, native object handoff, global occurrence or exclusion is asserted.",
    checks};
}
