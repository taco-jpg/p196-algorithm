function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}
function pyConstants(source){
  const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
  for(let i=0;i<ms.length;i++){
    const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();
    out[m[1]]=JSON.parse(raw);
  }
  return out;
}
function splitHeader(header){
  const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);
  if(!lead)throw Error("Missing theorem");
  const names=[];let i=lead[0].length;
  while(i<header.length){
    while(/\s/.test(header[i]||""))i++;
    if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim()};
    if(header[i]!=="(")throw Error("Unexpected binder "+i);
    const start=++i;let depth=1;
    for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
    if(depth)throw Error("Unbalanced binder");
    const body=header.slice(start,i-1),colon=body.indexOf(":");
    if(colon<1)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));
  }
  throw Error("No theorem result");
}
function runPair(before,after,stages){
  let f=before;
  for(const s of stages){
    if(gitBlob(f)!==s.before_git_blob)throw Error("Stage before "+s.label);
    if(s.occurrences!==s.positions.length)throw Error("Stage count "+s.label);
    for(const p of [...s.positions].reverse()){
      if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("Stage old "+s.label);
      f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);
    }
    if(gitBlob(f)!==s.after_git_blob)throw Error("Stage after "+s.label);
  }
  if(f!==after)throw Error("Full forward");
  let b=after;
  for(const s of [...stages].reverse()){
    if(gitBlob(b)!==s.after_git_blob)throw Error("Reverse before");
    const delta=s.new_text.length-s.old_text.length,positions=s.positions.map((p,i)=>p+i*delta);
    for(const p of [...positions].reverse()){
      if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("Inverse new "+s.label);
      b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);
    }
    if(gitBlob(b)!==s.before_git_blob)throw Error("Reverse after");
  }
  if(b!==before)throw Error("Full inverse");
  return true;
}
function verifyPositiveOldestAge(I) {
  const checks = [];
  function ok(name, pass, evidence) {
    if (!pass) throw new Error("FAIL: " + name);
    checks.push({ name, pass: true, ...(evidence === undefined ? {} : { evidence }) });
  }
  function eq(name, a, b) { ok(name, JSON.stringify(a) === JSON.stringify(b)); }
  function count(s, needle) {
    let n = 0, p = 0;
    while ((p = s.indexOf(needle, p)) !== -1) { n++; p += needle.length; }
    return n;
  }
  function imports(s) { return [...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m => m[1]); }
  function positiveDecl(s, name) {
    const start = s.indexOf("def " + name + " ");
    if (start < 0) throw new Error("missing definition " + name);
    const end = s.indexOf("\n\n", start);
    return s.slice(start, end < 0 ? s.length : end);
  }
  const by = Object.fromEntries(I.records.map(r => [r.key, r]));
  eq("seven exact deliverable records", Object.keys(by).sort(),
    ["source","audit","api","types","graph","notes","search"].sort());
  for (const r of I.records) {
    ok("exact full Git identity: " + r.key, gitBlob(r.body) === r.git_blob);
    ok("exact UTF8 byte length: " + r.key, utf8(r.body).length === r.bytes);
  }
  const s = by.source.body, audit = by.audit.body;
  const api = JSON.parse(by.api.body), types = JSON.parse(by.types.body);
  const graph = JSON.parse(by.graph.body), search = JSON.parse(by.search.body);
  const mod = "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNinePositiveOldestAge";
  const name = "actual196_ten_five_nine_nine_positive_oldest_age";
  const parentMod = "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNinePositiveFourthReturn";
  const ageMod = "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineResidueAge";
  const foundation = I.closure_sources["P196.Foundations.LychrelDigitSums"];
  const parent = I.closure_sources[parentMod], age = I.closure_sources[ageMod];
  ok("exact selected parent4b4", gitBlob(parent) === "4b4cc5bed550e858c74727d6c8747f81b7157e5c");
  ok("exact selected supplier1bfc", gitBlob(age) === "1bfc482b98aa88b317dd38761bd20362504486f0");
  ok("exact Foundation8a", gitBlob(foundation) === "8a865176625283648a8a20dd2411ed77670eb0a2");
  ok("exact raw supplier API", gitBlob(I.supplier_api_raw) === "b378329e4e813bd3e5443f816e412f6b23ad3065");
  ok("exact raw supplier type", gitBlob(I.supplier_type_raw) === "a7b63c1dbfee135b90befd4208ab98d149185ec7");
  ok("exact raw supplier audit", gitBlob(I.supplier_audit_raw) === "640064a42941d69c42f7a849b93fd595f60aaca6");
  ok("exact raw supplier peer", gitBlob(I.supplier_peer_raw) === "5d4f4d6c6da057f53318dd75734f0bd4ad356e78");
  const A = JSON.parse(I.supplier_api_raw);
  const peer = JSON.parse(I.supplier_peer_raw);
  eq("supplier peer selects exact source", peer.selected_source, api.supplier.source_git_blob);
  eq("supplier peer selects exact full audit", peer.unchanged_full_imported_audit, api.supplier.audit_git_blob);
  ok("supplier is explicitly native pending", api.supplier.native_status === "PENDING" && peer.status.includes("NATIVE_PENDING"));
  ok("parent is explicitly native pending", api.parent.native_status === "PENDING");
  eq("only two direct imports", imports(s), [parentMod, ageMod]);
  ok("exact source namespace", s.includes("\nnamespace " + mod + "\n") && s.endsWith("\nend " + mod + "\n"));
  ok("source modes explicit", s.includes("set_option autoImplicit false\nset_option Elab.async false"));
  eq("one public endpoint", [...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m => m[1]), [name]);
  eq("two support definitions", [...s.matchAll(/^def ([A-Za-z0-9_]+)/gm)].map(m => m[1]),
    ["PositiveOldestResidueAge","CanonicalFourIncomingPositiveOldestAge"]);
  ok("no admitted or axiomatic source declarations", !/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|opaque|elab|unsafe)\b/m.test(s));
  ok("no private proof or reimplemented scalar transition", !/^private theorem\b/m.test(s) && !/folded_step|growth_at|numeric196_width_bounds|mod3_nonzero/.test(s));
  const ep = api.endpoints[0], h = ep.full_public_type;
  eq("one full endpoint API", api.endpoints.length, 1);
  eq("full ten caller names", splitHeader(h).args, ["k","d","L","hk","hd","hL","h0","h1","h2","h3"]);
  eq("explicit argument count ten", ep.explicit_argument_count, 10);
  ok("complete source theorem boundary", count(s, h + " := by") === 1);
  ok("complete audit example boundary", count(audit, h.replace("theorem " + name, "example") + " := by") === 1);
  eq("audit imports only new source", imports(audit), [mod]);
  ok("audit full exact application", audit.includes("exact " + mod + "." + name + "\n    k d L hk hd hL h0 h1 h2 h3"));
  ok("source axiom print exact", count(s, "#print axioms " + name) === 1);
  ok("audit axiom print exact", count(audit, "#print axioms " + mod + "." + name) === 1);
  ok("audit check exact", count(audit, "#check " + mod + "." + name) === 1);
  eq("full types endpoint exact", types.endpoints, api.endpoints);
  eq("full types same result expansion", types.expanded_named_result, api.support_definitions.CanonicalFourIncomingPositiveOldestAge);
  eq("full types new guard exact", types.new_guard, api.support_definitions.PositiveOldestResidueAge);
  eq("full supplier result retained in API", api.inherited_full_definitions.CanonicalFourIncomingSixth, A.retained_complete_canonical_definition);
  eq("full supplier result retained in types", types.complete_supplier_canonical_result, A.retained_complete_canonical_definition);
  ok("supplier full header occurs exactly in source", count(age, api.supplier.full_public_type + " := by") === 1);
  eq("supplier API full header exact", api.supplier.full_public_type, A.endpoints[0].full_public_type);
  ok("supplier full nine input audit boundary", I.supplier_audit_raw.includes(A.endpoints[0].full_public_type.replace("theorem " + A.endpoints[0].short_name, "example") + " := by"));
  eq("supplier exact nine input order", A.endpoints[0].argument_order, ["k","d","L","hd","hL","h0","h1","h2","h3"]);
  const parentH = api.parent.full_public_type;
  ok("parent full header exact", parent.includes(parentH + " := by"));
  eq("parent exact ten inputs", splitHeader(parentH).args, splitHeader(h).args);
  const pd = api.inherited_full_definitions.CanonicalFourIncomingPositiveReturn;
  const nd = api.support_definitions.CanonicalFourIncomingPositiveOldestAge;
  ok("full parent tuple occurs exactly", count(parent, pd) === 1);
  ok("full new tuple occurs exactly", count(s, nd) === 1);
  eq("nineteen parent fields", pd.split("∧").length, 19);
  eq("twenty current fields", nd.split("∧").length, 20);
  eq("exact eight witness prefix retained", nd.slice(nd.indexOf("  ∃"),nd.indexOf("\n    Canonical")), pd.slice(pd.indexOf("  ∃"),pd.indexOf("\n    Canonical")));
  const afterRename = pd.replace("def CanonicalFourIncomingPositiveReturn (n : Nat)",
    "def CanonicalFourIncomingPositiveOldestAge (n k : Nat)");
  eq("old full tuple preserved by one appended guard", nd,
    afterRename + " ∧\n    PositiveOldestResidueAge k (columnSum a A) (columnSum b B) v A V L");
  eq("complete existing positive profile retained", api.inherited_full_definitions.PositiveOldestFourthReturn,
    I.parent_api.support_definitions.PositiveOldestFourthReturn);
  ok("existing positive profile is exact source", parent.includes(api.inherited_full_definitions.PositiveOldestFourthReturn));
  eq("new guard exact source", positiveDecl(s, "PositiveOldestResidueAge"), api.support_definitions.PositiveOldestResidueAge);
  const guard = api.support_definitions.PositiveOldestResidueAge;
  ok("three existing branch guards exact", guard.includes("carry a A = 0 → b 2 = 6 → b 3 = 17 →"));
  eq("five new guarded result conjuncts", guard.split("∧").length, 5);
  ok("full older canonical sixth result retained", guard.includes("CanonicalFourIncomingSixth (orbit 196 ((k-4)-4)) v V"));
  ok("oldest exact canonical identity retained", nd.includes("Canonical n v V") && h.includes("(orbit 196 (k-4)) k d L"));
  ok("same parent actual call once", count(s, "have hparent := actual196_ten_five_nine_nine_positive_oldest_return\n    k d L hk hd hL h0 h1 h2 h3") === 1);
  ok("same residue-age call once", count(s, "actual196_ten_four_eighteen_nine_age_at_least_twenty_six\n        (k-4) v V hv hV hv0 hv1 hv2 hv3") === 1);
  ok("same positive profile call under all guards", s.includes(":= hpositive haNG hb2 hb3"));
  ok("positive profile retained before destructuring", s.indexOf("have hpositiveRetained := hpositive") < s.indexOf(":= hpositive haNG hb2 hb3"));
  const oldNames=["ha","hb","hc","hv","haAdm","hbAdm","hcAdm","hvAdm","hAL","hda","hBA","hba","hCB","hcb","hVC","hvc","hprior","hreturn","hpositive"];
  const witnessNames=["a","A","b","B","c","C","v","V"];
  const obtain=s.match(/obtain ⟨a, A, b, B, c, C, v, V,([\s\S]*?)⟩ := hparent/);
  eq("all nineteen parent bindings in order", obtain[1].split(",").map(x=>x.trim()), oldNames);
  const finals=s.match(/  exact ⟨a, A, b, B, c, C, v, V,([\s\S]*?)⟩\n\n#print/);
  eq("all previous constructor fields and one new field", finals[1].split(",").map(x=>x.trim()),
    [...oldNames.slice(0,-1),"hpositiveRetained","hage"]);
  ok("supplier full return delivered verbatim", s.includes("exact ⟨hOlder, hTime, hk30, hWidth, hL16⟩"));
  ok("same growth fact extracted", s.includes("⟨hV, hv0, hv1, hv2, hv3, hvG, hvl1, hvl2, hvl3, hvl4,"));
  ok("Foundation nextWidth exact piecewise rule", foundation.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
  ok("same oldest growth width uses original edge", s.includes("have hVCgrow : V + 1 = C := by\n      simpa only [nextWidth, if_neg hNotZero] using hVC"));
  for (const [label,edge,bound] of [["CtoB","hCB","C ≤ B"],["BtoA","hBA","B ≤ A"],["AtoL","hAL","A ≤ L"]])
    ok("all-clock monotone width edge " + edge, s.includes("have h" + label + " : " + bound + " := by\n      unfold nextWidth at " + edge + "\n      split at " + edge + " <;> omega"));
  function linearSum(hypotheses) {
    const r={}; for (const h of hypotheses) for (const [v,n] of Object.entries(h)) r[v]=(r[v]||0)+n;
    return Object.fromEntries(Object.entries(r).filter(([,n])=>n!==0).sort(([a],[b])=>a.localeCompare(b)));
  }
  function norm(o) {return Object.fromEntries(Object.entries(o).filter(([,n])=>n!==0).sort(([a],[b])=>a.localeCompare(b)));}
  eq("universal main-time linear certificate", linearSum(I.linear_certificates.main_time.hypotheses), norm(I.linear_certificates.main_time.sum));
  eq("universal main-width linear certificate", linearSum(I.linear_certificates.main_width.hypotheses), norm(I.linear_certificates.main_width.sum));
  ok("time certificate has unchanged four-age premise", parentH.includes("(hk : 4 ≤ k)") && I.linear_certificates.main_time.equality === "oldest_time = k-4 with 4 <= k");
  eq("API exact conditional bounds", [api.strengthening.oldest_time_bound,api.strengthening.main_time_bound,api.strengthening.oldest_width_bound,api.strengthening.main_width_bound],
    ["26 ≤ k-4","30 ≤ k","15 ≤ V","16 ≤ L"]);
  eq("API three exact guards", api.strengthening.guards,
    ["carry (columnSum a A) A = 0","columnSum b B 2 = 6","columnSum b B 3 = 17"]);
  ok("no new caller or row selection", api.strengthening.caller_premises_added === 0 && api.strengthening.old_witnesses_replaced === 0);
  ok("guard explicitly native-pending rather than unconditional acceptance", api.status === "SOURCE_ONLY_NATIVE_PENDING" && api.runtime_binding === null && api.acceptance_claim === false);
  const nodes=Object.fromEntries(graph.nodes.map(n=>[n.module,n]));
  eq("complete graph count", graph.nodes.length,32);
  eq("complete edge count", graph.edges.length,54);
  eq("exact external Std", graph.external_imports,["Std"]);
  eq("graph root exact", graph.root,mod);
  eq("exact graph source set", Object.keys(I.closure_sources).sort(),Object.keys(nodes).sort());
  const graphEdges=[];
  const pos=Object.fromEntries(graph.topological_order.map((n,i)=>[n,i]));
  for(const n of graph.nodes) {
    const b=I.closure_sources[n.module];
    ok("closure identity "+n.module, gitBlob(b)===n.source_git_blob && utf8(b).length===n.bytes);
    eq("closure direct imports "+n.module,imports(b),n.direct_imports);
    ok("closure canonical path "+n.module,n.canonical_path==="lean/"+n.module.replaceAll(".","/")+".lean");
    for(const d of imports(b)) if(d.startsWith("P196.")) {
      graphEdges.push({from:n.module,to:d});
      ok("topological dependency "+n.module+" -> "+d,pos[d]<pos[n.module]);
    }
  }
  function edgeKey(e){return e.from+" -> "+e.to;}
  eq("full edge map reproduced",graphEdges.map(edgeKey).sort(),graph.edges.map(edgeKey).sort());
  for(const n of A.closure.nodes)
    ok("selected residue closure preserved "+n.module,nodes[n.module].source_git_blob===n.source_git_blob);
  eq("b5 exact existing full-return source",nodes["P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn"].source_git_blob,"b5d408f8a0363e0c9214bf73bd27c507666208b2");
  eq("aa exact existing numerical return source",nodes["P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn"].source_git_blob,"aa9491c08507011e66ab3bc598e81cdfc8b4dfde");
  eq("Research82 exact unchanged Core",nodes["P196.Research82.BWideCThreeTenThirteenEighteenCore"].source_git_blob,"f696889c0ae88ae8a4151f8c43fd56eb51baee97");
  eq("Research82 exact prior import-only Actual transport",nodes["P196.Research82.BWideCThreeTenThirteenEighteenActual"].source_git_blob,"0aa8c6361c179905e00344cc80b6d650c582af43");
  ok("unrelated new1041418 source not imported",!Object.keys(nodes).some(m=>m.includes("TenFourFourteenEighteen")));
  const inv=I.inverse,pairs=[...inv.creation_pairs,inv.parent_definition,inv.parent_header];
  eq("exact seven whole creations",inv.creation_pairs.length,7);
  for(const p of pairs) ok("complete forward/inverse "+(p.name||p.after.split("\n")[0]),runPair(p.before,p.after,p.stages));
  for(const r of I.records) eq("creation pair contains full "+r.key,inv.creation_pairs.find(p=>p.name===r.path).after,r.body);
  eq("definition inverse original exact",inv.parent_definition.before,pd);
  eq("definition inverse result exact",inv.parent_definition.after,nd);
  eq("header inverse original exact",inv.parent_header.before,parentH);
  eq("header inverse result exact",inv.parent_header.after,h);
  eq("all eleven stages",pairs.reduce((n,p)=>n+p.stages.length,0),11);
  eq("all eleven literal positions",pairs.reduce((n,p)=>n+p.stages.reduce((m,s)=>m+s.positions.length,0),0),11);
  eq("counts full stage map",inv.counts,{creation_pairs:7,correspondence_pairs:2,total_stages:11,total_positions:11});
  eq("issue505 complete snapshot count",I.issue505_comments.length,112);
  eq("bounded search scope",search.issue,505);
  const manifest=I.issue505_comments.map(c=>({id:c.id,url:c.url,created_at:c.created_at,updated_at:c.updated_at,body_git_blob:gitBlob(c.body),body_bytes:utf8(c.body).length}));
  eq("all comment body identity bindings",search.comment_identity_manifest,manifest);
  const exact=/(oldest.{0,100}(thirty|at.least.30|≥\s*30|>=\s*30)|(?:k|time|age)\s*(?:≥|>=|at least)\s*30|PositiveFourthReturn|oldest.{0,80}(?:ResidueAge|twenty.six)|positive_oldest_return)/gi;
  const hits=[];for(const c of I.issue505_comments){const m=[...c.body.matchAll(exact)];if(m.length)hits.push(c.id);}
  eq("bounded exact attachment search returns none",hits,[]);
  eq("no exact existing attachment reported",search.matches,[]);
  ok("bounded search caveat retained",search.qualification.includes("no repository-wide")||search.qualification.includes("no repository-wide".replace("no","No")));
  eq("explicit source-only scope",I.scope,{new_source_modules:1,full_endpoints:1,explicit_arguments:10,new_caller_premises:0,retained_witnesses:8,retained_parent_fields:19,current_fields:20,appended_guarded_conjuncts:5,native:false,provider:false,refs:false,new_census:false});
  return {schema:"p196-positive-oldest-age-author-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,source_git_blob:by.source.git_blob,full_endpoint_count:1,full_argument_count:10,retained_witnesses:8,retained_parent_fields:19,current_fields:20,guarded_conjuncts:5,dependency_modules:32,dependency_edges:54,inverse_stages:11,inverse_positions:11,native_execution:false,checks};
}
return verifyPositiveOldestAge(input);
