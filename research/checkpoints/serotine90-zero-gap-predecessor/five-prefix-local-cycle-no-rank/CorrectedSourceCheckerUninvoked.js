function checkFivePrefixLocalCycleNoRank(I,U){
  const observations=[],note=(name,pass,detail)=>observations.push({name,pass:!!pass,detail});
  const body=r=>I.pool[I.roles[r]].body;
  const s=body("source"),a=body("audit"),p=body("parent_source"),cert=body("prefix_certificate"),
    basic=body("lean_list_basic"),lemmas=body("lean_list_lemmas"),C=I.construction,
    M=JSON.parse(body("map")),R=JSON.parse(body("manual")),V=JSON.parse(body("inverse")),F=JSON.parse(body("first"));
  const identities=Object.entries(I.pool).map(([sha,x])=>{
    const r=U.rawIdentity(U.utf8Encode(x.body));return {sha,pass:r.computed_git_blob===sha&&r.computed_git_blob===x.record.computed_git_blob&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256};
  });
  note("complete15-body identity",identities.length===15&&identities.every(x=>x.pass),identities);
  const endpoint="checked_local_cycle_no_rank",ns="P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank";
  function decl(x,name){
    const token="theorem "+name,start=x.indexOf(token),split=x.indexOf(" := by",start);
    if(start<0||split<0)throw Error("Missing declaration "+name);
    const proofStart=split+" := by".length;
    const after=x.slice(proofStart).search(/\n(?:private theorem |theorem |#print |end )/);
    return {type:x.slice(start+token.length,split),proof:x.slice(proofStart,after<0?x.length:proofStart+after)};
  }
  const D=decl(s,endpoint),G=decl(s,"positive_closed_path_absent"),P=decl(s,"recorded_cycle_path");
  note("selected exact pair",I.roles.source==="98905fa8222cf17ab621313342df277a77c2e3e9"&&I.roles.audit==="2b4be529697547ca4db7cc8f55731c4ed8e66fca");
  note("single inherited certificate import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates");
  note("exact namespace and public2",s.includes("namespace "+ns+"\n")&&D.type==="\n"+C.header&&JSON.stringify(M.public_arguments)==='["tree","checked"]');
  note("generic declaration preserved",s.includes(C.generic)&&M.generic_full_declaration===C.generic);
  note("existing rank theorem one application",(G.proof.match(/\bbackPath_rank\b/g)||[]).length===1&&G.proof.includes("backPath_rank checked complete path hLookup"));
  note("same lookup determines same rank",G.proof.includes("have hsr : s=r := Option.some.inj (hs.symm.trans hLookup)")&&G.proof.includes("subst s\n    omega"));
  note("positive nonempty generic hypothesis",G.type.includes("(path : BackPath R n p p) (hn : 0<n)")&&G.type.includes("lookup tree p=none")&&G.proof.includes("| none => rfl"));
  const begin=p.indexOf("def localCycleEdges"),end=p.indexOf("\ntheorem checked_local_cycle_edges",begin);
  const edges=[...p.slice(begin,end).matchAll(/\(\[([0-9,]+)\],\[([0-9,]+)\]\)/g)].map(m=>[m[1].split(",").map(Number),m[2].split(",").map(Number)]);
  note("exact17 saved edges",edges.length===17&&JSON.stringify(edges)===JSON.stringify(C.edges)&&JSON.stringify(edges)===JSON.stringify(M.recorded_edges));
  const word=w=>"["+w.join(",")+"]";
  note("all adjacent endpoints and closed root",edges.every((e,i)=>i===16||JSON.stringify(e[1])===JSON.stringify(edges[i+1][0]))&&word(edges[0][0])==="[5,7,12,9,9]"&&word(edges[16][1])==="[5,7,12,9,9]");
  note("path header length17 and root",P.type===" :\n    BackPath (fun p q : Word => (p,q) ∈ localCycleEdges)\n      17 [5,7,12,9,9] [5,7,12,9,9]");
  note("seventeen ordered step constructors",(P.proof.match(/BackPath\.step/g)||[]).length===17);
  const memberships=edges.map((e,i)=>{
    let mem="List.Mem.head _";for(let k=0;k<i;k++)mem="List.Mem.tail _ ("+mem+")";
    const text="BackPath.step (p := "+word(e[0])+") (q := "+word(e[1])+") (n := "+(16-i)+")\n      ("+mem+")";
    return {edge:i,tail_length:16-i,membership_tails:i,pass:P.proof.includes(text)};
  });
  note("all17 exact structural membership operands",memberships.every(x=>x.pass),memberships);
  note("zero-length closed suffix",P.proof.includes("BackPath.refl [5,7,12,9,9]")&&(P.proof.match(/BackPath\.refl/g)||[]).length===1);
  note("no enumeration in path proof",!/\b(?:decide|native_decide|omega|induction|prefixPredecessors)\b/.test(P.proof));
  note("exact complete-edge bridge",D.proof.includes("List.contains_iff.mp\n      ((List.all_eq_true.mp checked_local_cycle_edges) (p,q) hEdge)")&&(D.proof.match(/\bchecked_local_cycle_edges\b/g)||[]).length===1);
  note("main invokes generic closed-path lemma exactly",D.proof.trim()===C.public_proof.trim()&&D.proof.includes("17 [5,7,12,9,9] recorded_cycle_path (Nat.zero_lt_succ 16)"));
  note("public solver and enumeration absent",!/\b(?:omega|decide|native_decide|induction|sorry|admit)\b/.test(D.proof));
  note("held Certificate rank API",cert.includes("theorem backPath_rank {tree : RankTree} {pred : Word → List Word}")&&cert.includes("(complete : ∀ p q, R p q → q ∈ pred p)")&&cert.includes("∃ s, lookup tree z = some s ∧ n + s ≤ r"));
  note("held Certificate closure API",cert.includes("theorem checkedRows_closed")&&cert.includes("(hp : lookup tree p = some r) (hq : q ∈ pred p)")&&cert.includes("∃ s, lookup tree q = some s ∧ s < r"));
  note("held BackPath constructors",cert.includes("| refl (p : Word) : BackPath R 0 p p")&&cert.includes("R p q → BackPath R n q z → BackPath R (n + 1) p z"));
  note("held List.Mem exact constructors",basic.includes("| head (as : List α) : Mem a (a::as)")&&basic.includes("| tail (b : α) {as : List α} : Mem a as → Mem a (b::as)"));
  note("held List.all and contains APIs",lemmas.includes("theorem all_eq_true {l : List α} : l.all p = true ↔ ∀ x, x ∈ l → p x")&&lemmas.includes("theorem contains_iff [BEq α] [LawfulBEq α] {a : α} {as : List α} :\n    as.contains a = true ↔ a ∈ as"));
  note("fixed List API provider identities",I.roles.lean_list_basic==="14269b0d0ed7856668d2ccd148dbeb6eef793b64"&&I.roles.lean_list_lemmas==="371fb0c02c2ffd8a52ac5eeba17a4f1a40ed32de");
  note("exact Word alias",cert.includes("abbrev Word := List Nat"));
  const as=a.indexOf("\nexample\n")+"\nexample".length,ae=a.indexOf(" := by",as);
  if(as<7||ae<0)throw Error("Missing imported audit");
  note("literal full2 imported audit",a.slice(as,ae)===D.type);
  note("exact imported application",a.includes("exact "+ns+"."+endpoint+" tree checked")&&a.startsWith("import "+ns+"\n"));
  note("source and audit axiom queries",s.includes("#print axioms "+endpoint)&&a.includes("#print axioms "+ns+"."+endpoint));
  note("first complete fixed selected bodies",F.source.body===s&&F.audit.body===a&&F.source.record.computed_git_blob===I.roles.source&&F.audit.record.computed_git_blob===I.roles.audit);
  note("complete additive inverse",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.pooled_bodies===3&&V.pairs.length===2);
  for(const pair of V.pairs){
    const b=V.pool[pair.before].body,z=V.pool[pair.after].body;
    note("both inverse directions "+pair.path,pair.offset===0&&b===""&&pair.removed===""&&pair.inserted===z&&b+pair.inserted===z&&z.slice(pair.inserted.length)===b&&U.rawIdentity(U.utf8Encode(z)).computed_git_blob===pair.after);
  }
  note("manual scope and bounded footprint",R.topics.length===13&&R.public_arguments===2&&R.path_length===17&&R.new_rank_induction===false&&(s.match(/^private theorem /gm)||[]).length===2&&(s.match(/^    omega$/gm)||[]).length===1);
  note("no new admitted terms or executable entry",!/\b(?:sorry|admit|native_decide)\b/.test(s)&&!/^axiom |^def main/m.test(s));
  note("source-only status",I.native===0&&I.prefix_enumeration===0&&I.edge_certificate_replay===0&&I.ancestor_replay===0&&M.additional_caller_premises.length===0);
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196.five-prefix-local-cycle-no-rank.source-observations.v1",
    status:failed.length?"SOURCE_COMPARISON_FAILED":"PASS_SOURCE_ONLY_UNCOMPILED",
    total:observations.length,passed:observations.length-failed.length,failed:failed.length,
    observations,failed_observations:failed,whole_body_observations:identities.length,
    native:0,prefix_enumeration:0,edge_certificate_replay:0,ancestor_replay:0};
}
