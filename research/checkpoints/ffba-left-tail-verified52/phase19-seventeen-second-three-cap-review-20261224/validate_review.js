function validateReview(I,H){
  const checks=[]; const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const p=I.packet,b=I.binding,s=p["RootEightPhaseNineteenSeventeenSecondThree.lean"],m=JSON.parse(p["manifest.json"]),d=JSON.parse(p["dependency_bindings.json"]),h=JSON.parse(p["complete_headers.json"]);
  const inspect=H.inspectLeanSource(s),tree=I.subtree.tree.filter(x=>x.type==="blob"),byTree=new Map(tree.map(x=>[x.path,x]));
  check("current source SHA",H.sha256(s)==="99f5c2531506310afef65f2c0ea73d83b44843151c8b762cdf571094c36c4a57");
  check("source UTF8 bytes",H.utf8(s).length===16912);
  check("actual commit/tree/sole parent",I.commit.sha===b.commit&&I.commit.tree.sha===b.tree&&I.commit.parents.length===1&&I.commit.parents[0].sha===b.sole_parent);
  check("four-level current prefix binding",I.chain.length===4&&I.chain[0].parent_tree===b.tree&&I.chain[3].tree===b.subtree);
  check("complete untruncated subtree",I.subtree.sha===b.subtree&&!I.subtree.truncated&&tree.length===47&&Object.keys(p).length===47);
  check("total exact author UTF8 bytes",Object.values(p).reduce((n,t)=>n+H.utf8(t).length,0)===555858&&b.utf8_bytes===555858);
  for(const row of b.actual_tree_file_readbacks){const t=p[row.path],a=byTree.get(row.path);check("current tree/content "+row.path,typeof t==="string"&&H.sha256(t)===row.sha256&&H.utf8(t).length===row.utf8_bytes&&a?.sha===row.git_blob&&a?.size===row.utf8_bytes&&a?.mode==="100644");}
  check("binding has exactly 47 unique paths",b.actual_tree_file_readbacks.length===47&&new Set(b.actual_tree_file_readbacks.map(x=>x.path)).size===47);
  for(const row of m.files){check("manifest content "+row.path,H.sha256(p[row.path])===row.sha256&&H.utf8(p[row.path]).length===row.utf8_bytes&&byTree.get(row.path)?.sha===row.git_blob);}
  check("manifest source mapping",m.source.sha256===H.sha256(s)&&m.source.git_blob===byTree.get(m.source_path)?.sha&&m.source.utf8_bytes===16912);
  check("one exact direct import",JSON.stringify(inspect.imports)===JSON.stringify(m.imports)&&inspect.imports.length===1&&inspect.imports[0]===d.direct_import.module);
  check("two exact audits",inspect.audits.length===2&&JSON.stringify(inspect.audits)===JSON.stringify(m.endpoints)&&JSON.stringify(inspect.audits)===JSON.stringify(h.audit_names));
  check("four exact private/public headers",Object.keys(inspect.declarations).length===4&&JSON.stringify(inspect.declarations)===JSON.stringify(h.source_headers));
  check("source has no admissions or alternate checker",!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|\brun_tac\b|\bby_contra\b/.test(s));
  check("fixed source options",s.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
  const coreText=p["dependency_review/evidence/accepted514_core.json"],core=JSON.parse(coreText),coreMap=new Map(core.pairs.map(x=>[x.module,x]));
  check("accepted514 exact authority",H.sha256(coreText)==="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a"&&core.pairs.length===514);
  check("twelve author accepted tuples",d.accepted514_api_tuples.length===12);
  for(const row of d.accepted514_api_tuples){const t=p[row.snapshot_path],a=coreMap.get(row.tuple.module),i=H.inspectLeanSource(t);check("accepted API "+row.tuple.module,JSON.stringify(a)===JSON.stringify(row.tuple)&&H.sha256(t)===a.source_sha256&&JSON.stringify(i.imports)===JSON.stringify(a.imports)&&byTree.get(row.snapshot_path)?.sha===row.git_blob);}
  for(const [name,headers]of Object.entries(h.additional_api_headers)){const path=Object.keys(p).find(x=>x.endsWith("/"+name));check("complete supporting headers "+name,!!path&&JSON.stringify(H.inspectLeanSource(p[path]).declarations)===JSON.stringify(headers));}
  const ap=I.api.accepted_private_target,ac=coreMap.get(ap.module);
  check("additional private target accepted tuple",JSON.stringify(ap.accepted_tuple)===JSON.stringify(ac)&&H.sha256(I.annex)===ac.source_sha256&&H.utf8(I.annex).length===18450&&JSON.stringify(H.inspectLeanSource(I.annex).imports)===JSON.stringify(ac.imports));
  check("reverse-digits private complete header",H.inspectLeanSource(I.annex).declarations["UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons"].header===ap.header);
  for(const row of I.api.macro_bindings){check("private macro resolution "+row.macro,p[row.definition_path].includes(row.definition)&&row.definition.includes(String.fromCharCode(96)+row.target_module)&&row.definition.includes(String.fromCharCode(96)+row.target_declaration)&&s.includes(row.macro));}
  for(const row of I.api.called_endpoints){check("called endpoint exact header "+row.name,H.sha256(p[row.path])===row.source_sha256&&H.inspectLeanSource(p[row.path]).declarations[row.name].header===row.header);}
  for(const row of I.api.trace_definitions){check("physical definition "+row.path,H.sha256(p[row.path])===row.source_sha256&&p[row.path].includes(row.text));}
  check("exact direct source review adopted",H.sha256(p[d.direct_import.snapshot_path])===d.direct_import.source_sha256&&H.sha256(p[d.direct_import.review_path])===d.direct_import.review_sha256&&d.direct_import.review_sha256==="ff68db070c07472fb718fd3784194d1dbac9c071e47daaea764becd6ed862405");
  for(const row of d.verified_recent_dependencies){const r=JSON.parse(p[row.receipt_path]);check("separate original receipt "+row.module,r.module===row.module&&r.source_sha256===row.source_sha256&&H.sha256(p[row.source_path])===r.source_sha256&&r.passed===true&&r.source_unchanged===true&&r.axiom_audit_passed===true&&r.steps.every(x=>x.exit_code===0)&&r.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&r.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");}
  const tokens=[
    ["full aligned fourth input","(13::3::4::a::N) 1 0"],
    ["full phase20 terminal","(hm20 : phase20Prefix W=S++[16])"],
    ["true following alignment","(hDform : D=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)"],
    ["consumed phase22 head","(hm22 : phase22Prefix D=10::C)"],
    ["same C conditional outlet","(hsecond2 : C.tail.headD 0=2 → exitCarry C.tail.tail.reverse 1=1)"],
    ["bounded actual reverse e","let e := exitCarry N.reverse 0"],
    ["bounded full first aligned word","have hWword : W=7::7::8::w::K"],
    ["true phase20 coefficient","let s := w%10+8+q"],
    ["complete phase20 residual","(digits K (w/10)++[8+exitCarry K (w/10)])"],
    ["length excludes terminal as fourth","have hSlen : 4≤S.length"],
    ["actual reverse c","let c := exitCarry (s::R).reverse 1"],
    ["actual following aligned word","have hDword : D=15::9::(11+c)::v::M"],
    ["actual second formula","have hsecond : C.tail.headD 0=2+c"],
    ["zero arm retained","by_cases hc0 : c=0"],
    ["zero arm s9","have hs_eq9 : s=9"],
    ["zero arm actual following b0","have hb0 : b=0"],
    ["zero arm third positive","have hthird : C.tail.tail.headD 0=1+f"],
    ["same third suffix carry contradiction","have hone := hsecond2 (by omega)"],
    ["original B premise","(hBword : B=12::9::9::17::J)"],
    ["actual phase25 outlet premise","(h25tail : exitCarry (Q 25).tail.reverse 0=1)"],
    ["same original trace projected","have hB := htrace.2.1.1"],
    ["same original full later trace projected","rcases htrace.2.2.1 with ⟨h18,h20,_⟩"],
    ["exact inherited third/fourth support","Q V B htrace hlater h12 h9 h99 hport h23 h25tail"],
    ["original witness fields retained","exact ⟨htrace,hlater,h23,hBword,hthree,s,R,hword,hR,hs,hcarry⟩"]
  ];
  for(const [name,token]of tokens)check("source contract "+name,s.includes(token));
  check("bounded explicit nil/short cases",s.includes("cases S with")&&s.includes("cases S1 with")&&s.includes("cases S2 with")&&s.includes("cases S3 with")&&s.includes("cases heA : Q 19 with")&&s.includes("cases A3 with"));
  return {schema:"p196-phase19-seventeen-second-three-cap-validation/v1",status:checks.every(x=>x.pass)?"PASS_STATIC_TEXT_API_AND_TREE":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Source/text/hash/API/receipt-metadata checks only. Mathematical assessment is separately stated in review.json. No Lean, proof replay, intake, object, archive, runtime, or ref action."};
}
