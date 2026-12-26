function validateK2(input,H) {
  const checks=[];
  const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,...(detail===null?{}:{detail})});};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=input.source_pin, s=input.source;
  check("current source SHA",H.sha256(s)===pin.sha256);
  check("current source Git blob",H.gitBlobOfText(s,H.utf8)===pin.git_blob);
  check("current source bytes",H.utf8(s).length===pin.bytes);
  const ins=H.inspectLeanSource(s);
  check("exact direct imports",same(ins.imports,input.direct_imports));
  check("three public audits",ins.audits.length===3);
  check("nine proof bodies",Object.keys(ins.declarations).length===9);
  check("no placeholder proof",!(/\b(?:sorry|admit|axiom)\b/.test(s)));
  check("no known reducer rewrite pattern",!(/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/.test(s)));
  check("no unavailable by_contra",!(/\bby_contra\b/.test(s)));
  check("resource options unchanged",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option Elab.async false"));
  check("19 complete support snapshots",Object.keys(input.supports).length===19);
  for(const [module,r] of Object.entries(input.supports)) {
    check(module+" source SHA",H.sha256(r.text)===r.sha256);
    check(module+" Git blob",H.gitBlobOfText(r.text,H.utf8)===r.git_blob);
    check(module+" bytes",H.utf8(r.text).length===r.bytes);
    check(module+" accepted source tuple",r.accepted_tuple.module===module&&r.accepted_tuple.source_sha256===r.sha256);
    check(module+" accepted object pin",/^[0-9a-f]{64}$/.test(r.accepted_tuple.object_sha256));
    check(module+" imports bound",same(H.inspectLeanSource(r.text).imports,r.accepted_tuple.imports));
    check(module+" original599 reachability",input.original599.accepted_context.closure.includes(module));
  }
  for(const m of ins.imports)check(m+" full direct supplier",!!input.supports[m]&&input.supports[m].direct_import===true);
  check("33 complete API contracts",input.apis.length===33);
  for(const a of input.apis) {
    const r=input.supports[a.module];
    check(a.name+" full text occurrence",!!r&&r.text.includes(a.text));
    check(a.name+" contract hash",H.sha256(a.text)===a.sha256);
    check(a.name+" exact supplier",r&&a.source_sha256===r.sha256&&a.source_git_blob===r.git_blob);
  }
  for(const a of input.macros) {
    check(a.name+" macro source",input.supports[a.module].text.includes(a.text));
    check(a.name+" macro hash",H.sha256(a.text)===a.sha256);
    const t=a.target;
    check(a.name+" private target source",input.supports[t.module].text.includes(t.text));
    check(a.name+" private target hash",H.sha256(t.text)===t.sha256);
  }
  for(const h of input.headers) {
    check(h.name+" complete header",ins.declarations[h.name]?.header===h.header);
    check(h.name+" header hash",H.sha256(h.header)===h.sha256);
    check(h.name+" audit flag",h.audited===ins.audits.includes(h.name));
  }
  check("seven complete definitions",input.definitions.length===7);
  for(const d of input.definitions) {
    check(d.name+" complete definition",s.includes(d.text));
    check(d.name+" definition hash",H.sha256(d.text)===d.sha256);
  }
  check("exact three registry endpoints",same(input.registry.endpoints.map(x=>x.name),ins.audits));
  for(const e of input.registry.endpoints)check(e.name+" registry type",ins.declarations[e.name].header===e.complete_header);
  check("five literal prior predicates",input.preservation.literal_equal&&input.preservation.original_five_predicates===input.preservation.current_five_predicates&&s.includes(input.preservation.current_five_predicates));
  check("same U equality retained",s.includes("have hUsame : U=U1 := (List.cons.inj (h45.symm.trans h45one)).2"));
  check("same K tail port retained",s.includes("have hKtailr : exitCarry (Q 43).tail.tail.reverse 0=0"));
  check("literal neutral inlet",s.includes("D=N152CarrySeparation.NeutralRunInverse.aligned P (a/10) 1"));
  check("phase40 complete terminal",s.includes("phase40AfterEleven B=C++[10]"));
  check("phase42 complete terminal",s.includes("phase42AfterTen N=L++[4]"));
  check("phase44 complete terminal",s.includes("twoFollowingResidual M=W++[16]"));
  check("nil B terminal contradiction",s.includes("have hbad : (7:Nat)=10"));
  check("L actual zero port",s.includes("have hport : exitCarry L.reverse 0=0"));
  check("W actual forward one",s.includes("exitCarry W 0=1"));
  check("W actual reverse one inlet zero outlet",s.includes("exitCarry W.reverse 1=0"));
  check("W nonempty derived",s.includes("have hWne : W≠[] := by"));
  check("all lengths retained",s.includes("B.length=C.length")&&s.includes("N.length=L.length")&&s.includes("M.length=W.length")&&s.includes("L.length=W.length"));
  const rows=input.definitions.find(x=>x.name==="EarlyTwoRows").text;
  const expected=[
    "(a=9 ∧ d=1 ∧ n=9 ∧ r=0 ∧ l=0)",
    "(a=9 ∧ d=1 ∧ n=9 ∧ r=1 ∧ l=1)",
    "(a=10 ∧ d=0 ∧ n=0 ∧ r=0 ∧ l=1)",
    "(a=10 ∧ d=1 ∧ n=1 ∧ r=0 ∧ l=2)",
    "(a=11 ∧ d=0 ∧ n=2 ∧ r=0 ∧ l=3)",
    "(a=11 ∧ d=1 ∧ n=3 ∧ r=0 ∧ l=4)"
  ];
  for(const row of expected)check("actual early row "+row,rows.includes(row));
  check("exact six-row disjunction",rows.split("∨").length===6);
  check("no K6 physical theorem applied",!s.includes("returning_phase43_six_following_sources")&&!s.includes("phase40_phase42_six_tail_complete")&&!s.includes("phase44_six_tail_complete"));
  check("template source SHA",H.sha256(input.template_source)===input.template_pin.sha256);
  check("template source Git",H.gitBlobOfText(input.template_source,H.utf8)===input.template_pin.git_blob);
  check("same accepted two imports",same(H.inspectLeanSource(input.template_source).imports,ins.imports));
  check("original599 result hash",H.sha256(input.original599_text)===input.template_pin.original_result_sha256);
  check("original599 receipt hash",H.sha256(input.receipt599_text)===input.template_pin.receipt_sha256);
  check("original599 original source",input.original599.source_sha256===input.template_pin.sha256&&input.receipt599.source_sha256===input.template_pin.sha256);
  check("original599 original object",input.original599.object_sha256===input.template_pin.accepted_tuple.object_sha256&&input.receipt599.olean_sha256===input.template_pin.accepted_tuple.object_sha256);
  check("original599 genuinely passed",input.receipt599.passed===true&&input.receipt599.axiom_audit_passed===true&&input.receipt599.steps.every(x=>x.exit_code===0));
  check("own source remains pending",pin.status==="SOURCE_ONLY_NATIVE_PENDING");
  return {schema:"p196-k2-source-data-validation/v1",execution_context:"CLOUD_V8_TEXT_ONLY",source:pin,
    status:checks.every(x=>x.pass)?"PASS_SOURCE_TEXT_HASH_API_DATA":"FAIL",
    check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,
    source_mathematics:"Author source analysis; independent full review remains Root-owned.",
    compiler_calls:0,checker_calls:0,accepted_replays:0,numerical_census:false};
}
