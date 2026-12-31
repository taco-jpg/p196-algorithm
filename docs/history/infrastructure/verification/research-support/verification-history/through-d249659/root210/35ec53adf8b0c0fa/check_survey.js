function run(I) {
  const H = new Function(I.hash_code)();
  const decl = new Function("return " + I.declaration_code)();
  const checks = [];
  const check = (name, condition) => checks.push({name, pass: !!condition});
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const pin = (rec, name) => {
    const p=H.pin(rec.body);
    check(name+":git",p.git_blob===rec.pin.git_blob);
    check(name+":sha256",p.sha256===rec.pin.sha256);
    check(name+":bytes",p.bytes===rec.pin.bytes);
  };
  function literalRows(src,name) {
    const d=decl(src,name), start=d.indexOf("[",d.indexOf(":="));
    let depth=0,end=-1;
    for(let i=start;i<d.length;i++) { if(d[i]==="[")depth++; if(d[i]==="]" && --depth===0){end=i+1;break;} }
    if(start<0||end<0)throw Error("literal rows");
    return JSON.parse(d.slice(start,end));
  }
  pin(I.cycle_source,"cycle_source"); pin(I.cycle_witness,"cycle_witness");
  const sourceRows=literalRows(I.cycle_source.body,"cycleRows");
  const witness=JSON.parse(I.cycle_witness.body);
  check("literal-source-200-rows",sourceRows.length===200);
  check("literal-source-input",same(sourceRows,I.cycle_rows));
  check("original-witness-input",same(witness.cycle,I.cycle_rows));
  check("one-repeated-endpoint",same(sourceRows[0],sourceRows[199]));
  const rows=sourceRows.slice(0,-1);
  check("199-distinct",new Set(rows.map(JSON.stringify)).size===199);
  check("seven-columns",rows.every(r=>r.length===7));
  check("original-local-only-qualification",witness.qualification.includes("No actual-orbit cycle"));
  const sources=new Map(), r94Endpoints=[];
  const acceptedByRun=new Map();
  for(const s of I.r94_schedulers) {
    pin(s,"scheduler:"+s.pin.git_blob);
    const j=JSON.parse(s.body);
    check("scheduler-integrity:"+j.run_id,j.global_integrity_confirmed===true);
    acceptedByRun.set(String(j.run_id),new Set(j.accepted_modules));
  }
  check("cohort18",acceptedByRun.get("52931021702").size===18);
  check("cohort13",acceptedByRun.get("52939978500").size===13);
  for(const rec of I.r94) {
    pin(rec.source,"source:"+rec.module); pin(rec.audit,"audit:"+rec.module); pin(rec.receipt,"receipt:"+rec.module);
    const r=JSON.parse(rec.receipt.body);
    check("original-passed:"+rec.module,r.status==="passed"&&r.same_object_preserved===true);
    check("original-cohort:"+rec.module,acceptedByRun.get(String(r.run_id)).has(rec.module));
    check("no-provider-rerun:"+rec.module,r.accepted_dependency_rebuilds===0&&r.accepted_dependency_replays===0);
    check("original-source:"+rec.module,r.source.blob===rec.source.pin.git_blob&&r.source.bytes===rec.source.pin.bytes&&r.source.sha256===rec.source.pin.sha256);
    check("original-audit:"+rec.module,r.imported_audit_source.blob===rec.audit.pin.git_blob&&r.imported_audit_source.bytes===rec.audit.pin.bytes&&r.imported_audit_source.sha256===rec.audit.pin.sha256);
    const prints=[...rec.audit.body.matchAll(/^#print axioms ([^\s]+)\s*$/gm)].map(m=>m[1]);
    check("full-audit-query-order:"+rec.module,same(prints,r.endpoints));
    const publicNames=[...rec.source.body.matchAll(/^theorem\s+([^\s:(]+)/gm)].map(m=>m[1]);
    check("public-theorem-coverage:"+rec.module,same(publicNames,r.endpoints.map(n=>n.split(".").pop())));
    for(const endpoint of r.endpoints) {
      const name=endpoint.split(".").pop(),d=decl(rec.source.body,name),k=d.search(/\s:=/);
      check("literal-public-header:"+endpoint,k>0&&I.r94_declarations.some(x=>x.endpoint===endpoint&&x.header===d.slice(0,k).trim()));
      r94Endpoints.push(endpoint);
    }
    sources.set(rec.source.pin.git_blob,rec.source.body);
  }
  check("31-original-modules",I.r94.length===31);
  check("78-public-endpoints",r94Endpoints.length===78);
  for(const rec of I.r95) {
    pin(rec.source,"source:"+rec.label);pin(rec.receipt,"receipt:"+rec.label);
    const r=JSON.parse(rec.receipt.body);
    check("original-accepted:"+rec.label,r.accepted===true&&r.status==="COMPILE_REPLAY_FULL_AUDIT_PASS");
    check("source-pin:"+rec.label,same(r.source,rec.source.pin));
    check("three-original-stages:"+rec.label,r.stages.length===3&&r.stages.every(s=>s.returncode===0&&s.status==="PASS"&&!s.timed_out));
    check("original-providers-not-rerun:"+rec.label,r.accepted_provider_builds===0&&r.accepted_provider_replays===0);
    sources.set(rec.source.pin.git_blob,rec.source.body);
  }
  const starts=(r,p)=>p.every((x,i)=>r[i]===x);
  const satisfies=(x,r)=>r.op==="le"?x<=r.value:r.op==="ge"?x>=r.value:x===r.value;
  function violates(row,rule) {
    if(rule.kind==="false")return true;
    if(rule.index>=row.length)return null;
    const v=satisfies(row[rule.index],rule);
    return rule.kind==="excluded_when"?v:!v;
  }
  const comparisons=I.catalog.map(c=>{
    const d=decl(sources.get(c.source),c.endpoint);
    const h=d.slice(0,d.search(/\s:=/));
    check("qualified-actual-contract:"+c.endpoint,h.includes("Canonical")&&!c.endpoint.startsWith("supplied_"));
    const matches=rows.flatMap((row,index)=>c.prefixes.some(p=>starts(row,p))?[{index,row,violates:violates(row,c.rule)}]:[]);
    const successors=I.forward_successors.flatMap((row,index)=>c.prefixes.some(p=>starts(row,p))?[{index,row,violates:violates(row,c.rule)}]:[]);
    return {endpoint:c.endpoint,source:c.source,min_width:c.min_width,clock:c.clock,rule:c.rule,matches,forward_successors:successors};
  });
  check("24-qualified-caps",comparisons.length===24);
  check("only-one-prefix-overlap",comparisons.flatMap(x=>x.matches).length===1);
  const overlap=comparisons.flatMap(x=>x.matches.map(m=>({endpoint:x.endpoint,...m})));
  check("literal-overlap136",same(overlap,[{endpoint:"actual_five_seven_nine_nine_fifth_le_twelve",index:136,row:[5,7,9,9,11,17,17],violates:false}]));
  check("zero-coefficient-rejections",comparisons.every(x=>x.matches.every(m=>m.violates!==true)));
  check("zero-forward-successor-cap-overlap",comparisons.every(x=>x.forward_successors.length===0));
  const n47=I.r95.find(x=>x.label==="Native47"),n48=I.r95.find(x=>x.label==="Native48");
  check("native47-all-four-supplied-interfaces",JSON.parse(n47.receipt.body).endpoints.length===4&&JSON.parse(n47.receipt.body).endpoints.every(x=>/EarlierWitness|EarlierHistory|SameGrowingFour/.test(x.raw_type)));
  check("native48-only-five-finite-equalities",JSON.parse(n48.receipt.body).endpoints.length===5&&JSON.parse(n48.receipt.body).endpoints.every(x=>x.raw_type.includes("prefixPredecessors")&&!x.raw_type.includes("False")));
  const n32=I.r95.find(x=>x.label==="Native32");
  check("native32-no-unconditional-return-exclusion",JSON.parse(n32.receipt.body).endpoints.every(x=>!x.raw_type.trim().endsWith("False")));
  const owner=I.comments.find(x=>x.id===8250859570).body;
  check("owner-explicit-conditional-boundary",owner.includes("cannot be transferred to an arbitrary")&&owner.includes("[2,14,11,17]"));
  return {schema:"p196-existing-cycle-cap-survey-result-v1",status:checks.every(x=>x.pass)?"PASS_BOUNDED_REUSE_SURVEY_NO_APPLICABLE_CUT":"CHECK_FAILED",
    checked:checks.length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),checks,
    original_cycles:199,root94_modules:31,root94_public_endpoints:78,root95_modules:I.r95.length,
    qualified_cap_contracts:comparisons.length,comparisons,overlap,
    interpretation:"No catalogued accepted unconditional cap rejects a cycle row. This is a bounded source/receipt survey, not a global absence or actual-occurrence claim.",
    no_actions:{lean_invocations:0,provider_proof_replays:0,inverse_evaluations:0,orbit_evaluations:0,table_recomputations:0,raw_object_acquisitions:0,ref_changes:0}};
}
return run;
