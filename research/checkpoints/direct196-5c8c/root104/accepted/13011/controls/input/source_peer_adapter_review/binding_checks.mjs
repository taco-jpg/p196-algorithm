export function inspect13011Adapter(inputs, helper, pin) {
  const checks = [];
  const check = (name, passed) => checks.push({name, passed: !!passed});
  const m=JSON.parse(inputs.map),r=JSON.parse(inputs.report),meta=JSON.parse(inputs.metadata);
  const p=JSON.parse(inputs.plan),types=JSON.parse(inputs.public_types),bodies=JSON.parse(inputs.expanded_predicates);
  const source=inputs.source,audit=inputs.audit;
  const ns="Direct196Overflow.BThirteenZeroElevenReturn";
  const theoremNames=["previous_six_ten_five","previous_thirteen_zero_eleven"];
  const predicateNames=["SixTenFiveEarlierAt","ThirteenZeroElevenEarlierAt"];
  const endpoints=[...theoremNames,...predicateNames].map(n=>ns+"."+n);
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=a=>({bytes:a.bytes,sha256:a.sha256,blob:a.blob??a.git_blob});
  const count=(s,t)=>s.split(t).length-1;
  check("actual map schema",m.schema==="p196.13011.independent-source-api-peer-map.v1");
  check("actual report schema",r.schema==="p196.13011.independent-source-api-peer.v1");
  check("unchanged source/API status",m.status===r.status&&r.status==="PASS_SOURCE_API_SCOPE");
  check("independent authorship",m.source_author===r.source_author&&r.source_author==="/root"&&m.reviewer===r.reviewer&&r.reviewer==="/root/lean_environment/retained169_scope_check"&&r.independent===true);
  check("report findings are empty list",Array.isArray(r.source_findings)&&r.source_findings.length===0);
  check("map findings are empty list",Array.isArray(m.findings)&&m.findings.length===0);
  check("observed402/0 is separately recorded",r.passed===402&&r.failed===0&&same(m.observed_checks,{passed:402,failed:0,raw_array:"LOST_UNSEALED_NOT_RECONSTRUCTED"}));
  check("no surviving raw array is asserted",!("checks" in r)&&!("check_results" in r));
  check("lost raw array status preserved",r.observed_static_execution.raw_check_array_status==="LOST_UNSEALED_DURING_FUNCTIONS_RUNTIME_REPLACEMENT; NOT_RECONSTRUCTED");
  check("lost original checker status preserved",r.observed_static_execution.original_checker_working_text_status==="LOST_UNSEALED_DURING_FUNCTIONS_RUNTIME_REPLACEMENT");
  check("20 assessments with actual schema",m.assessments===20&&r.assessment_count===20&&r.assessments.length===20&&r.assessments.every((a,i)=>a.number===i+1&&a.status==="PASS_SOURCE_API_ASSESSMENT"&&Object.keys(a).sort().join("|")==="assessment|number|status|topic"&&a.topic.length>0&&a.assessment.length>0));
  check("historical local materialization remains false",m.local_materialization===false&&r.transport.local_materialization===false);
  check("all original proof/recovery actions zero",Object.values(r.execution).every(x=>x===0)&&Object.keys(r.execution).length===8);
  check("map has165 distinct payload paths",m.payload_count===165&&m.files.length===165&&new Set(m.files.map(x=>x.path)).size===165);
  check("all payload Git aliases agree",m.files.every(x=>x.blob===x.git_blob));
  const rows=Object.fromEntries(m.files.map(x=>[x.path,x]));
  const newNames=["review.json","input_metadata.json","verify_metadata.mjs"];
  check("162 original input rows",m.files.filter(x=>!newNames.includes(x.path)).length===162);
  check("three new artifacts retain physical custody",newNames.every(n=>rows[n].custody==="PHYSICALLY_CREATED_WHOLE_READBACK"));
  check("162 old input custody labels preserved",m.files.filter(x=>!newNames.includes(x.path)).every(x=>x.custody==="EXISTING_COMPLETE_BODY_FETCHED_AND_HASHED_BEFORE_RUNTIME_REPLACEMENT"));
  check("exact report map join",same(norm(m.report),pin(inputs.report))&&same(norm(rows["review.json"]),pin(inputs.report)));
  check("actual metadata schema",meta.schema==="p196.13011.independent-input-metadata.v1");
  check("metadata lists162 paths and159 bodies",meta.input_count===162&&meta.distinct_bodies===159&&Object.keys(meta.expected).length===162&&new Set(Object.values(meta.expected).map(x=>norm(x).blob)).size===159);
  check("all162 metadata/map pin joins",Object.entries(meta.expected).every(([name,pin])=>name in rows&&same(norm(pin),norm(rows[name])))&&newNames.every(n=>!(n in meta.expected)));
  check("new verifier explicitly not original",inputs.metadata_verifier.startsWith("// Newly written metadata verifier. This is NOT the lost 402-check review program.\n// Not executed by its author; running it does not reproduce or replace that review.\n"));
  check("130/131/202 original graph accounting",m.providers===130&&m.nodes===131&&m.provider_import_edges===202&&r.provider_count===130&&r.node_count===131&&r.provider_import_edges===202&&p.provider_count===130&&p.graph_count===131);
  check("full2+2 and four endpoint accounting",m.full_theorems===2&&m.predicates===2&&m.axiom_endpoints===4&&r.full_theorems===2&&r.predicate_signatures===2&&r.predicate_bodies===2&&same(r.axiom_endpoints,endpoints));
  check("whole source pin matches report/plan/map",same(pin(source),norm(r.source))&&same(pin(source),norm(p.target.source))&&pin(source).blob===m.source_git);
  check("whole audit pin matches report/plan/map",same(pin(audit),norm(r.audit))&&same(pin(audit),norm(p.target.audit))&&pin(audit).blob===m.audit_git);
  check("whole plan pin matches report/map",same(pin(inputs.plan),norm(r.dependency_plan))&&pin(inputs.plan).blob===m.plan_git);
  check("complete public type names",same(Object.keys(types),theoremNames));
  check("complete predicate names",same(Object.keys(bodies),predicateNames));
  for(const name of theoremNames) {
    check("literal full theorem header "+name,count(source,"theorem "+name+"\n"+types[name]+" := by\n")===1);
    check("literal full audit theorem assertion "+name,count(audit,"example\n"+types[name]+" :=\n  "+name+" t n d room can head")===1);
  }
  for(const name of predicateNames) {
    const marker="def "+name+" (t n : Nat) (d : Nat → Nat) : Prop :=\n";
    const st=source.indexOf(marker)+marker.length,en=source.indexOf("\ntheorem ",st);
    check("literal complete predicate body "+name,count(source,marker)===1&&en>st&&source.slice(st,en).trim()===bodies[name]);
    check("literal full audit predicate assertion "+name,count(audit,name+" t n d =\n  ("+bodies[name]+") := rfl")===1&&count(audit,"#check ("+name+" : Nat → Nat → (Nat → Nat) → Prop)")===1);
  }
  check("source four axiom endpoints",same(source.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),endpoints));
  check("audit four axiom endpoints",same(audit.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),endpoints));
  check("four examples, two signatures, two complete equalities",audit.split("\n").filter(x=>x.startsWith("example")).length===4&&audit.split("\n").filter(x=>x.startsWith("#check ")).length===2&&count(audit," := rfl")===2);
  check("current adapter exact interface",helper.includes("def verify_source_peers(C, W, exact, need):"));
  check("current adapter reads review.json",helper.includes('anchored("review.json", "report")'));
  check("current adapter validates list findings",helper.includes('isinstance(m["findings"], list)')&&helper.includes('isinstance(r["source_findings"], list)'));
  check("current adapter requires exact whole source/audit bodies",helper.includes('require(b == read("inputs/author/" + filename)'));
  check("current adapter never executes metadata verifier",!/\b(?:exec|eval|subprocess|runpy)\s*\(/.test(helper));
  check("current adapter makes no file writes",!/\.(?:write_bytes|write_text|mkdir|unlink|rename)\s*\(/.test(helper));
  check("fresh binding return distinguishes old checks",helper.includes('"original_observed_checks": {"passed": 402, "failed": 0}')&&helper.includes('"original_mathematical_peer_reexecuted": False')&&helper.includes('"original_raw_check_array_reconstructed": False'));
  return {status:checks.every(x=>x.passed)?"PASS_ADAPTER_INPUT_SCHEMA_AND_LITERAL_BINDINGS":"FAIL",
    passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,
    python_adapter_executed:false,original_mathematical_peer_reexecuted:false,
    original_raw_check_array_reconstructed:false,native_actions:0};
}
