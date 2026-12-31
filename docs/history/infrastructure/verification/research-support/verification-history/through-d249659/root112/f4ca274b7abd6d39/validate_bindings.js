const checks=[],need=(p,name)=>checks.push({name,pass:Boolean(p)}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const x of I.subjects){
 const m=JSON.parse(x.map),r=JSON.parse(x.report),p=JSON.parse(x.plan),c=JSON.parse(x.contracts),raw=JSON.parse(x.checks),a=JSON.parse(x.assessments),s=x.spec;
 need(m.files.length===s.peer_files,"complete peer payload count "+s.short);
 need(p.target.module===s.module,"exact selected module "+s.short);
 need(Object.keys(p.providers).length===124&&p.node_count===125&&p.pending_provider_count===0,"old124-only graph "+s.short);
 const headers=s.short==="214126"?c.headers:c.full_public_headers,bodies=s.short==="214126"?c.predicate_bodies:{};
 need(Object.keys(headers).length===s.full&&Object.keys(bodies).length===s.predicates,"full contract counts "+s.short);
 for(const[n,h]of Object.entries(headers)){need(x.source.includes("theorem "+n+h+" := by"),"complete source header "+n);need(x.audit.includes("example"+h+" :="),"complete audit header "+n);}
 for(const[n,b]of Object.entries(bodies))need(x.audit.includes(n+" t n d = (\n"+b+") := rfl"),"complete predicate audit "+n);
 if(s.short==="214126"){
  need(r.schema==="p196.214126.independent-source-api-review.v1"&&m.schema==="p196.independent-source-review.path-map.v1","214126 schema");
  need(r.passed===749&&r.failed===0&&raw.passed===749&&raw.failed===0&&raw.checks.length===749&&raw.checks.every(q=>q.passed===true),"214126 complete original checks");
  need(Array.isArray(r.unresolved_findings)&&r.unresolved_findings.length===0&&m.unresolved_findings===0,"214126 findings list/count");
  need(Array.isArray(a)&&a.length===24&&eq(a,r.assessments)&&a.every(q=>q.verdict==="PASS"),"214126 assessments");
  need(eq(c,r.exact_public_contracts),"214126 full report contract");
 }else{
  need(r.check_count===659&&r.failure_count===0&&raw.passed===659&&raw.failed===0&&raw.checks.length===659&&raw.checks.every(q=>q.pass===true)&&eq(raw.checks,r.checks),"10150 complete original checks");
  need(Array.isArray(a.assessments)&&a.count===22&&a.assessments.length===22&&eq(a.assessments,r.mathematical_api_assessments),"10150 assessments");
  need(Array.isArray(r.findings)&&r.findings.length===0&&r.unresolved_findings===0&&r.resolved_findings.length===2,"10150 resolved finding schema");
  need(eq(c,r.public_contracts)&&r.compiler_or_checker_invoked===false&&r.old_peer_script_executed===false,"10150 source-only boundaries");
 }
 need(eq(x.audit.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)),s.endpoints),"exact audit endpoints "+s.short);
}
need(eq(JSON.parse(I.subjects[0].plan).providers,JSON.parse(I.subjects[1].plan).providers),"all124 provider records literal across pair");
need(I.helper.includes("def verify_source_peers(C, W, exact, need):"),"required helper interface");
need(!/\b(?:subprocess|os\.system|Popen|exec\(|eval\(|compile\(|write_bytes|write_text)\b/.test(I.helper),"read-only helper has no execution or file mutation call");
return{schema:"p196.214126-10150.peer-adapter-static-validation.v1",status:checks.every(x=>x.pass)?"STATIC_SCHEMA_AND_CONTRACT_PASS_PYTHON_NOT_EXECUTED":"STATIC_FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,python_executed:false,old_peer_scripts_executed:false,native_actions:0,new_mathematical_peer:false};