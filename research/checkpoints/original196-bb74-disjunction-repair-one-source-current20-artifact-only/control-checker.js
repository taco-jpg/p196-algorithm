function verifyControl(p,H){
 const rows=[],C=(label,pass)=>rows.push({label,pass:!!pass}),E=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=p.delta,o=p.old,n=p.current,m=p.manifest,t=p.catalog.sources[0];
 let x="",last=0;for(const e of d.spans){C("input span"+e.index,o.slice(e.start,e.end)===e.before&&e.start>=last);x+=o.slice(last,e.start)+e.after;last=e.end;}x+=o.slice(last);C("complete forward16",x===n&&d.spans.length===16);
 for(let i=d.spans.length-1;i>=0;i--){const e=d.spans[i],at=e.start+d.spans.slice(0,i).reduce((a,b)=>a+b.after.length-b.before.length,0);C("output span"+e.index,x.slice(at,at+e.after.length)===e.after);x=x.slice(0,at)+e.before+x.slice(at+e.after.length);}C("complete inverse",x===o);
 const fs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return new Map(a.map((v,i)=>[v[1],s.slice(v.index,a[i+1]?.index??s.length)]));},a=fs(o),b=fs(n);
 const R=s=>s.replaceAll("original196-bb74-timeout-repair-one-source-current20-artifact-only",p.prefix).replaceAll("ONE_FRESH_TIMEOUT_REPAIR_ORIGINAL_CONSUMED_SOURCE_EXCLUDED","ONE_FRESH_DISJUNCTION_REPAIR_BOTH_CONSUMED_SOURCES_EXCLUDED").replaceAll("P196_BB74_TIMEOUT_REPAIR_ONE_SOURCE_CURRENT20_CATALOG_V1","P196_BB74_DISJUNCTION_REPAIR_ONE_SOURCE_CURRENT20_CATALOG_V1").replaceAll("FFBA_ROOT_BB74_TIMEOUT_REPAIR_ONE_ADMISSIONS_V1","FFBA_ROOT_BB74_DISJUNCTION_REPAIR_ONE_ADMISSIONS_V1").replaceAll("ORIGINAL_ONE_FRESH_BB74_TIMEOUT_REPAIR_CHECKS","ORIGINAL_ONE_FRESH_BB74_DISJUNCTION_REPAIR_CHECKS");
 for(const[k,v]of a)C("function:"+k,R(v)===b.get(k));
 for(const k of["runtime","checker","limits","preservation","cohort_budget_seconds","job_timeout_seconds","read_only_route","artifact_accounting","execution_budget","provider_policy","allowed_axioms"])C("unchanged policy:"+k,E(m[k],p.oldManifest[k]));
 for(const k of["PROVIDER_SPECS","COPY_AUTHORITIES","COPY_RUNTIME","CURRENT17_COPIED_PROVIDERS","CURRENT17_EVIDENCE_PINS","CURRENT17_NATIVE_EXPECTATIONS","CURRENT17_EXPECTED_RUNTIME","CURRENT17_BASE_PROVIDER_IDENTITY"]){const rx=new RegExp("^"+k+" = json\\.loads\\(r'''[\\s\\S]*?'''\\)","m");C("literal constants:"+k,o.match(rx)[0]===n.match(rx)[0]);}
 C("original20 literal catalog",H.ident(p.providerText).git_blob==="47781ddb0fbf9c0f42140bb1ab085ad078574ce2"&&E(H.ident(p.providerText),m.provider_catalog));
 C("current source",t.source_identity.git_blob==="f3a427d6ce67df47a97ba017262a57f2b4ae0703"&&E(H.ident(t.full_source_utf8),t.source_identity));
 C("fresh scope",p.catalog.sources.length===1&&p.catalog.selected_target_dependencies.length===0&&t.native_entries===0&&t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION");
 C("closed source peer",t.source_review.PEER.git_blob==="1d36f0bf90363cfadab51df7bb9b84d23836f201");
 C("bb74 original custody",t.predecessor.source.git_blob==="bb74ce90df3360b483ac3db167bcdabd4175ba3e");
 C("ca2 later consumed custody",t.predecessor.subsequent_consumed_repair.source.git_blob==="ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df");
 C("both exclusions",["bb74ce90df3360b483ac3db167bcdabd4175ba3e","ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df"].every(z=>m.excluded_prior_source_ids.includes(z)));
 C("exact4audit34diagnostics",t.expected_audit_count===4&&t.diagnostics.lines.length===34&&E(t.diagnostics.lines,p.oldDiagnostics.lines)&&E(t.diagnostics.positions,p.oldDiagnostics.positions));
 C("554 current20 qualifications",p.held.comparison_count===554&&p.held.failures.length===0);
 C("36 typed rejections",p.fixture.negative_cases.length===36&&p.fixture.negative_cases.every(z=>z.rejected));
 C("31 exact binding fields",Object.keys(p.fixture.expected_output.files[0].binding).length===31);
 C("7 exact admission fields",Object.keys(p.fixture.expected_output.admission).length===7);
 C("controller identity",E(H.ident(n),m.controller_identity));C("catalog identity",E(H.ident(p.catalogText),m.source_catalog));
 C("prepared only",m.status==="PREPARED_INERT_DISTINCT_ROOT_CONTROL_REQUIRED");
 return{schema:"F3_CURRENT20_CONTROL_STATIC_CHECKS_V1",rows,total:rows.length,passed:rows.filter(z=>z.pass).length,failures:rows.filter(z=>!z.pass),provider_evidence_checks:p.held,typed_negative_cases:p.fixture.negative_cases,actions:{native:0,claims:0,refs:0,original_endpoint_reads:0,provider_replays:0}};
}