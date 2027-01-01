function checkGuard25ObserverStatic(I,H){
 const checks=[],ok=(name,value)=>checks.push({name,pass:!!value}),eq=(n,a,b)=>ok(n,H.equal(a,b));
 const P=JSON.parse(I.plan),OldP=JSON.parse(I.parent_plan),V=JSON.parse(I.inverse),F=JSON.parse(I.freeze),M=JSON.parse(I.manifest),S=JSON.parse(I.schema),T=JSON.parse(I.tests);
 eq("Current source identity",H.textPin(I.source),V.current);eq("Parent source identity",H.textPin(I.parent_source),V.parent);eq("Full before",I.parent_source,V.before_utf8);eq("Full after",I.source,V.after_utf8);
 let x=I.parent_source;
 for(const[i,e]of V.operations.entries()){eq("Forward region "+i,x.slice(e.offset_utf16,e.offset_utf16+e.before.length),e.before);x=x.slice(0,e.offset_utf16)+e.after+x.slice(e.offset_utf16+e.before.length);}
 eq("Whole forward",x,I.source);
 for(const[i,e]of [...V.operations].reverse().entries()){eq("Reverse region "+i,x.slice(e.offset_utf16,e.offset_utf16+e.after.length),e.after);x=x.slice(0,e.offset_utf16)+e.before+x.slice(e.offset_utf16+e.after.length);}
 eq("Whole reverse",x,I.parent_source);eq("Exactly ten regions",V.operations.length,10);
 const gate=s=>s.slice(s.indexOf(' const failure=await json("CONTROLLER_FAILURE.json"'),s.indexOf(' ok("Batch exact origin/control identities"'));
 eq("Whole literal source/type/disposition gate",gate(I.source),gate(I.parent_source).replaceAll("p196-original-guard24-","p196-original-guard25-").replaceAll("ORIGINAL_GUARD24_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD"));
 const prior=s=>s.slice(s.indexOf(" const expectedCatalogue"),s.indexOf(' const failure=await'));
 eq("All prior/control byte readers literal",prior(I.source),prior(I.parent_source));
 const readers=s=>s.slice(s.indexOf(" async function bytes("),s.indexOf(" const expectedCatalogue"));
 eq("Literal byte/JSON/stream/audit readers",readers(I.source),readers(I.parent_source));
 eq("Literal hash/UTF8 prefix",I.source.slice(0,I.source.indexOf("async function observeOriginalGuard")),I.parent_source.slice(0,I.parent_source.indexOf("async function observeOriginalGuard")));
 eq("All38 exact provider rows literal",P.providers,OldP.providers);eq("Original provider scopes literal",P.prior_scope,OldP.prior_scope);
 for(const k of ["guard23_snapshot","prior_descriptor","restoration_helper","prior_carrier_catalog","limits","runtime","global_qualification_policy"])eq("Original scope retained "+k,P[k],OldP[k]);
 eq("Separate actual24 snapshot",P.guard24_consumption_snapshot,M.guard24_consumption_snapshot);
 eq("Current counts",P.counts,M.counts);eq("Current manifest",P.manifest,H.textPin(I.manifest));eq("Current selection",P.selection,H.textPin(I.selection));eq("Current interface",P.interface,H.textPin(I.interface));
 eq("Plan parent source",P.parent_observer,H.textPin(I.parent_source));eq("Plan parent contract",P.parent_plan,H.textPin(I.parent_plan));
 ok("Immutable current plan constant",I.source.includes(" const pp="+JSON.stringify(H.textPin(I.plan))+";"));
 for(const k of ["controller","authority","workflow"]){const f=F.files.find(x=>x.kind===k);ok("Exact whole frozen control "+k,f&&f.whole_after===I["frozen_"+k]);if(f){eq("Frozen control identity "+k,H.textPin(I["frozen_"+k]),f.after);eq("Plan frozen control "+k,P.frozen[k],f.after);}}
 eq("Five Root freeze fields",F.operations.length,5);
 const dig=v=>{const p=H.textPin(H.canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 for(const [i,t]of P.targets.entries()){const m=M.build_order[i];eq("Whole source target "+i,t.whole_target_digest,dig(m));eq("Exact source/driver/audits "+i,[t.source,t.driver,t.ordered_audits],[m.source,m.public_type_audit,m.audits]);}
 eq("Seven subjects",P.targets.length,7);eq("97821 source bytes",P.targets.reduce((n,t)=>n+t.source.bytes,0),97821);eq("88 imported types",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),88);eq("37 source audits",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),37);
 ok("Historical restoration schema literal",I.source.includes('schema:"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1"')&&!I.source.includes("P196_ORIGINAL_GUARD25_EXACT_SUBSET_COPY_RESULT_V1"));
 ok("Historical restoration path literal",I.source.includes('json("RESTORED_GUARD23_SUBSET.json"'));
 ok("Current batch latest snapshot required",I.source.includes("equal(batch.guard24_consumption_snapshot,P.guard24_consumption_snapshot)"));
 ok("Current cache latest snapshot required",I.source.includes("equal(cache.guard24_consumption_snapshot,P.guard24_consumption_snapshot)"));
 eq("Current omission inventory schema",P.omission_inventory_schema,"P196_GUARD25_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1");
 eq("Schema source identity",S.observer.git_blob,H.textPin(I.source).git_blob);eq("Schema plan identity",S.expected_plan.git_blob,H.textPin(I.plan).git_blob);
 eq("Schema exact old restoration",S.required_result_paths.subset_schema,"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1");
 eq("Six focused cases",T.cases,6);eq("Six passing cases",T.passed,6);eq("No focused failures",T.failed,0);ok("All synthetic-only",T.results.every(r=>r.pass&&r.actual_evidence_used===false));
 eq("Parent27 cases reused",T.reused_closed_parent.cases,27);eq("Parent source exact",T.reused_closed_parent.source.git_blob,H.textPin(I.parent_source).git_blob);
 return{schema:"P196_GUARD25_PURE_OBSERVER_STATIC_CHECKS_V1",status:checks.every(r=>r.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,actual_evidence_or_native_or_endpoint_execution:0};
}
