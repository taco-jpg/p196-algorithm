function checkGuard24ObserverStatic(I,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 const V=JSON.parse(I.inverse),P=JSON.parse(I.plan),M=JSON.parse(I.manifest),S=JSON.parse(I.schema),T=JSON.parse(I.synthetic_results),F=JSON.parse(I.freeze);
 eq("Source identity",H.textPin(I.source),V.current);eq("Parent source identity",H.textPin(I.parent_source),V.parent);
 eq("Full before text",V.before_utf8,I.parent_source);eq("Full after text",V.after_utf8,I.source);
 let x=I.parent_source;for(const [i,e]of V.operations.entries()){eq("Forward extent "+i,x.slice(e.offset_utf16,e.offset_utf16+e.before.length),e.before);x=x.slice(0,e.offset_utf16)+e.after+x.slice(e.offset_utf16+e.before.length);}eq("Whole forward",x,I.source);
 for(const [i,e]of [...V.operations].reverse().entries()){eq("Reverse extent "+i,x.slice(e.offset_utf16,e.offset_utf16+e.after.length),e.after);x=x.slice(0,e.offset_utf16)+e.before+x.slice(e.offset_utf16+e.after.length);}eq("Whole reverse",x,I.parent_source);
 const gate=s=>s.slice(s.indexOf(' const failure=await json("CONTROLLER_FAILURE.json"'),s.indexOf(' ok("Batch exact origin/control identities"'));
 eq("Literal source/type/disposition gate",gate(I.source),gate(I.parent_source).replaceAll("p196-original-guard23-","p196-original-guard24-").replaceAll("ORIGINAL_GUARD23_SOURCE_BUILD","ORIGINAL_GUARD24_SOURCE_BUILD"));
 eq("Literal hash/UTF8 prefix",I.source.slice(0,I.source.indexOf("async function observeOriginalGuard")),I.parent_source.slice(0,I.parent_source.indexOf("async function observeOriginalGuard")));
 const readers=s=>s.slice(s.indexOf(" async function bytes("),s.indexOf("\n\n\n\n const expectedCatalogue"));
 eq("Literal byte/JSON/stream/audit readers",readers(I.source),readers(I.parent_source));
 ok("Immutable current plan",I.source.includes(" const pp="+JSON.stringify(H.textPin(I.plan))+";"));
 eq("Manifest pin",P.manifest,H.textPin(I.manifest));eq("Selection pin",P.selection,H.textPin(I.selection));eq("Descriptor pin",P.prior_descriptor,H.textPin(I.descriptor));eq("Catalogue pin",P.prior_carrier_catalog,H.textPin(I.catalogue));
 eq("Counts retained",P.counts,M.counts);eq("Limits retained",P.limits,M.limits);eq("Runtime retained",P.runtime,M.runtime);eq("Historical provider anchor",P.guard23_snapshot,M.guard23_snapshot);
 for(const k of ["controller","authority","workflow"]){const f=F.files.find(r=>r.kind===k);ok("Root frozen text "+k,!!f&&H.equal(H.textPin(I["frozen_"+k]),f.after)&&I["frozen_"+k]===f.whole_after);if(f)eq("Root frozen plan "+k,P.frozen[k],f.after);}
 eq("Exact38 providers",P.providers.length,38);eq("25 original named scopes",P.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
 eq("Saved object bytes",P.providers.reduce((n,r)=>n+r.object.bytes,0),29677440);eq("Saved payload bytes",P.providers.reduce((n,r)=>n+r.transport.payload.bytes,0),20377817);
 eq("Seven source subjects",P.targets.length,7);
 for(const [i,t]of P.targets.entries()){const m=M.build_order[i];eq("Exact source and imported driver "+i,[t.source,t.driver,t.imports,t.ordered_audits],[m.source,m.public_type_audit,m.imports,m.audits]);}
 eq("88 full imported types",P.targets.reduce((n,t)=>n+t.driver.public_type_count,0),88);eq("37 ordered source audits",P.targets.reduce((n,t)=>n+t.ordered_audits.length,0),37);
 ok("No current COPY1 plan or reader",P.new_external_carriers===undefined&&!I.source.includes("P.new_external_carriers")&&!I.source.includes("COPY_ONLY_RUN_NORMALIZE/"));
 ok("Zero current acquisition scope",P.counts.new_external_archive_acquisitions===0&&P.normalize_saved_qualification.current24_acquisitions===0&&P.normalize_saved_qualification.new_full_public_type_credit===0);
 ok("Actual38 inventory and marker checks",I.source.includes("cloudInventory.expected_count===38&&cloudInventory.omitted_count===38")&&I.source.includes("Array.isArray(markers)&&markers.length===38"));
 eq("Schema source pin",S.observer.git_blob,H.textPin(I.source).git_blob);eq("Schema plan pin",S.expected_plan.git_blob,H.textPin(I.plan).git_blob);
 eq("All27 synthetic cases executed",T.case_count,27);eq("All27 synthetic cases passed",T.passed,27);eq("Zero synthetic failures",T.failed,0);ok("All results synthetic-only",T.results.every(r=>r.pass&&r.actual_evidence_used===false));
 return{schema:"P196_GUARD24_OBSERVER_STATIC_CHECKS_V1",status:checks.every(r=>r.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,qualification:"Pure text/identity/inverse validation; prior exact provider-row checks are also enforced by BUILD_GUARD24_OBSERVER_PLAN. No actual24 result or native execution."};
}
