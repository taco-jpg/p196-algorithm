function checkHeldBaseSafetyType1(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p});
 const m=d.manifest.data,c=d.contract.data,s=m.subject,a=d.API.data,p=d.providers.data,dep=d.dependencies.data,e=m.original_authority.complete_subject_evidence;
 for(const [name,w] of Object.entries(d.documents))eq("whole input "+name,H.textPin(w.raw),w.pin);
 eq("frozen manifest",JSON.parse(d.controller.raw.match(/^MANIFEST_PIN=(.*)$/m)[1]),d.manifest.pin);
 eq("frozen counts",JSON.parse(d.controller.raw.match(/^EXPECTED_COUNTS=(.*)$/m)[1]),m.counts);
 eq("fixed type-only scope",m.counts,{copied_providers:13,copied_object_bytes:21828632,held_subjects:1,held_object_bytes:214488,new_sources:0,drivers:1,driver_bytes:3148,public_types:11,structure_fields:4,ordered_audits:5,source_consumption_delta:0});
 for(const k of ["subject","original_authority","current_authority"])eq("whole reviewed contract "+k,m[k],c[k]);
 eq("restore baseline alias",m.baseline,m.current_authority);
 eq("whole source/driver",[a.whole_source_utf8,a.complete_public_type_driver.whole_utf8],[d.source.raw,d.driver.raw]);
 eq("API subject",[a.subject.module,a.subject.source,a.subject.driver],[s.module,s.source,s.corrected_driver]);
 eq("closed peer",[d.peer.data.status,d.peer.data.findings,d.peer.data.subject.source,d.peer.data.subject.driver,d.peer.data.subject.API],["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING",[],s.source,s.corrected_driver,s.API]);
 eq("complete type names",a.public_type_order,m.expected_public_type_names);eq("type/field counts",[a.public_types.length,a.public_types.filter(t=>t.kind==="STRUCTURE_FIELD").length],[11,4]);
 for(const t of a.public_types){eq("type identity "+t.qualified_name,[t.source,t.driver],[s.source,s.corrected_driver]);ok("whole header/example "+t.qualified_name,d.source.raw.includes(t.full_header)&&d.driver.raw.includes(t.full_example));}
 eq("source/type audit names",[a.ordered_audits,[...d.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:s.module+"."+x[1]),[...d.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(x=>x[1])],[m.corrected_type_descriptor.audits,m.corrected_type_descriptor.audits,m.corrected_type_descriptor.audits]);
 eq("driver inverse endpoints",[d.driverInverse.data.before.identity,d.driverInverse.data.after.identity],[e.driver,s.corrected_driver]);
 let dr=d.driverInverse.data.before.full_utf8;for(const r of d.driverInverse.data.regions){eq("removed final end",dr.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);dr=dr.slice(0,r.start_utf16)+r.after+dr.slice(r.start_utf16+r.before.length);}
 eq("whole corrected driver",dr,d.driver.raw);eq("only one driver edit",d.driverInverse.data.regions,[{start_utf16:3086,before:"end P196.OriginalMotifBaseSafetyImportedPublicTypes\n",after:""}]);
 eq("current authority pins",[m.current_authority.providers,m.current_authority.consumption,m.current_authority.adoption,m.current_authority.ratification],[d.providers.pin,d.ledger.pin,d.currentAdoption.pin,d.ratification.pin]);
 eq("qualified121 total",[p.providers.length,p.providers.reduce((n,r)=>n+r.object.bytes,0)],[121,68510632]);
 ok("consumed source remains unqualified",d.ledger.data.excluded_source_ids.includes(s.source.git_blob)&&!p.providers.some(r=>r.module===s.module));
 eq("original held evidence",d.originalAdoption.data.selected_source_evidence[0],e);
 eq("closed original observation",[d.observation.data.status,d.observation.data.findings,d.observation.data.comparisons,d.observation.data.all_current_members_read,d.observation.data.current_member_count],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",[],732,true,56]);
 eq("held disposition",[e.disposition.status,e.disposition.consumed,e.disposition.admitted,e.disposition.held_object],["SOURCE_PASS_TYPE_REJECTED",true,false,s.held_object]);
 eq("full original readback",[d.readback.data.status,d.readback.data.file_count],["ALL_CURRENT_MEMBERS_BYTE_EXACT",56]);
 for(const r of e.original_members){const rb=d.readback.data.files.find(x=>x.path===r.path);eq("original custody "+r.path,[rb?.pin,rb?.actual],[r.pin,r.pin]);}
 const sr=d.sourceReceipt.data,q=d.qualifiedReceipt.data,tr=d.oldTypeReceipt.data;
 eq("original source PASS",[sr.status,sr.exit_code,sr.source,sr.candidate_object,sr.original_invocations,sr.dependency_cache_compiler_invocations],["PASS",0,s.source,s.held_object,1,0]);
 eq("old type rejected and unqualified",[q.original,q.imported_type_audit,q.status,q.usable_fresh_object,tr.status,tr.source],[sr,tr,"IMPORT_TYPE_AUDIT_REJECTED",false,"REJECTED",e.driver]);
 eq("dependency table authority",dep.baseline,d.providers.pin);eq("exact13 suppliers",dep.providers.length,13);
 for(const r of dep.providers){const row=p.providers[r.provider_index];eq("literal supplier "+r.module,row,r.original_qualification);eq("supplier identity "+r.module,[row.module,row.source,row.object,row.imports],[r.module,r.source,r.object,r.imports]);}
 const by=new Map(dep.providers.map(r=>[r.module,r])),seen=new Set();function visit(n){if(m.official_sdk_modules.includes(n)||seen.has(n))return;const r=by.get(n);if(!r)throw Error("dependency gap "+n);seen.add(n);r.imports.forEach(visit);}dep.root_imports.forEach(visit);
 eq("exact transitive closure",[...seen].sort(),[...by.keys()].sort());eq("dependency bytes",dep.providers.reduce((n,r)=>n+r.object.bytes,0),21828632);
 for(const name of d.inherited)ok("literal donor "+name,d.controller.raw.includes(d.donorFunctions[name]));
 eq("derivation parent",d.derivation.data.before_utf8,d.parentController.raw);eq("derivation current",d.derivation.data.after_utf8,d.controller.raw);
 ok("no source compiler function",!/\b(?:invoke_original_guard|install_fresh_object)\s*\(/.test(d.controller.raw));eq("one type gate call",d.controller.raw.match(/\baudit=import_type_audit\(/g)?.length,1);ok("no fresh-source list",!("build_order" in m));
 for(const literal of ['"held-base-safety-type1-isolated-imports-"','"Held object immediately before type gate"','"Held object unchanged by type gate"','"Qualified dependency unchanged by corrected type gate"','"TYPE_EXPLICIT_UNINVOKED"','"TYPE_ENTRY_WITHOUT_COMPLETE_RECEIPT"','"CLOSED_HELD_BASE_SAFETY_TYPE1_CONTROL"','"ROOT_RELEASED_FIXED_HELD_TYPE_ONLY_BATCH"'])ok("isolated gate "+literal,d.controller.raw.includes(literal));
 for(const [name,w] of [["workflow",d.workflowInverse],["publisher",d.publisherInverse]]){let f=w.data.before_utf8,r=w.data.after_utf8;for(const e of w.data.edits){eq(name+" forward "+e.start,f.slice(e.start,e.start+e.before.length),e.before);f=f.slice(0,e.start)+e.after+f.slice(e.start+e.before.length);}for(const e of [...w.data.edits].reverse()){eq(name+" reverse "+e.start,r.slice(e.start,e.start+e.after.length),e.after);r=r.slice(0,e.start)+e.before+r.slice(e.start+e.after.length);}eq(name+" whole forward",f,d[name].raw);eq(name+" whole reverse",r,w.data.before_utf8);}
 ok("bootstrap controller pin",d.workflow.raw.includes(JSON.stringify(d.controller.pin)));
 ok("same bootstrap writer/reader",d.workflow.raw.includes('"p196-held-base-safety-type1-controller.py").write_bytes(raw)')&&d.workflow.raw.includes('run: python3 "$RUNNER_TEMP/p196-held-base-safety-type1-controller.py"'));
 ok("always artifact backup",d.workflow.raw.includes("if: always()")&&d.workflow.raw.includes("actions/upload-artifact@v4"));
 ok("actual-parent absent activation and nonforced CAS",d.publisher.raw.includes("expected_sha:head")&&d.publisher.raw.includes("force:false")&&d.publisher.raw.includes('d.some(x=>x.name==="ACTIVATE.json")'));
 ok("exact type-only activation schema",d.publisher.raw.includes("ROOT_ACTIVATED_HELD_SOURCE_FULL_TYPE_ONLY")&&d.publisher.raw.includes("P196_HELD_BASE_SAFETY_TYPE1_ACTIVATION_V1"));
 return{schema:"P196_HELD_BASE_SAFETY_TYPE1_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"EXACT_ISOLATED_TYPE_ONLY_DRAFT_READY_FOR_DISTINCT_PEER":"AUTHOR_FINDING",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,native_or_source_or_driver_or_provider_or_observer_invocations:0,original_endpoint_requests:0,ref_actions:0};
}