function checkNative3Template(x,H){
 const checks=[];const C=(name,ok)=>checks.push({name,ok:!!ok}),E=(name,a,b)=>C(name,H.equal(a,b));
 const d=x.derivation,old=d.old_source,now=d.new_template;
 E("executed Native2 donor",H.textPin(old),x.priorPin);E("declared donor",d.prior_controller,x.priorPin);
 let f=old;
 d.ordered_edits.forEach((e,i)=>{E("forward occurrences "+i,f.split(e.from).length-1,e.occurrences);f=f.split(e.from).join(e.to);});E("whole forward",f,now);
 let r=now;
 for(let i=d.ordered_edits.length-1;i>=0;i--){const e=d.ordered_edits[i];E("inverse occurrences "+i,r.split(e.to).length-1,e.occurrences);r=r.split(e.to).join(e.from);}E("whole inverse",r,old);
 const F=s=>{const a=[...s.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));};
 const a=F(old),b=F(now);E("29 function order",Object.keys(a),Object.keys(b));
 for(const q of d.function_body_comparisons)E("declared literal "+q.name,a[q.name]===b[q.name],q.literal);
 const literal=["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"];
 literal.forEach(n=>E("closed body "+n,a[n],b[n]));
 E("write API label only",a.write_api.replaceAll("finite196-native2","finite196-native3"),b.write_api);
 E("main namespace only",a.main.replaceAll("P196_FINITE196_NATIVE2","P196_FINITE196_NATIVE3").replaceAll("finite196-native2","finite196-native3"),b.main);
 E("finalizer namespace only",a.preserve_current_evidence.replaceAll("P196_FINITE196_NATIVE2","P196_FINITE196_NATIVE3"),b.preserve_current_evidence);
 E("restore origin only",a.restore_qualified.replaceAll("COPIED_ACTUAL91","COPIED_ACTUAL94"),b.restore_qualified);
 E("activation schema and peer only",a.activation_guard.replaceAll("P196_FINITE196_NATIVE2","P196_FINITE196_NATIVE3").replaceAll("CLOSED_COMPACT_FINITE196_NATIVE2_CONTROL","CLOSED_COMPACT_FINITE196_NATIVE3_CONTROL"),b.activation_guard);
 C("current control peer required",b.activation_guard.includes('peer["status"] == "CLOSED_COMPACT_FINITE196_NATIVE3_CONTROL"'));
 C("manifest placeholder",now.includes("MANIFEST_PIN=__FROZEN_NATIVE3_MANIFEST__"));C("counts placeholder",now.includes("EXPECTED_COUNTS=__FROZEN_NATIVE3_COUNTS__"));
 E("fixed counts",d.frozen_counts,{copied_providers:94,copied_object_bytes:53232992,new_sources:4,source_bytes:36968,drivers:4,driver_bytes:16178,public_types:16,ordered_audits:15});
 E("actual94 pin",d.current_authority.actual94,x.actualPin);E("current1000 pin",d.current_authority.current1000,x.currentPin);E("adoption pin",d.current_authority.adoption,x.adoptionPin);
 E("actual94 schema",x.actual.schema,"P196_ACTUAL94_QUALIFIED_PROVIDER_TABLE_V1");E("actual94 status",x.actual.status,"ACTUAL_COMPLETE_FINITE196_NATIVE2_PARTITION_ADOPTED");E("actual94 adoption",x.actual.adoption,x.adoptionPin);E("actual94 current",x.actual.current1000,x.currentPin);
 E("adoption status",x.adoption.status,"VERIFIED_COMPLETE_PARTITION_THREE_SOURCE_AND_TYPE_ADMISSIONS");E("adoption run",x.adoption.origin.run_id,53124408448);E("adoption findings",x.adoption.findings,[]);E("adoption providers",x.adoption.provider_count_after_admission,94);E("admitted3",x.adoption.source_and_type_admissions.length,3);E("rejected1",x.adoption.rejected_sources.length,1);E("uninvoked1",x.adoption.uninvoked.length,1);
 E("current schema",x.current.schema,"P196_CURRENT_ORIGINAL1000_CONSUMPTION_V1");E("current status",x.current.status,"ROOT_ADOPTED_CURRENT_EXACT1000");E("current adoption",x.current.native2_adoption,x.adoptionPin);E("current count",x.current.count,1000);E("current length",x.current.excluded_source_ids.length,1000);E("current unique",new Set(x.current.excluded_source_ids).size,1000);
 const modules=new Set(x.actual.providers.map(p=>p.module));E("94 provider rows",x.actual.providers.length,94);E("94 unique modules",modules.size,94);E("whole object bytes",x.actual.providers.reduce((n,p)=>n+p.object.bytes,0),53232992);
 for(const p of x.actual.providers){C("safe module "+p.module,/^[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*$/.test(p.module));C("closed imports "+p.module,p.imports.every(i=>modules.has(i)||["Std","Lean"].includes(i)));C("source pin "+p.module,/^[0-9a-f]{40}$/.test(p.source.git_blob)&&p.source.bytes>0&&/^[0-9a-f]{64}$/.test(p.source.sha256));C("object pin "+p.module,/^[0-9a-f]{40}$/.test(p.object.git_blob)&&p.object.bytes>0&&p.object.bytes<=64*1024**2&&/^[0-9a-f]{64}$/.test(p.object.sha256));}
 C("ordered exclusions literal",b.validate_inputs.includes('previous["excluded_source_ids"] ==\n        m["current_consumption"]["excluded_source_ids"]'));
 C("whole original qualification fields",b.restore_qualified.includes('{k: p[k] for k in ("status", "kind", "qualification") if k in p}'));
 const expectedPublisher=x.priorPublisher.replaceAll("Native2","Native3").replaceAll("native2","native3").replaceAll("NATIVE2","NATIVE3").replace("source_count:5","source_count:4").replace("ordered_audit_count:16","ordered_audit_count:15").replace("verify five fresh","verify four fresh");
 E("whole publisher identity/count-only delta",expectedPublisher,x.publisher);
 for(const token of ['expected_sha:head','force:false','parent_sha:head','d.some(x=>x.name==="ACTIVATE.json")','checks=reads.map','automatic_retry_allowed:false','source_count:4','full_public_type_count:16','ordered_audit_count:15','prior_provider_compiler_invocations_authorized:0'])C("publisher retains "+token,x.publisher.includes(token));
 const findings=checks.filter(c=>!c.ok).map(c=>c.name);
 return {schema:"P196_FINITE196_NATIVE3_TEMPLATE_REVIEW_CHECKS_V1",status:findings.length?"FINDINGS":"PASS_TEMPLATE_ONLY",comparisons:checks.length,findings,checks,native_or_endpoint_actions:0};
}
