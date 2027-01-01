function checkObserver33Author(X,H){
const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
const dig=v=>{const p=H.textPin(canon(v));return{sha256:p.sha256,bytes:p.bytes};};
const P=JSON.parse(X.plan),P0=JSON.parse(X.parentPlan),M=X.manifest,I=X.sourceInverse,J=X.planInverse;
eq("Parent source identity",H.textPin(X.parentSource),I.before);eq("Current source identity",H.textPin(X.source),I.after);
eq("Embedded original source",I.before_utf8,X.parentSource);eq("Embedded current source",I.after_utf8,X.source);
eq("Thirty source regions",I.regions.length,30);let f=X.parentSource;
for(const [j,r]of I.regions.entries()){eq("Forward source region "+j,f.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}
eq("Whole forward source",f,X.source);
for(let j=I.regions.length-1;j>=0;j--){const r=I.regions[j];eq("Reverse source region "+j,f.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);f=f.slice(0,r.start_utf16)+r.before+f.slice(r.start_utf16+r.after.length);}
eq("Whole reverse source",f,X.parentSource);
eq("Parent plan identity",H.textPin(X.parentPlan),J.before);eq("Current plan identity",H.textPin(X.plan),J.after);eq("Twenty-four plan changes",J.changes.length,24);let d=JSON.parse(X.parentPlan);
for(const r of J.changes){eq("Plan before presence "+r.key,Object.hasOwn(d,r.key),r.existed_before);if(r.existed_before)eq("Plan before value "+r.key,d[r.key],r.before);if(r.existed_after)d[r.key]=r.after;else delete d[r.key];}
d=Object.fromEntries(J.after_key_order.map(k=>[k,d[k]]));eq("Whole forward plan",JSON.stringify(d,null,2)+"\n",X.plan);
for(const r of [...J.changes].reverse()){eq("Plan after presence "+r.key,Object.hasOwn(d,r.key),r.existed_after);if(r.existed_after)eq("Plan after value "+r.key,d[r.key],r.after);if(r.existed_before)d[r.key]=r.before;else delete d[r.key];}
d=Object.fromEntries(J.before_key_order.map(k=>[k,d[k]]));eq("Whole reverse plan",JSON.stringify(d,null,2)+"\n",X.parentPlan);
const h0=X.parentSource.indexOf("async function observeOriginalGuard32("),h1=X.source.indexOf("async function observeOriginalGuard33(");
ok("Entrypoints present",h0>0&&h1>0);eq("Hash byte UTF8 helpers literal",X.parentSource.slice(0,h0),X.source.slice(0,h1));
const rs=X.parentSource.indexOf(" const restored=[],ready=new Set();"),re=X.parentSource.indexOf(" const savedRestored=[...restored];");
ok("Inherited reader boundaries",rs>0&&re>rs);ok("All old50 restoration readers literal",X.source.includes(X.parentSource.slice(rs,re)));
const ls0=X.parentSource.indexOf(" for(const t of P.targets){"),le0=X.parentSource.indexOf(" if(!complete){",ls0),ls1=X.source.indexOf(" for(const t of P.targets){"),le1=X.source.indexOf(" if(!complete){",ls1);
ok("Complete admission-loop boundaries",ls0>0&&le0>ls0&&ls1>0&&le1>ls1);
eq("Whole source/type/disposition loop literal modulo path/origin",X.parentSource.slice(ls0,le0).replaceAll("/p196-original-guard32-","/p196-original-guard33-").replaceAll("ORIGINAL_GUARD32_SOURCE_BUILD","ORIGINAL_GUARD33_SOURCE_BUILD"),X.source.slice(ls1,le1));
const e0=X.parentSource.indexOf(' ok("Batch exact origin/control identities"',le0),e1=X.source.indexOf(' ok("Batch exact origin/control identities"',le1);
eq("Incomplete-evidence branch literal",X.parentSource.slice(le0,e0),X.source.slice(le1,e1));
for(const k of ["providers","prior_carrier_catalog","prior_catalogue_metadata","foundation_carrier","foundation_relation","prior_authority_inputs","guard23_snapshot","normalize_saved_qualification","guard24_consumption_snapshot","guard25_consumption_snapshot","adopted_guard25","guard26_consumption_snapshot","adopted_guard26","guard27_consumption_snapshot","adopted_guard27","guard28_consumption_snapshot","adopted_guard28","saved_affine_snapshot","saved_affine","guard29_consumption_snapshot","guard30_consumption_snapshot","adopted_guard30","guard31_consumption_snapshot","adopted_guard31","limits","runtime","official_sdk_modules"])eq("Inherited expected field "+k,P[k],P0[k]);
const oc={...P.omission_contract},oc0={...P0.omission_contract};delete oc.additional_saved_object_bytes;delete oc.additional_saved_object_count;delete oc0.additional_saved_object_bytes;delete oc0.additional_saved_object_count;
eq("Old38 omission policy literal",oc,oc0);eq("Additional emitted objects accounting",[P.omission_contract.additional_saved_object_count,P.omission_contract.additional_saved_object_bytes],[16,7788136]);
eq("Inherited saved38 result path",P.restoration_output.path,P0.restoration_output.path);eq("Inherited saved38 result schema",P.restoration_output.schema,P0.restoration_output.schema);
for(const k of ["controller","authority","workflow"])eq("Current frozen peer "+k,P.frozen[k],X.controlPeer.subject[k]);
for(const k of ["manifest","selection","interface"])eq("Current whole-peer "+k,P[k],X.controlPeer.subject[k]);
eq("Canonical API peer binding",X.authorApiPin,X.controlPeer.subject.API);eq("Expected counts",P.counts,M.counts);
eq("Fourteen targets",P.targets.length,14);eq("Manifest fourteen",M.build_order.length,14);
let types=0,audits=0,sourceBytes=0,driverBytes=0;
for(let j=0;j<P.targets.length;j++){const t=P.targets[j],b=M.build_order[j],a=M.public_type_audits_by_module[b.module];
eq("Index "+j,t.index,j);eq("Module "+j,t.module,b.module);eq("Source "+j,t.source,b.source);eq("Imports "+j,t.imports,b.imports);eq("Relative path "+j,t.relative_source,b.relative_source);eq("Whole target digest "+j,t.whole_target_digest,dig(b));eq("Whole imported driver "+j,t.driver,a);eq("Source audit order "+j,t.ordered_audits,b.audits);eq("Literal audit order "+j,t.literal_ordered_audits,b.literal_ordered_audits);
types+=t.driver.public_type_count;audits+=t.ordered_audits.length;sourceBytes+=t.source.bytes;driverBytes+=t.driver.source.bytes;}
eq("Current totals",[sourceBytes,driverBytes,types,audits],[176833,77365,63,49]);
eq("Current54 scope",[P.counts.restored_qualified_objects,P.counts.restored_object_bytes,P.counts.saved_git_payload_bytes],[54,37465576,28165953]);
eq("Old38 omissions",P.prior_scope.artifact_omission_subset,38);eq("Additional16 fully emitted",P.prior_scope.additional_fully_emitted_saved_objects,16);
eq("Actual32 descriptor providers",P.adopted_guard32.providers,X.descriptor.providers);
eq("Actual32 expected result",P.adopted_guard32.expected_result,X.interface.actual_result_contract.added32_result);
eq("Actual32 result schema",P.adopted_guard32.expected_result.schema,"P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1");
eq("Actual32 result path",P.adopted_guard32.result_path,"RESTORED_ADOPTED_GUARD32.json");
eq("Original indices",P.adopted_guard32.providers.map(p=>p.original_index),[0,1,2,15]);
eq("Copied indices",P.adopted_guard32.providers.map(p=>p.index),[50,51,52,53]);
eq("Original types",P.adopted_guard32.providers.map(p=>p.public_type_count),[15,6,7,1]);
eq("Original audits",P.adopted_guard32.providers.map(p=>p.ordered_audits.length),[11,5,4,1]);
eq("New credit",P.adopted_guard32.new_type_or_audit_credit,0);
eq("Latest context",P.current_consumption_context,M.current_consumption_context);
eq("Latest snapshot",P.guard32_consumption_snapshot,M.guard32_consumption_snapshot);
eq("953 exclusions",P.current_inputs_verified.excluded_source_count,953);
eq("Schema expected plan",X.schema.expected_plan,H.textPin(X.plan));
eq("Schema export",X.schema.entry_point,"observeOriginalGuard33(planRaw, input, readMember)");
eq("Five focused passes",[X.results.executed_count,X.results.passed_count,X.results.failed_count],[5,5,0]);
ok("Recorded cases exclude actual evidence",X.results.cases.every(r=>r.pass===true&&r.actual33_evidence_used===false&&r.source_provider_type_or_endpoint_execution===0));
eq("Unexecuted explicit",X.results.defined_but_unexecuted,["missing_index15_object","corrupt_index15_object"]);
return{schema:"P196_OBSERVER33_AUTHOR_STATIC_CHECKS_V1",status:checks.every(r=>r.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,actual33_evidence_used:false,observer_or_source_or_provider_or_type_executions:0,endpoint_requests:0,ref_changes:0};
}
