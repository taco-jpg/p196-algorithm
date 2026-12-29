async function(){
const H=eval(load("RootRecoveryUtilitiesSource")),V=eval("("+load("Root188CreateVerifiedTextBlobFunction")+")"),a=load("Root190Fixed3OriginalAudit"),p=load("Root190Fixed3OriginalProviders"),r=load("Root190Fixed3AcceptedRestore102"),h=load("Root190Fixed3OriginalHandoff"),old=load("Root190PrefixReturnMinimalRestore");
const eq=(x,y)=>!!x&&!!y&&x.bytes===y.bytes&&x.sha256===y.sha256&&(x.git_blob||x.git_blob_sha)===(y.git_blob||y.git_blob_sha),same=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y)),checks=[],check=(pass,name)=>{checks.push({check:name,pass:!!pass});if(!pass)throw Error(name);};
check(a.status==="CLOSED_479_ORIGINAL_RECEIPT_CHECKS_ROOT_ADMISSION_PENDING"&&a.audit.check_count===479&&a.audit.checks.length===479&&a.audit.checks.every(x=>x.pass===true)&&a.audit.failed.length===0,"All479 original receipt checks closed");
check(h.restore_composition_checks.length===10&&h.restore_composition_checks.every(x=>x.pass===true),"All10 exact restore composition checks");
check(eq(h.report.pin,load("Root190Fixed3OriginalAuditPin"))&&eq(h.providers.pin,load("Root190Fixed3OriginalProvidersPin"))&&eq(h.restore102.pin,load("Root190Fixed3AcceptedRestore102Pin"))&&h.report.full_readback_verified&&h.providers.full_readback_verified&&h.restore102.full_readback_verified,"Complete handoff artifact pins");
check(p.records.length===3&&p.new_modules===3&&p.new_endpoints===9&&p.new_distinct_indices===0,"Exact three new modules and nine endpoints");
check(same(r.files.slice(0,198),old.files)&&same(r.dependency_order.slice(0,99),old.dependency_order),"All99 accepted dependencies remain unchanged");
check(r.module_count===102&&r.file_count===204&&r.total_bytes===47549016&&r.files.length===204&&r.files.reduce((n,x)=>n+x.bytes,0)===47549016,"Exact restore102 inventory");
const ready=new Set(old.dependency_order),sources=["Root190PrefixWindowSourcePin","Root190ActualWindowPrefixSourcePin","Root190ActualWindowClosureSourcePin"];
for(let i=0;i<3;i++){const q=p.records[i],z=q.original_result;
 check(eq(q.source,load(sources[i]))&&eq(H.textPin(q.source_body),q.source),"Exact reviewed source"+i);
 check(q.native_status==="CLOSED_ORIGINAL_STRICT_REPLAY_IMPORTED_FULL_TYPES_AND_AXIOMS"&&q.original_module_checks.every(x=>x.pass===true),"Closed original module checks"+i);
 check(z.status==="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"&&z.object_unchanged_after_replay_and_import===true&&z.old_proof_repeat===0&&z.module===q.module&&eq(z.source,q.source)&&z.object.sha256===q.object.sha256&&z.object.bytes===q.object.bytes,"Original source/object unchanged binding"+i);
 check(q.original_stages.length===3&&q.original_stages.every(x=>x.status==="PASS"&&x.exit_code===0&&!x.wall_timeout)&&same(q.original_stages.map(x=>x.stage),["strict-build","official-same-object-replay","imported-endpoint-audit"]),"Three original successful stages"+i);
 check(same(q.endpoints,q.full_imported_types.map(x=>x.endpoint))&&q.full_imported_types.every(x=>typeof x.type==="string"&&x.type.startsWith(x.endpoint)&&typeof x.source_header==="string"&&x.source_header.startsWith("theorem ")),"Every full imported public type preserved"+i);
 check(q.endpoints.every(e=>same(q.endpoint_axioms[e],["Quot.sound","propext"])&&same(z.endpoint_axioms[e],q.endpoint_axioms[e])),"Only original Quot.sound/propext axioms"+i);
 check(q.imports.every(x=>ready.has(x))&&!ready.has(q.module),"Existing exact accepted imports"+i);
 check(q.object.actual_ordinary_blob_exists===true&&q.object.binary_body_requested===false&&q.publication.commit==="c3e2ddaa56a3a3b71bf07a1cf3c1dcdf7e2cc601","Original final physical publication"+i);
 check(r.files.some(x=>x.module===q.module&&x.kind==="source"&&eq(x,q.source))&&r.files.some(x=>x.module===q.module&&x.kind==="object"&&eq(x,q.object)),"Exact accepted restoration pair"+i);
 ready.add(q.module);
}
check(ready.size===102&&r.raw_part_objects===0&&r.packed_transport_objects===0,"Complete102 ordinary pairs; no transport substitution");
check(a.scope.HeadRigid_proved===false&&a.scope.finite_eventual_source_included===false&&a.scope.sparse_bad_blocks_source_included===false&&a.scope.P196==="UNRESOLVED","Exact mathematical scope");
const map={...p,status:"ROOT_ADMITTED_ORIGINAL_PREFIX_TRANSPORT_THREE",records:p.records.map(x=>({...x,admission_status:"ROOT_ADMITTED_ORIGINAL_STRICT_REPLAY_FULL_TYPES_AXIOMS"})),original_proposal:load("Root190Fixed3OriginalProvidersPin"),root_reviewer_native:0};
await V(JSON.stringify(map,null,2)+"\n","Root190Fixed3AcceptedProviderMap");
const review={schema:"p196.root190.fixed3-original-root-admission.v1",status:"ROOT_ADOPTED_THREE_ORIGINAL_PREFIX_TRANSPORT_MODULES",checks,original_report:load("Root190Fixed3OriginalAuditPin"),original_handoff:load("Root190Fixed3OriginalHandoffPin"),accepted_provider_map:load("Root190Fixed3AcceptedProviderMapPin"),authorized_exact_restore102:load("Root190Fixed3AcceptedRestore102Pin"),prior99:load("Root190PrefixReturnMinimalRestorePin"),new_modules:3,new_endpoints:9,new_indices:0,native_stages:9,original_run:52585709960,publication:"c3e2ddaa56a3a3b71bf07a1cf3c1dcdf7e2cc601",source_modification:0,accepted_proof_recompile:0,accepted_proof_replay:0,original_artifact_requests:0,observer_correction:load("Root190Fixed3RootObserverCorrection"),HeadRigid7:"EXPLICIT_UNPROVED_HYPOTHESIS",P196:"UNRESOLVED"};
await V(JSON.stringify(review,null,2)+"\n","Root190Fixed3RootAdmission");
return{checks:checks.length,map:load("Root190Fixed3AcceptedProviderMapPin"),admission:load("Root190Fixed3RootAdmissionPin"),restore:load("Root190Fixed3AcceptedRestore102Pin")};
}
