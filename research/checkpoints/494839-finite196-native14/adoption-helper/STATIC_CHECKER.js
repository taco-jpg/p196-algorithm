function checkNative14AdoptionStatic(x,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}),ok=(label,b)=>checks.push({label,pass:!!b});
 const parse=k=>JSON.parse(x[k].raw);
 const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 for(const [k,w]of Object.entries(x))if(w&&typeof w.raw==="string"&&w.pin)eq("whole document "+k,H.textPin(w.raw),w.pin);
 const src=x.source.raw,old=x.parent.raw,d=parse("inverse"),f=parse("interface"),p=parse("plan"),pr=parse("providers"),l=parse("ledger"),pa=parse("prior_adoption"),peer=parse("observer_peer"),ob=parse("actual_observation"),oi=parse("actual_input"),rb=parse("actual_readback"),cu=parse("actual_custody");
 eq("full donor pin",d.before,x.parent.pin);eq("full donor bytes",d.before_utf8,old);eq("full current pin",d.after,x.source.pin);eq("full current bytes",d.after_utf8,src);
 let fw=old;for(const [i,e]of d.ordered_edits.entries()){eq("forward edit "+i,fw.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);fw=fw.slice(0,e.at_utf16)+e.after+fw.slice(e.at_utf16+e.before.length);}eq("whole forward",fw,src);
 for(const [i,e]of [...d.ordered_edits].reverse().entries()){eq("reverse edit "+i,fw.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);fw=fw.slice(0,e.at_utf16)+e.before+fw.slice(e.at_utf16+e.after.length);}eq("whole reverse",fw,old);
 const marker="const NATIVE14_ADOPTION_BINDINGS=",st=src.indexOf(marker),en=src.indexOf(";\n",st),B=JSON.parse(src.slice(st+marker.length,en));
 eq("literal original hash UTF8 prelude",src.slice(0,st),old.slice(0,old.indexOf("const NATIVE13_ADOPTION_BINDINGS=")));
 eq("source interface binding",[f.subject.helper,f.subject.whole_inverse,f.subject.inherited_helper],[x.source.pin,x.inverse.pin,x.parent.pin]);eq("full interface bindings",f.fixed_bindings,B);
 for(const [bk,xk]of Object.entries({plan:"plan",observer:"observer",observer_schema:"schema",observer_peer:"observer_peer",prior_providers:"providers",prior_consumption:"ledger",prior_adoption:"prior_adoption",prior_native12_adoption:"native12_adoption",prior_held_base_safety_adoption:"held_adoption"}))eq("frozen "+bk,B[bk],x[xk].pin);
 eq("closed Root observer peer",[peer.status,peer.findings,peer.source,peer.plan,peer.schema_document,peer.API],["CLOSED_CURRENT_BYTE_OBSERVER",[],x.observer.pin,x.plan.pin,x.schema.pin,x.observer_API.pin]);
 eq("actual frozen counts",B.expected_counts,p.counts);eq("three complete targets",[p.targets.length,p.counts.new_sources,p.counts.public_types,p.counts.ordered_audits],[3,3,12,12]);
 eq("all target complete type and audit counts",[p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),p.targets.reduce((n,t)=>n+t.audits.length,0)],[12,12]);
 eq("source-list driven cardinality gate",src.includes('targets.length===B.expected_counts.new_sources'),true);ok("stale three-target gate absent",!src.includes("targets.length===3"));
 eq("fixed original origin",B.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});
 eq("all parent schemas",[pr.schema,l.schema,pa.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption]);
 eq("actual135 object count and bytes",[pr.providers.length,pr.counts.providers,pr.counts.total_object_bytes,pr.providers.reduce((n,r)=>n+r.object.bytes,0)],[135,135,75146040,75146040]);
 eq("prior1041 cardinality",[l.count,l.excluded_source_ids.length,new Set(l.excluded_source_ids).size],[1041,1041,1041]);
 eq("baseline authority pins",[pr.adoption,pr.current1041,p.baseline.actual135,p.baseline.current1041,p.baseline.native13_adoption,p.baseline.held_base_safety_adoption,p.baseline.native12_adoption,pa.prior_native12_adoption,pa.prior_adoption],[x.prior_adoption.pin,x.ledger.pin,x.providers.pin,x.ledger.pin,x.prior_adoption.pin,x.held_adoption.pin,x.native12_adoption.pin,x.native12_adoption.pin,x.held_adoption.pin]);
 eq("retained actual130 authority",[pr.retained_actual130,pa.prior_actual130,p.baseline.actual130],[x.actual130.pin,x.actual130.pin,x.actual130.pin]);
 eq("first130 complete records literal",pr.providers.slice(0,130),parse("actual130").providers);
 const heldAdoption=parse("held_adoption");eq("held zero extra consumption",[p.held_base_safety_actual_authority.adoption,p.held_base_safety_actual_authority.source_consumption_delta,heldAdoption.source_consumption_delta],[x.held_adoption.pin,0,0]);
 const old129=parse("actual129");
 eq("first129 complete records literal",pr.providers.slice(0,129),old129.providers);
 const held=pr.providers[129];
 eq("exact retained held provider",held,heldAdoption.source_and_type_admissions[0]);
 eq("held original distinct source and type origins",[held.module,held.source.git_blob,held.driver.git_blob,held.object.git_blob,held.object.bytes,held.original_run.run_id,held.imported_type_original_run.run_id,held.source_consumption_delta,held.source_recompilations,held.provider_recompilations,held.old_failed_driver_credit],["P196.OriginalMotifBaseSafety","d5d0fcf78282c1146b5cb0e6ae32027e420ef565","e48e4c2cf02154d1c868498dc442766d24588c52","f9e5d2bd08ddf3ad97511a0676e912d6bdb38b4b",214488,53143451248,53157969285,0,0,0,0]);
 eq("held preserved full-type scope",[held.public_types,held.structure_fields,held.ordered_source_audits.length,held.ordered_type_audits.length],[11,4,5,5]);
 const hist=parse("native11_history");
 eq("literal Native11 history",B.historical_native11_pre_entry,p.historical_native11_pre_entry);eq("closed historical pin",B.historical_native11_pre_entry.closure,x.native11_history.pin);
 eq("historical zero entries",[hist.counts.source_entries,hist.counts.type_compiler_invocations,hist.counts.admissions,hist.counts.consumed_sources],[0,0,0,0]);
 ok("three fresh source identities",p.targets.every(t=>!l.excluded_source_ids.includes(t.source.git_blob)&&!pr.providers.some(r=>r.module===t.module)));
 const refs={},native={};
 for(const k of ["run","jobs","result","inventory","activation","custody"]){const w=oi.documents[k];eq("actual full original "+k,H.textPin(w.raw),w.pin);native[k]=JSON.parse(w.raw);refs[k]=w.pin;eq("closed observation original "+k,ob.documents[k],w.pin);}
 eq("actual input schema",oi.schema,p.input_contract.schema);
 eq("actual observation schema",ob.schema,"P196_FINITE196_NATIVE14_OBSERVATION_V1");
 eq("actual closed observation",[ob.status,ob.findings,ob.plan],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",[],x.plan.pin]);
 eq("all observed documents",ob.documents,refs);eq("observation origin",[ob.run_id,ob.job_id,ob.head],[B.origin.run_id,B.origin.job_id,B.origin.head]);
 eq("actual checks count",ob.comparisons,ob.checks.length);ok("nonempty passing observation checks",ob.checks.length>0&&ob.checks.every(r=>r.pass===true));
 eq("pure observer actions",[ob.actual_native_or_provider_execution_by_observer,ob.old_original_endpoint_requests],[0,0]);
 eq("terminal original run",[native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"]);
 eq("one original job",native.jobs.jobs.length,1);eq("terminal job",[native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"]);
 eq("whole original activation",native.activation,p.original_activation);eq("original activation pin",refs.activation,p.frozen.activation);
 eq("actual custody document pin",refs.custody,x.actual_custody.pin);
 eq("custody schema and origin",[cu.schema,cu.status,cu.run_id,cu.job_id,cu.head],["P196_FINITE196_NATIVE14_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",B.origin.run_id,B.origin.job_id,B.origin.head]);
 for(const k of ["run","jobs","result","inventory","activation"])eq("authenticated custody "+k,cu.documents[k],refs[k]);
 ok("whole current byte custody",cu.complete_current_member_access===true&&pinOK(cu.original_job_log));
 eq("result inventory",native.result.inventory,refs.inventory);eq("result origin",[native.result.run_id,native.result.head],[B.origin.run_id,B.origin.head]);
 const inv=native.inventory;
 eq("inventory schema and origin",[inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE14_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head]);
 eq("complete inventory count",inv.files.length,inv.file_count);
 eq("all current member observation",[ob.all_current_members_read,ob.current_member_count],[true,inv.file_count]);
 eq("exact actual readback schema",[rb.schema,rb.status,rb.inventory],["P196_FINITE196_NATIVE14_CURRENT_MEMBER_READBACK_V1","ALL_CURRENT_MEMBER_BYTES_HASH_MATCH",refs.inventory]);
 eq("Root authenticated readback",cu.member_readback,x.actual_readback.pin);
 eq("readback frozen origin",[rb.origin.run_id,rb.origin.job_id,rb.origin.head],[B.origin.run_id,B.origin.job_id,B.origin.head]);
 eq("readback exact physical bytes",[rb.physical_checkpoint,cu.physical_commit,inv.raw_tree],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.raw_tree]);ok("physical commit SHA",/^[0-9a-f]{40}$/.test(rb.physical_checkpoint));eq("readback physical prefix",rb.physical_prefix,p.checkpoint_root+"/original/raw");eq("physical stage readback",rb.physical_stage_readback,x.physical_readback.pin);eq("physical stage exact commit",parse("physical_readback").commit,B.actual_evidence.physical_commit);eq("physical stage whole paths",parse("physical_readback").status,"ALL_PATHS_MATCH");eq("physical stage no mismatches",parse("physical_readback").mismatches,0);
 eq("actual readback cardinalities",[rb.member_count,rb.unique_blob_count,rb.total_bytes,rb.files.length],[inv.file_count,inv.unique_blob_count,inv.total_bytes,inv.file_count]);
 eq("current actual readback summary",[rb.member_count,rb.unique_blob_count,rb.total_bytes],[50,44,2152000]);
 const members=new Map(inv.files.map(r=>[r.path,r.pin]));
 eq("unique original paths",members.size,inv.files.length);
 eq("all exact readback paths",rb.files.map(r=>r.path).sort(),inv.files.map(r=>r.path).sort());
 for(const r of rb.files){eq("readback original pin "+r.path,r.pin,members.get(r.path));eq("Root whole-byte attestation "+r.path,r.status,"WHOLE_CURRENT_BYTES_MATCH");ok("full original member pin "+r.path,pinOK(r.pin));}
 eq("unique original blobs",new Set(inv.files.map(r=>r.pin.git_blob)).size,inv.unique_blob_count);eq("complete current byte total",inv.files.reduce((n,r)=>n+r.pin.bytes,0),inv.total_bytes);
 const targets=p.targets,states=ob.source_dispositions;
 eq("complete selected cardinality",[targets.length,states.length,ob.selected_sources],[B.expected_counts.new_sources,B.expected_counts.new_sources,B.expected_counts.new_sources]);
 eq("actual batch completion status",ob.complete_batch,ob.status==="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES");ok("actual batch receipt",members.has("BATCH_RECEIPT.json"));
 const allowed=["EXPLICIT_UNINVOKED","NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE","UNKNOWN_AFTER_SOURCE_PROCESS_ENTRY","UNKNOWN_AFTER_SOURCE_CONSUMPTION","SOURCE_REJECTED","SOURCE_TIMEOUT","SOURCE_PASS_TYPE_INCOMPLETE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_QUALIFICATION_INCOMPLETE","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT"];
 for(let i=0;i<targets.length;i++){const t=targets[i],s=states[i],folder="source_"+i;eq("selected identity "+i,[t.index,s.index,s.module,s.source],[i,i,t.module,t.source]);ok("known disposition "+i,allowed.includes(s.status)&&typeof s.consumed==="boolean");eq("only actual consumption marker "+i,s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"));}
 eq("copied exact baseline",ob.restored_providers,135);
 eq("only complete source and type candidates",ob.admitted_candidates.map(c=>c.index),states.filter(s=>s.status==="SOURCE_AND_TYPE_PASS_CANDIDATE").map(s=>s.index));
 for(const c of ob.admitted_candidates){
  const t=targets[c.index],folder="source_"+c.index,tf=folder+"_public_types";
  eq("candidate complete frozen identity "+c.index,[c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits]);
  eq("current literal source "+c.index,members.get(folder+"/SOURCE.lean.txt"),t.source);
  eq("current complete literal driver "+c.index,members.get(tf+"/AUDIT.lean.txt"),t.public_type_audit.source);
  ok("positive original object "+c.index,pinOK(c.object)&&c.object.bytes>0);
  eq("exact object member "+c.index,c.object_member,{path:folder+"/"+t.module.split(".").at(-1)+".olean",pin:c.object});eq("actual source object pin "+c.index,members.get(c.object_member.path),c.object);
  eq("exact type object member "+c.index,c.type_object_member.path,tf+"/Audit.olean");eq("actual type object pin "+c.index,members.get(c.type_object_member.path),c.type_object_member.pin);ok("positive original type object "+c.index,c.type_object_member.pin.bytes>0);
  eq("exact current source/qualified/type receipts "+c.index,[c.source_receipt,c.qualified_receipt,c.type_receipt],[members.get(folder+"/RECEIPT.json"),members.get(folder+"/QUALIFIED_RECEIPT.json"),members.get(tf+"/RECEIPT.json")]);
  eq("ordered actual source audits "+c.index,c.printed_axioms.map(r=>r.declaration),t.audits);ok("allowed standard axioms only "+c.index,c.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>p.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")));
  eq("source and full-type audit order "+c.index,t.audits,t.public_type_audit.audits);
  for(const path of [folder+"/SOURCE_CONSUMED.json",folder+"/PROCESS_STARTED.json",folder+"/STDOUT.txt",folder+"/STDERR.txt",tf+"/AUDIT_ENTRY.json",tf+"/STDOUT.txt",tf+"/STDERR.txt"])ok("retained actual evidence "+path,members.has(path));
 }
 eq("actual type/audit totals",[ob.admitted_source_count,ob.admitted_full_types,ob.admitted_ordered_audits],[ob.admitted_candidates.length,ob.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),ob.admitted_candidates.reduce((n,c)=>n+c.ordered_audits.length,0)]);
 for(const [fk,xk]of Object.entries({plan:"plan",prior_providers:"providers",prior_consumption:"ledger",prior_adoption:"prior_adoption",observation:"actual_observation",observer_input:"actual_input",member_readback:"actual_readback"}))eq("interface exact input "+fk,f.input.documents[fk].pin,x[xk].pin);
 for(const [k,xk]of Object.entries({observation:"actual_observation",observer_input:"actual_input",member_readback:"actual_readback",custody:"actual_custody",physical_stage_readback:"physical_readback"}))eq("frozen actual evidence "+k,B.actual_evidence[k],x[xk].pin);
 eq("interface actual evidence",{observation:f.actual_evidence_binding.observation,observer_input:f.actual_evidence_binding.observer_input,member_readback:f.actual_evidence_binding.member_readback,custody:f.actual_evidence_binding.custody},{observation:x.actual_observation.pin,observer_input:x.actual_input.pin,member_readback:x.actual_readback.pin,custody:x.actual_custody.pin});
 for(const token of [
 'exact(providers.slice(0,135),prior.providers,"first135 complete rows remain literal")',
 'const poolDoc=wrap(pool);',
 'const totalProviders=135+admissions.length',
 'total_object_bytes:75146040+newBytes',
 'const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort()',
 'unresolved_sources:unresolved,no_source_entry:notEntered',
 'source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)',
 'additional_prior_closed_routes:copy(priorAdoption.additional_prior_closed_routes)',
 'exact(custody.member_readback,D.member_readback.pin,"Root authenticated exact readback document")',
 'exact(row.status,"WHOLE_CURRENT_BYTES_MATCH","Root complete actual-byte match "+row.path)'
 ])ok("preserved exact contract "+token.slice(0,85),src.includes(token));
 for(const status of allowed)ok("retained partial outcome "+status,src.includes('"'+status+'"'));
 ok("no fixed admission outcome",!src.includes("admissions.length===3"));
 ok("readiness before input",src.indexOf('require(pinOK(B.observer_peer),"final Root observer peer is bound")')<src.indexOf("const plan=read(D.plan"));
 eq("author execution scope",[d.actual_helper_invocations,f.validation_scope.helper_invocations,f.validation_scope.actual_observer_invocations,f.validation_scope.native_invocations,f.validation_scope.provider_rereads,f.validation_scope.member_rereads,f.validation_scope.original_endpoint_requests,f.validation_scope.ref_actions],[0,0,0,0,0,0,0,0]);
 ok("no external action calls",!/(?:\bfetch|\breadMember|\bXMLHttpRequest|\bprocess|\btools|\bchild_process)\s*(?:\(|\.)/.test(src));
 Function(src);ok("syntax parse only",true);
 return{schema:"P196_FINITE196_NATIVE14_ADOPTION_HELPER_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"STATIC_DERIVATIVE_AND_ACTUAL_INPUT_FIELDS_CLOSED_HELPER_UNINVOKED":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,helper_invocations:0,actual_observer_invocations:0,native_or_endpoint_calls:0,created_adoption_documents:0};
}