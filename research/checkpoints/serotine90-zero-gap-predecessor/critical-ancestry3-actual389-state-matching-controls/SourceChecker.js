function checkAncestry389MatchingActualControlPins(I,U){
"use strict";
const checks=[];
function ok(v,label){if(!v)throw Error("Source check failed: "+label);checks.push({label,status:"PASS"});}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const cache=new Map();
function id(body){if(!cache.has(body))cache.set(body,U.rawIdentity(U.utf8Encode(body,33554432)));return cache.get(body);}
function auth(f,label){ok(f&&typeof f.body==="string",label+" complete body");ok(eq(id(f.body),f.record),label+" exact bytes/SHA/Git");return f.body;}
function same(a,b,label){ok(eq(a,b),label);}
function get(o,path){for(const k of path)o=o[k];return o;}
function set(o,path,v){let t=o;for(let i=0;i<path.length-1;i++)t=t[path[i]];t[path[path.length-1]]=v;}
function once(s,a,b,label){ok(s.split(a).length===2,label+" unique literal");return s.replace(a,b);}
ok(I.schema==="p196-ancestry3-actual389-matching-control-source-input-v1","Exact source-only input schema");
auth(I.utility,"Byte utility");auth(I.builder,"New pin-only builder");
ok(I.builder_invocation.attempt===1&&I.builder_invocation.status==="PASS","One successful new builder call");
ok(I.builder_invocation.actualReaderInvocations===0,"Builder made no actual reader invocation");
same(I.operation_limits,{actual_readers:0,decoders:0,fixtures:0,native:0,provider_originals:0,refs:0,old_gates:0},"No authorized runtime or inherited gate work");
const inv=I.controls_inverse.value,pi=I.producer_inverse.value;
same(id(JSON.stringify(inv,null,2)+"\n"),I.controls_inverse.record,"Complete control inverse exact identity");
same(id(JSON.stringify(pi,null,2)+"\n"),I.producer_inverse.record,"Complete producer inverse exact identity");
ok(inv.pairs===8&&inv.stages===38&&inv.positions===38,"Eight control pairs / 38 exact spans");
ok(pi.pairs===4&&pi.stages===7&&pi.positions===7,"Four producer pairs / seven exact spans");
const allowed=["native_reader","native_template","native_contract","native_recipe","outer_reader","outer_template","outer_contract","outer_recipe"];
same(inv.derivations.map(d=>d.role),allowed,"Exact eight-role order");
const before={},after={};let count=0;
for(const d of inv.derivations){
auth(d.before,d.role+" before");auth(d.after,d.role+" after");
before[d.role]=d.before;after[d.role]=d.after;
let s=d.before.body;
for(const [j,t] of d.stages.entries()){
ok(t.coordinate_units==="UTF16_CODE_UNITS"&&Number.isSafeInteger(t.start)&&t.start>=0,"Control span coordinate "+d.role+"/"+j);
same(id(s),t.before,"Control intermediate before identity "+d.role+"/"+j);
ok(s.slice(t.start,t.start+t.removed.length)===t.removed,"Control exact removed text "+d.role+"/"+j);
s=s.slice(0,t.start)+t.inserted+s.slice(t.start+t.removed.length);
same(id(s),t.after,"Control intermediate after identity "+d.role+"/"+j);count++;
}
ok(s===d.after.body,"Control exact forward "+d.role);
for(const t of [...d.stages].reverse()){
ok(s.slice(t.start,t.start+t.inserted.length)===t.inserted,"Control inverse inserted bytes "+d.role);
s=s.slice(0,t.start)+t.removed+s.slice(t.start+t.inserted.length);
}
ok(s===d.before.body,"Control exact inverse "+d.role);
}
ok(count===38,"Complete control span census");
const pb={},pa={};
for(const [pin,f] of Object.entries(pi.source_pool)){auth(f,"Producer pool "+pin);ok(f.record.computed_git_blob===pin,"Producer pool key identity "+pin);}
let pc=0;
for(const d of pi.derivations){
const a=pi.source_pool[d.before_record.computed_git_blob],b=pi.source_pool[d.after_record.computed_git_blob];
same(a.record,d.before_record,"Producer before selected "+d.role);same(b.record,d.after_record,"Producer after selected "+d.role);
pb[d.role]=a;pa[d.role]=b;let s=a.body;
for(const t of d.stages){
same(id(s),t.before,"Producer stage before "+d.role+"/"+pc);ok(s.slice(t.start,t.start+t.removed.length)===t.removed,"Producer positioned removal "+d.role+"/"+pc);
s=s.slice(0,t.start)+t.inserted+s.slice(t.start+t.removed.length);same(id(s),t.after,"Producer stage after "+d.role+"/"+pc);pc++;
}
ok(s===b.body,"Producer forward "+d.role);
for(const t of [...d.stages].reverse()){ok(s.slice(t.start,t.start+t.inserted.length)===t.inserted,"Producer inverse insertion "+d.role);s=s.slice(0,t.start)+t.removed+s.slice(t.start+t.inserted.length);}
ok(s===a.body,"Producer inverse "+d.role);
}
ok(pc===7,"All seven producer spans");
const oldSpec=JSON.parse(pb.spec.body),spec=JSON.parse(pa.spec.body),inactive=JSON.parse(pa.inactive.body),required="ROOT_BOUND_FAILED385_PRIMARY_FOR_ANCESTRY3_RETRY";
ok(oldSpec.state==="INACTIVE_SOURCE_ONLY_GENUINE385_AND_EXACT_REPAIRED_COMPONENT_BOUND","Actual389 frozen incorrect spec state retained");
ok(oldSpec.state!==required,"Old spec demonstrably fails the literal parent-state predicate");
ok(spec.state===required,"Corrected spec selects required parent state");
const specRestore=JSON.parse(pa.spec.body);specRestore.state=oldSpec.state;
same(specRestore,oldSpec,"Only producer spec.state changed");
ok(pb.host.body.includes('require(spec["state"] == "'+required+'"'),"Before host required the correct bound state already");
ok(pa.host.body.includes('require(spec["state"] == "'+required+'"'),"After host retains exact parent-state predicate");
ok(before.outer_reader.body.includes('spec.state==="'+required+'"'),"Before outer verifier required the correct bound state already");
ok(after.outer_reader.body.includes('spec.state==="'+required+'"'),"After outer verifier retains exact parent-state predicate");
same(pa.host.body,once(pb.host.body,pb.spec.record.computed_git_blob,pa.spec.record.computed_git_blob,"Host SPEC_GIT"),"Host algorithm literal except SPEC_GIT");
let wf=pb.workflow.body;
for(const k of ["host","spec"])wf=once(wf,pb[k].record.computed_git_blob,pa[k].record.computed_git_blob,"Workflow "+k);
ok(wf===pa.workflow.body,"Workflow literal except dependent host/spec pins");
const ia=JSON.parse(pb.inactive.body);
ia.controller_git_blob=pa.host.record.computed_git_blob;ia.spec_git_blob=pa.spec.record.computed_git_blob;ia.workflow_git_blob=pa.workflow.record.computed_git_blob;
same(ia,inactive,"Inactive binding changes only three dependent identities");
ok(inactive.state==="INACTIVE_SOURCE_ONLY","Current activation remains inactive");
for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])ok(inactive[k]===null,"Unbound activation "+k);
same(spec.native_prior_debits,{attempts:2,wall_seconds:171,cpu_seconds:144},"Current cumulative native charge remains 2/171/144");
same(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative caps remain 1200/1200");
same(spec.native_limits,oldSpec.native_limits,"Every native process/resource limit literal");
ok(spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.threads===1&&spec.native_limits.per_audit_wall_seconds===60,"8GiB / one thread / audit60 retained");
same(spec.component,oldSpec.component,"Native controller/scope/sources/audits remain literal");
same(spec.parent,oldSpec.parent,"Original385 authority and sole intended carrier remain literal");
same(spec.retained_native_prior,{attempts:1,wall_seconds:154,cpu_seconds:141},"Historical prior378 charge remains separate");
same(spec.output_raw_contract,oldSpec.output_raw_contract,"Native67 + separate2 protocol literal");
ok(spec.output_raw_contract.native_members===67&&spec.output_raw_contract.separate_host_binding_members===2,"Exact 67+2 raw output contract");
same(spec.counts,oldSpec.counts,"All target/context/stage counts retained");
ok(spec.counts.new_modules===3&&spec.counts.full_endpoints===6&&spec.counts.explicit_arguments===27&&spec.counts.native_stages===9,"3 modules / 6 full endpoints / 27 arguments / 9 stages");
ok(spec.counts.retained_parent_objects===1&&spec.counts.retained_parent_context_files===2&&spec.counts.initial_objects===1&&spec.counts.initial_context_files===8&&spec.counts.final_objects===4&&spec.counts.final_context_files===11,"Strict Foundation 1/2 to 1/8 to 4/11");
for(const [k,v] of Object.entries(spec.future))ok(v===null,"Producer future field remains NULL "+k);
let nr=before.native_reader.body;
for(const k of ["spec","host"])nr=once(nr,JSON.stringify(pb[k].record),JSON.stringify(pa[k].record),"Native fixed "+k+" record");
ok(nr===after.native_reader.body,"Native reader algorithm byte-literal outside two fixed records");
let or=before.outer_reader.body;
for(const k of ["host","spec","workflow","inactive"])or=once(or,JSON.stringify(pb[k].record),JSON.stringify(pa[k].record),"Outer fixed "+k+" record");
or=once(or,before.native_reader.record.computed_git_blob,after.native_reader.record.computed_git_blob,"Outer native bridge pin");
ok(or===after.outer_reader.body,"Outer reader algorithm byte-literal outside five identity selectors");
for(const name of ["native_reader","outer_reader"]){Function(after[name].body);ok(true,"Syntax constructed only, not invoked: "+name);}
const bn=JSON.parse(before.native_template.body),an=JSON.parse(after.native_template.body),bo=JSON.parse(before.outer_template.body),ao=JSON.parse(after.outer_template.body);
const expectedN=JSON.parse(before.native_template.body);
expectedN.fixed_recovery385_host_spec=pa.spec;expectedN.source_verifier=after.native_reader.record;
same(expectedN,an,"Native NULL template exact two-field update");
const currentN=Object.keys(an.external_expected);
ok(currentN.length===22&&currentN.every(k=>an.external_expected[k]===null),"All 22 native current external fields remain NULL");
same(an.raw_files,{},"Native raw_files stays empty");
same(an.fixed_scope,bn.fixed_scope,"Native scope exact");
same(an.fixed_binding_template,bn.fixed_binding_template,"Native binding template exact");
for(const k of ["fixed_prior_failure_authority","fixed_prior_failure_root","fixed_prior_failure_peer","fixed_recovery382_host_spec","fixed_recovery382_authority","fixed_recovery385_authority"])same(an[k],bn[k],"Historical authority remains literal "+k);
const expectedO=JSON.parse(before.outer_template.body);
const aliases={host_source:"host",host_spec:"spec",host_workflow:"workflow",inactive_activation:"inactive"};
for(const [role,k]of Object.entries(aliases)){expectedO.fixed[role]=pa[k];expectedO[role]=pa[k];auth(ao.fixed[role],"Outer fixed "+role);same(ao.fixed[role],ao[role],"Outer fixed/direct alias "+role);}
expectedO.source_verifier=after.outer_reader.record;
same(expectedO,ao,"Outer NULL template exact nine-field update");
const nullNames=Object.keys(bo).filter(k=>bo[k]===null);
ok(nullNames.length===15&&nullNames.every(k=>ao[k]===null),"All 15 outer current original/execution fields remain NULL");
for(const role of Object.keys(bo.fixed).filter(k=>!Object.hasOwn(aliases,k)))same(ao.fixed[role],bo.fixed[role],"Outer nonchanged authority literal "+role);
const bnc=JSON.parse(before.native_contract.body),anc=JSON.parse(after.native_contract.body);
const expectedNC=JSON.parse(before.native_contract.body);
for(const [path,value] of [[["verifier"],after.native_reader.record],[["input_template"],after.native_template.record],[["recovery_outer_producer"],pa.host.record],[["recovery_host_spec"],pa.spec.record]])set(expectedNC,path,value);
same(expectedNC,anc,"Native contract exact four identity fields");
ok(anc.copy_original_field_count===43&&anc.copy_original_fields.length===43,"Literal 43-key Foundation copy contract");
same(anc.current_failed385_native_history,bnc.current_failed385_native_history,"Current385 additive native history literal");
same(anc.receipt_history,bnc.receipt_history,"Historical378 receipt history literal");
same(anc.charged_prior,{attempts:2,wall_seconds:171,cpu_seconds:144},"Native contract cumulative charge exact");
const boc=JSON.parse(before.outer_contract.body),aoc=JSON.parse(after.outer_contract.body),expectedOC=JSON.parse(before.outer_contract.body);
for(const [path,value]of [[["reader"],after.outer_reader.record],[["template"],after.outer_template.record],[["source_host"],{host:pa.host.record,spec:pa.spec.record,workflow:pa.workflow.record,inactive:pa.inactive.record}],[["native_reader"],after.native_reader.record],[["native_template"],after.native_template.record]])set(expectedOC,path,value);
same(expectedOC,aoc,"Outer contract exact five identity fields");
same(aoc.failure_paths,boc.failure_paths,"Honest failure-path rules unchanged");
same(aoc.success_paths,boc.success_paths,"Success/nativeReady genuine-path guards unchanged");
same(aoc.artifact_only_roles,boc.artifact_only_roles,"Unheld archive/body qualifications unchanged");
const bnr=JSON.parse(before.native_recipe.body),anr=JSON.parse(after.native_recipe.body),expectedNR=JSON.parse(before.native_recipe.body);
expectedNR.input_template=after.native_template.record;expectedNR.verifier=after.native_reader.record;expectedNR.fixed_outer_custody[0]=pa.spec.record;
same(expectedNR,anr,"Native recipe changes only three identity records");
let recipe=before.outer_recipe.body;
for(const role of ["host","spec","workflow","inactive"])recipe=once(recipe,pb[role].record.computed_git_blob,pa[role].record.computed_git_blob,"Outer recipe producer "+role);
for(const role of ["outer_template","outer_reader","native_template","native_reader"])recipe=once(recipe,before[role].record.computed_git_blob,after[role].record.computed_git_blob,"Outer recipe reader "+role);
ok(recipe===after.outer_recipe.body,"Outer recipe literal except eight identity pins");
for(const role of ["producer_author_index","native_author_index","native_peer_index","outer_author_index","outer_peer_index"])auth(I.history[role],"Existing evidence index "+role);
ok(I.failure_qualification.originals_held_by_this_task===false,"No actual389 original body inferred from source");
ok(I.failure_qualification.native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER","No measured native-zero claim");
ok(I.failure_qualification.added_native_attempt_charge===0&&I.failure_qualification.added_native_wall_charge===0&&I.failure_qualification.added_native_cpu_charge===0,"No additional native charge from reported preflight failure");
ok(I.failure_qualification.prior_source_gates_missed_exact_spec_state_predicate===true,"Prior source-gate omission explicitly retained");
return {schema:"p196-ancestry3-actual389-matching-control-source-checks-v1",status:"PASS_SOURCE_ONLY_MATCHING_STATE_AND_IDENTITY_PROPAGATION",checks:checks.length,passed:checks.length,failed:0,rows:checks,selected:Object.fromEntries(Object.entries(after).map(([k,v])=>[k,v.record])),producer:Object.fromEntries(Object.entries(pa).map(([k,v])=>[k,v.record])),control_inverse:I.controls_inverse.record,producer_inverse:I.producer_inverse.record,native_scope:{modules:3,full_endpoints:6,arguments:27,stages:9,native_originals:67,separate_originals:2,copy_fields:43},prior_native_charge:{attempts:2,wall_seconds:171,cpu_seconds:144},cumulative_caps:{wall_seconds:1200,cpu_seconds:1200},current_native_external_fields:22,current_outer_external_fields:15,current_fields_all_null:true,raw_files_empty:true,source_only:true,actual_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0,provider_original_requests:0,ref_mutations:0,old_gate_reinvocations:0,source_predicate_scope:"Exact saved producer spec, host require_parent, and existing outer reader now require the same parent state. This is not an actual389 original-evidence replay."};
}
