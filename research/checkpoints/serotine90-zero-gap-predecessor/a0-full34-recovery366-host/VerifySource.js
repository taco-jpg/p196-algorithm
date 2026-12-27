"use strict";
function verifyFull34Failed366RecoverySource(input, U) {
  const checks=[];
  const need=(v,label)=>{if(!v)throw new Error("Recovery source check failed: "+label);checks.push(label);};
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
  const eq=(a,b)=>canon(a)===canon(b);
  const pin=r=>{
    need(r&&Number.isSafeInteger(r.bytes??r.size)&&typeof r.sha256==="string","complete byte projection");
    if(r.bytes!==undefined&&r.size!==undefined)need(r.bytes===r.size,"conflicting byte counts rejected");
    if(r.git_blob!==undefined&&r.computed_git_blob!==undefined)need(r.git_blob===r.computed_git_blob,"conflicting Git identities rejected");
    return {bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob};
  };
  const exact=(a,b,label)=>need(eq(pin(a),pin(b)),label);
  const held=(x,label)=>{
    const raw=x.raw??x.body;need(typeof raw==="string","whole source held "+label);
    exact(id(raw),x.record,"whole source identity "+label);return raw;
  };
  const fn=(source,name)=>{
    const m=new RegExp("^([ ]*)def "+name+"\\(","m").exec(source);
    need(!!m,"literal function exists "+name);
    const indent=m[1].length,start=m.index,rest=source.slice(start+m[0].length),next=/^([ ]*)(?:def|class) /gm;
    let n;while((n=next.exec(rest)))if(n[1].length<=indent)return source.slice(start,start+m[0].length+n.index);
    return source.slice(start);
  };
  const has=(source,parts,label)=>{for(const p of parts)need(source.includes(p),label+" "+p);};
  need(input.schema==="p196-full34-failed366-recovery-complete-source-input-v1"&&input.qualification==="SOURCE_ONLY_NO_ACTUAL_OR_SYNTHETIC_INVOCATION","exact source-only input");
  need(Object.keys(input.selected).length===29&&Object.keys(input.before).length===5,"complete29 selected/five historical files");
  held(input.utility,"byte utility");
  const files={};for(const [p,x] of Object.entries(input.selected))files[p]=held(x,p);
  const before={};for(const [k,x] of Object.entries(input.before))before[k]=held(x,"before "+k);
  const provenance={};for(const [k,x] of Object.entries(input.provenance))provenance[k]=held(x,"provenance "+k);
  const inverse=JSON.parse(held(input.inverse,"complete positioned inverse"));
  const spec=JSON.parse(files[input.paths.spec]),oldSpec=JSON.parse(before.spec);
  const host=files[input.paths.host],selector=files[input.paths.selector],workflow=files[input.paths.workflow],activation=JSON.parse(files[input.paths.activation]);
  need(inverse.schema==="p196-full34-failed366-recovery-complete-inverse-v1"&&inverse.pairs.length===29,"whole inverse29 pairs");
  need(eq(inverse.counts,{pairs:29,changed_pairs:5,literal_copies:24,stages:27,positions:27}),"complete inverse counts29/27/27");
  let stageCount=0,positionCount=0;
  for(const pair of inverse.pairs){
    const final=files[pair.after_path];need(typeof final==="string","inverse selected path "+pair.after_path);
    exact(id(final),pair.after_record,"inverse selected identity "+pair.tag);
    let initial=pair.kind==="EXACT_CHANGED_BODY"?before[pair.tag]:final;
    exact(id(initial),pair.before_record,"inverse prior identity "+pair.tag);
    let current=initial;
    for(const stage of pair.stages){
      exact(id(current),stage.before_record,"stage before "+stage.label);
      const positions=stage.positions;need(positions.length===1,"one complete positioned stage span "+stage.label);
      const p=positions[0];need(current.slice(p.utf16_start,p.utf16_end)===p.before,"exact before span "+stage.label);
      need(U.utf8Encode(current.slice(0,p.utf16_start),U.LIMITS.logical_record_bytes).length===p.utf8_start,"exact UTF8 position "+stage.label);
      current=current.slice(0,p.utf16_start)+p.after+current.slice(p.utf16_end);
      exact(id(current),stage.after_record,"stage after "+stage.label);stageCount++;positionCount++;
    }
    need(current===final,"forward full reconstruction "+pair.tag);
    for(const stage of [...pair.stages].reverse()){
      const p=stage.positions[0];need(current.slice(p.utf16_start,p.utf16_start+p.after.length)===p.after,"exact reverse span "+stage.label);
      current=current.slice(0,p.utf16_start)+p.before+current.slice(p.utf16_start+p.after.length);
      exact(id(current),stage.before_record,"reverse stage identity "+stage.label);
    }
    need(current===initial,"reverse full reconstruction "+pair.tag);
    if(pair.kind==="LITERAL_COPY")need(pair.stages.length===0&&eq(pair.before_record,pair.after_record),"literal copy "+pair.tag);
  }
  need(stageCount===27&&positionCount===27,"all positioned changes accounted");
  const corrected=JSON.parse(provenance.two_path_spec),twoPath=JSON.parse(provenance.two_path_inverse);
  const onlyTwo=JSON.parse(before.spec);
  onlyTwo.accepted_next18_input.root_review_file=corrected.accepted_next18_input.root_review_file;
  onlyTwo.accepted_next18_input.peer_review_file=corrected.accepted_next18_input.peer_review_file;
  need(eq(onlyTwo,corrected),"historical runtime repair is exactly two authority paths");
  need(typeof twoPath==="object"&&provenance.two_path_inverse.includes("root_review_file")&&provenance.two_path_inverse.includes("peer_review_file"),"two-path complete history retained");
  const base="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-recovery366-host";
  const component=spec.component,rows=Object.fromEntries(spec.source_files.map(r=>[r.path,r]));
  need(spec.schema==="p196-a0-full34-recovery366-host-spec-v1"&&spec.source_files.length===24&&Object.keys(rows).length===24,"exact source map24");
  need(spec.workflow.packet_directory===base,"exact recovery packet path");
  for(const row of spec.source_files)exact(input.selected[row.path].record,row,"complete selected source-map row "+row.path);
  for(const field of ["component","counts","native_limits","preparation_limits","parent_native_contract","producer_reference","retained356","retained356_producer_reference","retained356_native_contract","retained352","retained352_producer_reference","retained352_accepted_prefix","retained356_context_records","retained356_native_original_records","accepted_next18","host_binding_export","output_raw_contract","compact_parent"])
    need(eq(spec[field],oldSpec[field]),"unchanged literal scope/authority "+field);
  const core=files[component.directory+"/a0_full34.py"],scope=JSON.parse(files[component.directory+"/scope.json"]);
  exact(input.selected[component.directory+"/a0_full34.py"].record,component.controller,"literal native controller");
  need(component.controller.computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194"&&component.spec.computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5","selected native648 controller/scope");
  need(eq(component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:34,native_stages:6}),"fixed full34 scope2/2/34/6");
  need(scope.targets.length===2&&scope.targets.every(t=>t.full_statements.length===1&&t.full_statements[0].explicit_arguments===17),"two complete full17 target callers");
  need(eq(component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&component.native_prior_debits.wall_seconds===0&&component.native_prior_debits.cpu_seconds===0,"native group1200/prior0");
  need(spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.threads===1&&spec.native_limits.per_audit_wall_seconds===60&&spec.native_limits.cleanup_wall_seconds===3,"unchanged finite native limits");
  need(scope.counts.retained_parent_objects===27&&scope.counts.retained_parent_context_files===66&&scope.counts.initial_context_files===70&&scope.counts.final_context_objects===29&&scope.counts.final_context_files===72,"strict27/66 to27/70 to29/72");
  need(spec.counts.accepted_dependency_compiles===0&&spec.counts.accepted_dependency_replays===0&&spec.counts.accepted_dependency_audits===0&&spec.counts.canonical_ledger_entries_added===0,"zero accepted native reruns or ledger credit");
  for(const [key,filename] of [["controller","a0_full34.py"],["spec","scope.json"],["binding_template","run-binding.inactive.json"],["parent_helper","helpers/accepted_next18_parent.py"]])
    exact(rows[component.directory+"/"+filename],component[key],"component alias "+key);
  for(const [field,pinField,name] of [["root_review_file","root_admission_record","root.original.json"],["peer_review_file","independent_review_record","peer.original.json"]]){
    const path=spec.accepted_next18_input[field];
    need(path===base+"/accepted349/"+name&&path in rows,"correct authority path "+field);
    exact(rows[path],spec.accepted_next18[pinField],"exact authority alias "+field);
  }
  need(spec.transport.path===base+"/helpers/custody_transport.py","exact transport alias");
  exact(rows[spec.transport.path],spec.transport,"literal transport helper");
  for(const [role,pathKey,pinKey] of [["retained_audit","root_custody_review_file","root_custody_review_record"],["parent","root_custody_review_file","root_custody_review_record"],["parent","independent_custody_review_file","independent_custody_review_record"]]){
    const p=spec[role];need(p[pathKey] in rows,"selected custody alias "+role+"/"+pathKey);
    exact(rows[p[pathKey]],p[pinKey],"exact custody alias "+role+"/"+pathKey);
  }
  const parent=spec.parent,retained=spec.retained_audit,root=JSON.parse(provenance.root_diagnostic),peer=JSON.parse(provenance.independent_diagnostic);
  const expectedExecution={};for(const k of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","runner_temp","os_defpath","terminal_outcome"])expectedExecution[k]=parent[k];
  need(eq(root.execution,expectedExecution)&&eq(peer.execution,expectedExecution),"genuine Root85/peer572 execution");
  need(root.check_count===85&&peer.check_count===572&&root.status==="VERIFIED_PRE_NATIVE_PATH_FAILURE_COMPLETE_CUSTODY_ZERO_PROOF_CREDIT"&&peer.status==="PASS_INDEPENDENT_PRE_NATIVE_FAILURE_AND_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT","both completed custody reviews");
  need(parent.independent_custody_review==="c26c8a7b0c3a38c997ef1442ec44315494145a03"&&parent.root_custody_review==="7577b545983bf56af1dfa47cce3d74ada8744f76","genuine custody review pins");
  need(eq(parent.artifact,{id:17972463584,bytes:7259174803,sha256:"2b5d3627f46e00ea2fde12d23f0e6026379c47013fecefb399ccee87bf3da4f9"}),"sole unused current366 archive");
  need(parent.regular_files===1872&&parent.primary_payload_files===1871&&parent.output_prefix==="p196-a0-full34-post-audit-evidence/","exact observed current366 inventory/root");
  exact(parent.primary_binding_record,root.current_output_binding_record,"Root current366 binding");
  exact(parent.primary_binding_record,peer.custody.primary_binding_record,"peer current366 binding");
  need(root.output_primary.id===parent.artifact.id&&root.output_primary.size_in_bytes===parent.artifact.bytes&&root.output_primary.digest==="sha256:"+parent.artifact.sha256&&eq(peer.custody.output_primary,root.output_primary),"same original artifact descriptor");
  need(eq(root.host_failure.value,parent.observed_failure)&&parent.observed_failure.type==="FileNotFoundError"&&parent.observed_host_status==="FAILED_NO_FULL34_ACCEPTANCE","precise failed producer boundary");
  need(eq(parent.binding_export_report,root.binding_export_metadata.value.report),"genuine printed binding-export metadata retained");
  exact(parent.binding_export_record,root.binding_export_metadata.value.record,"unheld original export receipt byte pin");
  need(parent.observed_component_started===false&&parent.observed_component_closed===false&&parent.observed_native_failure===null&&parent.observed_accepted349_input===null,"no invented current component evidence");
  need(parent.native_wall_debit===0&&parent.native_cpu_debit===0&&peer.conclusion.current_native_stages===0&&peer.conclusion.new_mathematical_endpoints===0,"genuine zero-native debit");
  need(retained.artifact.id===17971991313&&spec.forbidden_artifact_ids.includes(17971991313)&&!spec.forbidden_artifact_ids.includes(parent.artifact.id),"closed362 distinct from current366");
  need(retained.artifact.bytes===6125726744&&retained.primary_payload_files===412&&retained.regular_files===413,"exact retained362 authority");
  for(const idn of [17969286790,17966102054,17964920078,17951617177])need(spec.forbidden_artifact_ids.includes(idn),"historical endpoint forbidden "+idn);
  need(parent.nested_audit_member==="original/current-audit-primary.zip"&&retained.nested_current356_member==="original/current356-primary.zip"&&spec.retained356.nested_current352_member==="original/current352-primary.zip","fixed nested path route");
  need(spec.paths.archive==="original/current366-primary.zip"&&spec.paths.derived_next18_archive==="derived/accepted349-primary.zip"&&spec.paths.parent_snapshot==="parentRecovery","physical current and single temporary349 distinction");
  need(spec.limits.parent_max_archive_bytes===12884901888&&spec.limits.parent_expanded_bytes===12884901888&&spec.limits.nested_audit_expanded_bytes===12884901888&&spec.limits.nested356_expanded_bytes===10737418240&&spec.limits.nested352_expanded_bytes===5368709120&&spec.limits.nested349_expanded_bytes===5368709120&&spec.limits.collection_total_bytes===17179869184,"explicit finite12/12/10/5/5/16GiB custody bounds");
  const sf=fn(host,"source_preflight"),run=fn(host,"run"),outer=fn(host,"authenticate_failed366"),audit=fn(host,"authenticate_audit_primary"),auth=fn(host,"validate_failed366_authorities"),alias=fn(host,"validate_authority_source_paths");
  need(sf.indexOf("validate_authority_source_paths(spec)")<sf.indexOf("source = h.current_environment")&&sf.indexOf("validate_failed366_authorities(spec, workspace)")<sf.indexOf('directory = workspace / safe_relative(spec["component"]["directory"])'),"authority aliases and complete reviews before native helper intake");
  has(sf,["len(records) == 28",'for row in spec["source_files"]:',"expected_record(actual, projected(row)"],"exact preflight closure");
  has(alias,["root_review_file","peer_review_file",'peer_path in rows','transport in rows','component["directory"]','root_custody_review_file'],"complete runtime alias guard");
  has(auth,["root[\"execution\"] == execution","peer[\"execution\"] == execution","artifact[\"size_in_bytes\"] == p[\"artifact\"][\"bytes\"]","conclusion[\"native_acceptance\"] is False","conclusion[\"second_lookup_reached\"] is False"],"genuine Root/peer pre-intake joins");
  need(run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)")&&run.indexOf("self.acquire(token)")<run.indexOf("self.authenticate_failed366(path)")&&run.indexOf("self.authenticate_failed366(path)")<run.indexOf("self.execute_component()"),"one current metadata/acquisition then full custody then native");
  need((run.match(/self\.acquire\(/g)||[]).length===1&&!(outer+audit).includes(".acquire("),"no historical endpoint acquisition in nested readers");
  has(outer,['self.bound_inventory(archive,p,lim["parent_expanded_bytes"]','self.stream_member(archive,members[prefix+name],files[name])','self.parent_binding_record = identity(binding_raw)','with archive.open(members[prefix+p["nested_audit_member"]],"r") as audit_stream:','audit_stream.seekable()','with zipfile.ZipFile(audit_stream,"r") as audit_zip:','self.authenticate_audit_primary(audit_zip)'],"whole current366 then virtual362");
  need(outer.indexOf("for name in sorted(files")<outer.indexOf("self.authenticate_audit_primary(audit_zip)")&&outer.indexOf('new_json(self.out/"receipts/current366-parent-validation.json"')<outer.indexOf("self.current366_authenticated = True"),"full authentication and receipt before current-ready state");
  has(outer,['len(source["source_records"]) == 26','source["source_records"] == ref["source_records"]','partial == expected_partial','len(expected_partial) == 36','exported == p["binding_export_report"]','binding["observed_accepted349_input"] is None','binding["observed_full34_acceptance"] is None','binding["exact_runtime_zip_retained"] is None'],"literal failed366 source and absence/partial boundaries");
  need(outer.includes('"partial_input_files_retained_only":36')&&outer.includes('"new_mathematical_credit":0')&&!outer.includes("self.component.CompactInput("),"partial inputs never become accepted installation");
  need(audit.includes('self.spec["retained_audit"]')&&audit.includes('self.audit_archive_record')&&audit.includes('self.audit_binding_record')&&!audit.includes('zipfile.ZipFile(path')&&!audit.includes('self.parent_binding_record ='),"retained362 view identity stays distinct");
  has(audit,['lim["nested_audit_expanded_bytes"]','with archive.open','self.authenticate_retained356(retained)'],"bounded virtual362 route");
  for(const n of ["complete_record","byte_record","validate_full34_input_contract","bound_inventory","authenticate_retained352_and349","authenticate_retained356","actual_component_binding","export_original_component_bindings"])
    need(fn(host,n)===fn(before.host,n),"literal unchanged proven method "+n);
  need(fn(host,"execute_component").replaceAll("p196-a0-full34-recovery366","p196-a0-full34-post-audit")===fn(before.host,"execute_component"),"native execution method only outer diagnostic namespace change");
  const materialize=fn(host,"materialize_parent27");
  has(materialize,["self.current366_authenticated and self.audit_authenticated and self.remaining3_authenticated","known[\"evidence_members\"].items()","len(records) == inp[\"files\"] == 38","self.workspace/safe_relative(inp[role])"],"strict unchanged38 accepted349 materialization");
  const retirement=fn(host,"retire_derived_next18");
  need(retirement.indexOf('file_record(self.out/self.spec["paths"]["archive"]')<retirement.indexOf("target.unlink()")&&retirement.indexOf('expected_record(rec,self.nested_record')<retirement.indexOf("target.unlink()"),"single temporary349 retirement after outer and derived reauthentication");
  has(retirement,["self.gate is None or self.component_closed","before.st_nlink == 1",'self.spec["parent"]["artifact"]["bytes"]'],"safe post-close retirement");
  const oldCollect=fn(before.host,"collect"),oldClose=fn(before.host,"close"),oldAudit=fn(before.host,"authenticate_audit_primary");
  const literalKeys=source=>new Set([...source.matchAll(/"([a-zA-Z_][a-zA-Z0-9_]*)"\s*:/g)].map(m=>m[1]));
  for(const [varname,body,label] of [["binding",oldCollect,"old collector"],["result",oldClose,"old result"],["validated",oldAudit,"old validation"]]){
    const keys=literalKeys(body),accesses=[...new Set([...outer.matchAll(new RegExp(varname+'\\["([a-zA-Z_][a-zA-Z0-9_]*)"\\]','g'))].map(m=>m[1]))];
    for(const key of accesses)need(keys.has(key),label+" emitted field "+key);
  }
  const ref=spec.failed366_producer_reference;
  need(Object.keys(ref.source_records).length===26,"complete original366 source map26");
  for(const [tag,record] of Object.entries({host:ref.host,spec:ref.spec,selector:ref.selector,workflow:ref.workflow}))exact(record,input.before[tag].record,"historical producer "+tag);
  const sourceRecords={};for(const tag of ["host","spec","selector","workflow"])sourceRecords[input.before[tag].path]=pin(input.before[tag].record);
  for(const row of oldSpec.source_files)sourceRecords[row.path]=pin(row);
  sourceRecords[oldSpec.parent.root_custody_review_file]=pin(oldSpec.parent.root_custody_review_record);
  need(eq(sourceRecords,ref.source_records),"original26 source closure reconstructed exactly");
  need(Object.keys(spec.accepted_next18.evidence_members).length===35&&spec.accepted_next18_input.files===38,"original35+binding+two reviews and failed36 distinction");
  need(spec.output_raw_contract.success_native_files===49&&spec.output_raw_contract.separate_original_host_binding_files===2&&spec.host_binding_export.prefix==="FULL34_HOST_BINDING"&&spec.host_binding_export.first_transfer_id===8600000000,"unchanged native49 plus two original binding frames");
  need(spec.host_binding_export.native_raw_members_added===0&&spec.host_binding_export.original_bytes_rewritten===0&&spec.host_binding_export.missing_originals_synthesized===0,"literal no invented export bytes");
  const collection=fn(host,"collect"),close=fn(host,"close");
  has(collection,['"p196-a0-full34-recovery366-complete-custody-v1"','"current366_parent_artifact":art','"whole_current366_verified":verified','"retained_audit_carrier":spec["retained_audit"]["artifact"]','"whole_audit_materializations":0','"native_acceptance_claimed_by_collector":False','FULL34_RECOVERY366_CUSTODY'],"separate current collector identity");
  has(close,['"whole_current366_record":self.archive_record','"original_failed366_outcome":self.observed_failed366','"virtual_audit_record":self.audit_archive_record','"native_scope":self.spec["component"]["unchanged_scope"]'],"honest current close contract");
  need(spec.companion.max_files===2048&&spec.companion.max_selected_bytes===1610612736&&spec.companion.maximum_upload_roots===9&&spec.companion.maximum_upload_path_bytes===4096,"same bounded optional selection");
  has(selector,['binding["whole_current366_verified"] is True','result["current366_complete_byte_authority_validated"] is True','receipts/current366-parent-validation.json','"original_failed366_artifact":spec["parent"]["artifact"]','"retained_audit_artifact":spec["retained_audit"]["artifact"]','matched == set(physical)','len(upload_relative) == len(set(upload_relative))','OMITTED_NO_PARTIAL_COMPANION_SELECTION','native_acceptance_changed'], "optional complete selection and exact short roots");
  has(selector,['spec["paths"]["archive"] not in selected_names','spec["paths"]["derived_next18_archive"] not in selected_names','("original/","derived/","input/","accepted27-input/")','"copies":0,"hardlinks":0'], "exclude regular recursive archives and expanded inputs");
  need(activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null&&Object.values(spec.future).every(x=>x===null),"future execution and activation remain NULL");
  need(activation.parent_artifact_id===parent.artifact.id&&activation.workflow_path===spec.workflow.active_path&&activation.workflow_name===spec.workflow.name&&activation.job_name===spec.workflow.job_name,"exact current-parent inactive activation");
  for(const [field,tag]of [["controller_git_blob","host"],["spec_git_blob","spec"],["selector_git_blob","selector"],["workflow_git_blob","workflow"]])
    need(activation[field]===input.selected[input.paths[tag]].record.computed_git_blob,"exact activation pin "+tag);
  need(host.includes('SPEC_GIT = "'+input.selected[input.paths.spec].record.computed_git_blob+'"'),"final host spec pin");
  const sh=JSON.parse(/^HOST = (.+)$/m.exec(selector)[1]);exact(sh,input.selected[input.paths.host].record,"final selector host pin");
  for(const tag of ["host","spec","selector"])need(workflow.includes(input.selected[input.paths[tag]].record.computed_git_blob),"workflow exact source pin "+tag);
  need(workflow.includes("      - "+spec.workflow.active_path)&&workflow.includes("      - "+spec.branch)&&!workflow.includes(".github/workflows/serotine90-a0-full34-post-audit.yml"),"isolated own-path push trigger");
  has(workflow,["timeout-minutes: 90","ulimit -v 8388608","include-hidden-files: true","compression-level: 0","if: always()","steps.primary.outcome == 'success'","continue-on-error: true","timeout-minutes: 5"],"unchanged finite primary and optional upload behavior");
  need(workflow.indexOf("a0_full34_host.py preflight")<workflow.indexOf("a0_full34_host.py run")&&workflow.indexOf("id: primary")<workflow.indexOf("id: compact"),"preflight before intake and optional after primary");
  const suffix=String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}";
  need(workflow.includes("name: a0-full34-recovery366-"+suffix)&&workflow.includes("name: a0-full34-recovery366-compact-"+suffix),"distinct current primary and optional names");
  need(eq(input.operations,{provider_requests:0,native_invocations:0,python_invocations:0,actual_verifier_invocations:0,reference_mutations:0,old_suite_reruns:0})&&eq(input.operations,inverse.operations),"source-only operations no old suites");
  return {schema:"p196-full34-failed366-recovery-author-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_NATIVE_EXECUTION",checks,check_count:checks.length,selected:Object.fromEntries(Object.entries(input.paths).map(([k,p])=>[k,input.selected[p].record])),inverse:input.inverse.record,counts:inverse.counts,runtime_files:29,source_records:28,current_parent:parent.artifact,retained_audit:retained.artifact,native_scope:component.unchanged_scope,activation:"INACTIVE_NULL",operations:input.operations,authorship:"ZeroGap authored this recovery and earlier outer transport plumbing. Unchanged native648 and historical Root85/peer572/source reviews are reused without execution."};
}
