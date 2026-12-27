"use strict";
function checkAncestry3Recovery382HostSource(I,U){
  const checks=[];function c(name,ok){if(!ok)throw Error(name);checks.push({name,pass:true});}
  const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>stable(a)===stable(b);
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  const pool=I.pool;for(const [g,w]of Object.entries(pool)){const r=U.rawIdentity(U.utf8Encode(w.body,33554432));c("whole pooled bytes "+g,eq(pin(r),pin(w.record))&&r.computed_git_blob===g);}
  const body=r=>{const g=typeof r==="string"?r:(r.computed_git_blob||r.git_blob);c("complete source body "+g,!!pool[g]);return pool[g].body;};
  const H=body(I.selected.host),S=JSON.parse(body(I.selected.spec)),W=body(I.selected.workflow),A=JSON.parse(body(I.selected.activation));
  const DH=body(I.donor.host),DS=JSON.parse(body(I.donor.spec));
  const N=JSON.parse(body(S.component.scope)),NC=body(S.component.controller),NB=JSON.parse(body(S.component.inactive_binding));
  const method=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);c("bounded source span "+a,i>=0&&j>i);return s.slice(i,j);};
  c("selected source gate status",I.status==="SOURCE_ONLY_COMPLETE_RECOVERY382_NO_RUNTIME_INVOCATION");
  c("exact host/spec pin",H.includes('SPEC_GIT = "'+I.selected.spec.computed_git_blob+'"'));
  c("current native fixed23171",S.component.controller.computed_git_blob==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49");
  c("current native fixed2954",S.component.scope.computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039");
  c("current native fixed0def",S.component.inactive_binding.computed_git_blob==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38");
  c("complete native selection literal",eq(S.component,DS.component));
  c("full native limits and Foundation/R95 literal",eq(S.native_limits,DS.native_limits)&&eq(S.runtime,DS.runtime)&&eq(S.foundation,DS.foundation));
  c("full native prior unchanged1/154/141",eq(S.native_prior_debits,{attempts:1,wall_seconds:154,cpu_seconds:141})&&eq(N.prior_native_costs,S.native_prior_debits));
  c("same1200 cumulative native cap",eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(N.native_group_caps,S.native_group_caps));
  c("literal3/6/27/9 and67 originals",eq(S.counts,DS.counts)&&S.counts.new_modules===3&&S.counts.full_endpoints===6&&S.counts.explicit_arguments===27&&S.counts.native_stages===9&&S.output_raw_contract.native_members===67);
  c("new382 actual source binding",S.parent.source_commit==="be76349951d439fa5634f42cbaede6ced1f0ae8c"&&S.parent.base_commit==="74b83e3e71bb571da9b9460922ce34e99cff9ccf"&&S.parent.run_id===52132763856&&S.parent.job_id===161203250398&&S.parent.attempt===1);
  c("new382 exact observed primary",eq(S.parent.artifact,{id:17985147567,bytes:1225176904,sha256:"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"}));
  c("new382 complete observed84+binding",S.parent.payload_files===84&&S.parent.regular_files===85&&S.parent.primary_binding_record.computed_git_blob==="55352a46b5dd3dc81ca2de9fa0a22d1c00967ed5");
  c("retained378 exact past parent literal",eq(S.retained378,DS.parent));
  c("retained378 exact original producer literal",eq(S.retained378_producer,DS.current_parent_producer));
  c("old full93 and compact320 contracts literal",eq(S.producer,DS.producer)&&eq(S.compact320,DS.compact320));
  c("new artifact differs from both closed inputs",![S.retained378.artifact.id,S.retained_companion.artifact.id].includes(S.parent.artifact.id));
  c("current source template execution remainsNULL",Object.values(S.future).every(v=>v===null));
  c("inactive current activation",A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null);
  c("exact current activation pins",A.controller_git_blob===I.selected.host.computed_git_blob&&A.spec_git_blob===I.selected.spec.computed_git_blob&&A.workflow_git_blob===I.selected.workflow.computed_git_blob&&A.parent_artifact_id===17985147567);
  c("workflow pins whole current source",W.includes(I.selected.host.computed_git_blob)&&W.includes(I.selected.spec.computed_git_blob));
  c("workflow least-privilege inherited",W.includes("contents: read")&&W.includes("actions: read")&&W.includes("persist-credentials: false"));
  c("whole primary always uploaded with hidden originals",W.includes("if: always()")&&W.includes("include-hidden-files: true")&&W.includes("compression-level: 0")&&W.includes(S.paths.output_directory));
  c("no optional archive output added",!W.includes("selector")&&!W.includes("continue-on-error"));
  c("same fixed native workflow bound",W.includes("ulimit -v 8388608")&&W.includes("timeout --signal=TERM --kill-after=3s 3300s")&&W.includes("timeout-minutes: 90"));
  const src={};for(const row of DS.source_files)src[row.path]=pin(row);src[DS.workflow.controller_path]=pin(I.donor.host);src[DS.workflow.spec_path]=pin(I.donor.spec);src[DS.workflow.inactive_path]=pin(I.donor.workflow);
  c("whole executed382 source26 table",eq(src,S.current_parent_producer.source_records)&&Object.keys(src).length===26);
  c("actual382 activation identity",S.current_parent_producer.sources.activation.computed_git_blob==="07e7ad59a95f244a205b589553be966c189cd768");
  c("new382 preserves exact source writer layout",S.current_parent_producer.source_snapshot_mode==="FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE");
  c("full source closure24 plus three",S.source_files.length===24&&S.source_file_count===24&&S.source_preflight_count===27);
  c("no duplicate source path",new Set(S.source_files.map(r=>r.path)).size===24);
  for(const row of S.source_files){c("actual full runtime source "+row.path,eq(pin(U.rawIdentity(U.utf8Encode(body(row),33554432))),pin(row)));}
  for(const row of DS.source_files.filter(r=>r.path.startsWith(DS.component.directory+"/"))){const match=S.source_files.find(r=>r.path===row.path);c("literal native runtime row "+row.path,!!match&&eq(pin(row),pin(match)));}
  c("whole inverse format",I.inverse.schema==="p196-critical-ancestry3-recovery382-full-inverse-v1"&&I.inverse.position_units==="UTF16_CODE_UNITS");
  for(const pair of I.inverse.pairs){
    const old=pair.before?body(pair.before.record):"",next=body(pair.after.record);let s=old;
    for(const st of pair.stages){const ps=[...st.positions].sort((a,b)=>a-b);c("nonoverlapping spans "+pair.after.path+" "+st.label,ps.every((p,i)=>Number.isSafeInteger(p)&&p>=0&&(!i||p>=ps[i-1]+st.before.length)));
      for(const p of ps.slice().reverse()){c("forward exact span "+pair.after.path+" "+st.label,s.slice(p,p+st.before.length)===st.before);s=s.slice(0,p)+st.after+s.slice(p+st.before.length);}
    }
    c("complete forward source "+pair.after.path,s===next);
    for(const st of pair.stages.slice().reverse()){const ps=[...st.positions].sort((a,b)=>a-b);const qs=ps.map((p,i)=>p+i*(st.after.length-st.before.length));for(const p of qs.slice().reverse()){c("reverse exact span "+pair.after.path+" "+st.label,s.slice(p,p+st.after.length)===st.after);s=s.slice(0,p)+st.before+s.slice(p+st.after.length);}}
    c("complete inverse source "+pair.after.path,s===old);
  }
  c("all28 selected runtime inverse pairs",I.inverse.pairs.length===28);
  const gate=method(H,"def source_preflight(","class AncestryRuntimeHost"),run=method(H,"    def run(self):","    def close(self, failure):");
  c("required parent guard first",gate.indexOf("require_parent(spec)")<gate.indexOf("h.current_environment(spec)"));
  c("actual382 authority before native module import",gate.indexOf("validate_current382_authority(spec,current_raw)")<gate.indexOf("component = verified_module("));
  c("full past378 authority retained separately",gate.includes("validate_retained378_authority(spec,authority_raw,root_raw,peer_raw)"));
  c("new382 is sole acquire",run.includes("path = self.acquire(token)")&&run.includes("self.authenticate_current382(path)")&&!run.includes("authenticate_retained378("));
  c("native strictly after complete local restoration",run.indexOf("self.authenticate_current382(path)")<run.indexOf("self.materialize_runtime()")&&run.indexOf("self.materialize_runtime()")<run.indexOf("self.execute_component()"));
  c("only one auth acquire expression",H.split("self.acquire(token)").length===2);
  c("no direct closed endpoint literal",!H.includes("/actions/artifacts/17982840804/")&&!H.includes("/actions/artifacts/17981385223/"));
  const cur=method(H,"    def authenticate_current382(","    def authenticate_retained378(");
  c("whole84 inventory bijection",cur.includes('len(files) == b["copied_files"] == 84')&&cur.includes('set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"}'));
  c("every current payload byte authenticated",cur.includes("for name,record in sorted(files.items()):")&&cur.includes("self.stream_member(archive,members[prefix+name],projected(record),destination)"));
  c("whole378 virtual without second ZIP copy",cur.includes('destination = self.out/"parent382"/safe_relative(name) if name in selected else None')&&cur.includes('selected = set(files)-{whole_name}')&&cur.includes("h.TimedSeekReader(stream,self.retained378_record"));
  c("original382 no current native or binding source",cur.includes('"receipts/current-component-binding.json" not in files')&&cur.includes('"receipts/foundation-copy.original.json" not in files')&&cur.includes('result["component_started"] is False')&&cur.includes('result["native_failure"] is None'));
  c("real host result must be authenticated at intake",cur.includes('result = read_selected("receipts/host-result.json")')&&cur.includes('result["failure"] == {"type":"KeyError","message":"\'computed_git_blob\'"}'));
  c("source-order qualification retained",cur.includes('"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"'));
  const old=method(H,"    def authenticate_retained378(","    def authenticate_retained_companion(");
  c("complete virtual378107 and all106 payloads",old.includes('p["regular_files"] == 107')&&old.includes('p["payload_files"] == 106')&&old.includes("self.stream_member("));
  c("native-style carrier projection remains fixed",old.includes('expected_record(projected(value["current_carrier_record"]),producer["whole_companion_record"],'));
  c("native-style copy projection remains fixed",old.includes('expected_record(projected(original_binding["foundation_copy_receipt_record"]),'));
  c("no temporary378 file materialization",old.includes('with zipfile.ZipFile(view,"r")')&&!old.includes("file_record(path,")&&!old.includes("self.archive_record ="));
  c("virtual376 after whole378",old.includes('self.retained378_authenticated = True')&&old.includes("self.authenticate_retained_companion(view)"));
  const comp=method(H,"    def authenticate_retained_companion(","    def extract_runtime_and_foundation_only(");
  c("three original376 members exact",comp.includes('set(members) == wanted and len(members) == 3')&&comp.includes("h.TimedSeekReader(compact_stream"));
  c("older full93 source layout remains repository-relative",comp.includes('member = "source/"+relative')&&!comp.includes('member = "source/"+relative.replace'));
  const extraction=method(H,"    def extract_runtime_and_foundation_only(","    def materialize_runtime("),oldExtraction=method(DH,"    def extract_runtime_and_foundation_only(","    def materialize_runtime(");
  c("entire212 compact selection reader literal",extraction===oldExtraction);
  const copy=method(H,"    def prepare_component_binding(","    def execute_component(");
  c("physical new382 identifies native copy",copy.includes('"current_carrier_record":native_pin(self.archive_record)')&&copy.includes('whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])'));
  c("virtual old378 distinct copy provenance",copy.includes('"retained378_record":self.retained378_record')&&copy.includes('"retained378_virtual":True')&&copy.includes('"retained378_recovery_authority_record":self.spec["retained378"]["root_recovery_authority_record"]'));
  c("copy prior stays1",copy.includes('"current_native_prior_attempts":1')&&copy.includes('binding["current_native_prior_attempts"] == 1'));
  c("exact one Foundation pair only",copy.includes("exact_paths(self.inputs)")&&copy.includes('"project_objects_installed":1,"project_files_installed":2')&&copy.includes('"other_parent_project_objects_installed":0'));
  const exec=method(H,"    def execute_component(","    def run(self):");
  c("same native class and run entry",exec.includes("self.component.Actual196Ancestry3(self.scope,self.scope_raw,binding,raw)")&&exec.includes("gate.run()")&&exec.includes("gate.close_receipt(failure)"));
  c("current physical primary protected",exec.includes('self.out/self.spec["paths"]["archive"]')&&exec.includes("gate.protected_inputs[str(path)]"));
  c("both current and retained binding originals protected",exec.includes('self.spec["paths"]["current_primary_binding"]')&&exec.includes('self.spec["paths"]["retained378_primary_binding"]')&&exec.includes('"receipts/current382-parent-validation.json"'));
  c("literal67 success export check",exec.includes("range(1,10)")&&exec.includes("len(expected_raw) == 67")&&exec.includes("set(gate.raw_exporter.completed) == expected_raw"));
  const exportNew=method(H,"def export_original_component_binding(","def collect(spec):"),exportOld=method(DH,"def export_original_component_binding(","def collect(spec):");
  c("entire two-original exporter literal",exportNew===exportOld&&eq(S.host_binding_export,DS.host_binding_export));
  c("binding+copy exact protocol",S.host_binding_export.prefix==="ANCESTRY3_HOST_BINDING"&&S.host_binding_export.first_transfer_id===9100000000&&eq(S.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]));
  const collector=method(H,"def collect(spec):","def main():");
  c("new collector schema and marker",collector.includes('"p196-critical-ancestry3-recovery382-complete-custody-v1"')&&collector.includes("ANCESTRY3_RECOVERY382_CUSTODY"));
  c("whole382 physical collector role",collector.includes('"current382_parent_artifact":art')&&collector.includes('"whole_current382_member":spec["paths"]["archive"]'));
  c("old378 virtual collector role",collector.includes('"retained378_virtual":True,"retained378_disk_copies":0')&&collector.includes('"original_retained378_binding":files.get(spec["paths"]["retained378_primary_binding"])'));
  c("actual native unchanged collector scope",collector.includes('"selected_scope":spec["counts"]')&&collector.includes('"native_acceptance_claimed_by_collector":False'));
  c("single original input/child relocation preserved",collector.includes("os.rename(path,target)")&&collector.includes("path.stat().st_dev == out.stat().st_dev"));
  c("partial custody retains originals",collector.includes('"PARTIAL_OUTPUT_INVENTORY"')&&collector.includes('"retained_in_output":True')&&collector.includes('"fallback_upload_paths":fallback'));
  c("no cumulative costs reset in any host path",!H.includes('current_native_prior_attempts=0')&&!H.includes('"charged_prior_native_costs":{"attempts":0'));
  const dcollect=method(DH,"def collect(spec):","def main():"),dresult=method(DH,"    def close(self, failure):","def export_original_component_binding(");
  const fields=(text,obj)=>new Set([...text.matchAll(new RegExp("\\b"+obj+'\\["([^"]+)"\\]','g'))].map(m=>m[1]));
  const written=text=>new Set([...text.matchAll(/"([A-Za-z0-9_]+)"\s*:/g)].map(m=>m[1]));
  const bkeys=written(dcollect),rkeys=written(dresult);
  for(const k of fields(cur,"b"))c("current382 binding reader key supplied by literal b41 collector "+k,bkeys.has(k));
  for(const k of fields(cur,"result"))c("current382 host-result key supplied by literal b41 writer "+k,rkeys.has(k));
  c("same exact transport/runtime helper bytes",eq(S.transport.record,DS.transport.record)&&eq(S.runtime_helper.record,DS.runtime_helper.record));
  c("transport alias projection authenticated",body(S.transport.record).includes('rec.get("computed_git_blob", rec.get("git_blob"))'));
  c("sole token-bearing endpoint remains inherited",!H.includes("urllib.request.Request(")&&!H.includes("requests.get("));
  c("finite custody and native bounds preserved",S.limits.parent_max_archive_bytes===2147483648&&S.limits.parent_expanded_bytes===2147483648&&S.limits.retained378_expanded_bytes===2147483648&&S.limits.collection_total_bytes===4294967296&&S.native_limits.virtual_memory_bytes===8589934592);
  c("actual Root382 authority selected",S.root_authority_source_pending===false&&S.state==="ROOT_BOUND_FAILED382_PRIMARY_FOR_ANCESTRY3_RETRY");
  const RA=JSON.parse(body(S.parent.root_recovery_authority_record));
  c("exact Root382 schema and failed-only state",RA.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&RA.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT");
  c("Root382 records match selected parent",eq(RA.primary_binding_record,S.parent.primary_binding_record)&&eq(RA.root_failure_review_record,S.parent.root_failure_review_record)&&eq(RA.independent_failure_review_record,S.parent.independent_failure_review_record));
  c("Root382 no new native debit",RA.new_native_attempts===0&&RA.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&eq(RA.prior_native_costs,S.native_prior_debits));
  const expectedOriginals=["terminal_jobs","artifacts","source_marker","failure_marker","custody_marker","root_failure_review","independent_failure_review"].sort();
  c("seven complete Root382 originals",eq(Object.keys(RA.originals).sort(),expectedOriginals));
  const markerValues={};for(const [name,w]of Object.entries(RA.originals)){
    c("exact embedded authority original "+name,eq(pin(U.rawIdentity(U.utf8Encode(w.body,33554432))),pin(w.record)));
    if(name.endsWith("_marker")){const prefix={source_marker:"ANCESTRY3_RECOVERY378_SOURCE",failure_marker:"ANCESTRY3_RECOVERY378_HOST_FAILURE",custody_marker:"ANCESTRY3_RECOVERY378_CUSTODY"}[name];
      const cut=w.body.indexOf(prefix+" ");c("genuine timestamped marker prefix "+name,cut>0&&w.body.indexOf(prefix+" ",cut+1)<0);
      markerValues[name]=JSON.parse(w.body.slice(cut+prefix.length+1).trim());}
  }
  c("exact observed KeyError retained",eq(markerValues.failure_marker,{message:"'computed_git_blob'",type:"KeyError"}));
  c("no missing382 original synthesized",markerValues.custody_marker.exact_runtime_archive_verified===false&&markerValues.custody_marker.files===84&&H.includes('export["files"] == {}')&&H.includes('export["missing_originals"] == ["receipts/current-component-binding.json"'));
  const authCode=method(H,"def validate_current382_authority(","def require_retained378(");
  c("whole marker bytes hashed before parsing payload",authCode.indexOf('expected_record(identity(body),row["record"]')<authCode.indexOf('marker_names ='));
  c("bare JSON assumption removed for marker lines",authCode.includes('match = re.fullmatch(pattern,line)')&&authCode.includes('original_json(match.group(1).encode("utf-8")'));
  c("actual parent body-held qualifications explicit",RA.archive_body_held===false&&RA.binding_body_held===false&&RA.host_result_body_held===false&&RA.current_primary_requests===0);
  c("source ownership disclosure",I.authorship.original_host_author===true&&I.authorship.native_retry_author==="ZeroGapReview");
  c("no actual fixture native decoder provider or ref operation",Object.values(I.operations).every(v=>v===0));
  return {schema:"p196-critical-ancestry3-recovery382-author-source-checks-v1",status:"PASS_SOURCE_ONLY_COMPLETE_RECOVERY382_HOST",count:checks.length,checks,selected:I.selected,scope:{modules:3,endpoints:6,arguments:27,stages:9,native_originals:67,separate_originals:2,prior:{attempts:1,wall_seconds:154,cpu_seconds:141}},source_gate_invocations:1,operations:I.operations};
}
