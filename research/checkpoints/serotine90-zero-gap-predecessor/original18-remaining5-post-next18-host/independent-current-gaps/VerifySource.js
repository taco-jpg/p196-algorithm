/* Focused source review of the primary-only post-next18 remaining5 adapter.
   No Python, native proof, provider acquisition, archive fixture, or old source suite. */
function verifyRemainingFivePrimaryHostPeer(I,U) {
  const checks=[];const req=(v,m)=>{if(!v)throw Error("remaining5 primary peer: "+m);checks.push(m);};
  const eq=(a,b)=>U.equalLosslessValues(a,b),same=(a,b,m)=>req(eq(a,b),m);
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const auth=(p,m,g)=>{req(p&&typeof p.body==="string",m+" full body");U.assertIdentity(id(p.body),norm(p.record),m);req(!g||id(p.body).computed_git_blob===g,m+" exact identity");return p.body;};
  const has=(s,x,m)=>req(s.includes(x),m);
  function journal(before,stages,after,label) {
    let cur=before,undo=[];let positions=0;
    for(const stage of stages){
      const ps=[...stage.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16),rev=[];let shift=0,end=-1;
      for(const p of ps){req(Number.isSafeInteger(p.offset_utf16)&&p.offset_utf16>=end&&cur.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before,label+" exact positioned span "+stage.label);end=p.offset_utf16+p.before.length;rev.push({offset:p.offset_utf16+shift,before:p.after,after:p.before});shift+=p.after.length-p.before.length;positions++;}
      for(const p of [...ps].reverse())cur=cur.slice(0,p.offset_utf16)+p.after+cur.slice(p.offset_utf16+p.before.length);
      undo.push(rev);
    }
    req(cur===after,label+" whole forward reconstruction");
    for(const ps of undo.reverse())for(const p of [...ps].sort((a,b)=>b.offset-a.offset)){req(cur.slice(p.offset,p.offset+p.before.length)===p.before,label+" inverse exact span");cur=cur.slice(0,p.offset)+p.after+cur.slice(p.offset+p.before.length);}
    req(cur===before,label+" whole reverse reconstruction");return {stages:stages.length,positions};
  }
  req(I.schema==="p196-current-gaps-remaining5-primary-host-peer-input-v1","Peer source-input schema");
  const P=JSON.parse(auth(I.recovery,"Complete final primary derivation","ae8e85614e132f4bf80cbbd510ab4d1dee510cf1"));
  const B=P.inverse.source_pool;
  const H=auth(P.selected.host,"Selected primary host","a444c2b56ec61c2c4995eebad6e7cb92a74c3aa4");
  const S=JSON.parse(auth(P.selected.spec,"Selected primary spec","4393b1f8521ea128c2b233294171fafc2c838b0c"));
  const C=auth(P.selected.selector,"Selected bounded selector","29381b23a74f735b0464dd8f15bfb46045a71985");
  const W=auth(P.selected.workflow,"Selected inactive workflow","0cf8712ec07b42742db0541f17ea41208e3c73c2");
  const A=JSON.parse(auth(P.selected.activation,"Selected inactive activation","b92bab7012dbcc7af98a3488bd0b63b2190f2201"));
  const oldH=auth(B["af65df013da24236608c9a354c5d98b85b14e20d"],"Earlier immediate-A0 host reference","af65df013da24236608c9a354c5d98b85b14e20d");
  const oldS=JSON.parse(auth(B["56f586758f50ab8ed75aae76fad025b67d790acc"],"Earlier immediate-A0 spec reference","56f586758f50ab8ed75aae76fad025b67d790acc"));
  auth(I.previous_peer,"Established immediate-A0 peer","5b392cfde62e4cbd66b902b8ff1b1c7a5a0495be");
  const journals={};
  for(const [pin,row] of Object.entries(B))auth(row,"Full inverse source "+pin,pin);
  for(const pair of P.inverse.pairs)journals[pair.key]=journal(B[pair.before_ref].body,pair.stages,B[pair.after_ref].body,"Complete inverse "+pair.key);
  req(Object.keys(journals).length===15&&Object.values(journals).reduce((n,r)=>n+r.stages,0)===55&&Object.values(journals).reduce((n,r)=>n+r.positions,0)===94,"Complete15-pair55-stage94-position inverse");
  req(id(JSON.stringify(P.inverse)+"\n").computed_git_blob==="90b7edd716590623098627fdd920b7b854af4219","Whole published compact inverse identity");
  for(const k of ["component","native_limits","preparation_limits","strict_input_selection","host_binding_export","accepted340_carriage"])same(S[k],oldS[k],"Unchanged reviewed "+k);
  req(S.source_files.length===50&&oldS.source_files.length===50,"All50 fixed runtime inputs retained");
  for(let i=0;i<50;i++){const a=S.source_files[i],b=oldS.source_files[i];same(norm(a),norm(b),"Unchanged runtime byte identity "+i);req(a.path===b.path.replace("original18-remaining5-future-a0-host/","original18-remaining5-post-next18-host/"),"Only transport placement namespace changes "+i);}
  const component=JSON.parse(auth(B["0443ff1f0d43c83211cfbd82ba036d055be08e51"],"Exact remaining5 native scope","0443ff1f0d43c83211cfbd82ba036d055be08e51"));
  auth(B["e0e2726211c0956b150783fb0be7c4f4be921af5"],"Unchanged remaining5 controller","e0e2726211c0956b150783fb0be7c4f4be921af5");
  req(component.targets.length===5&&component.counts.new_full_endpoints===7&&component.counts.explicit_arguments===96&&component.counts.native_stages===15,"Fixed five modules/seven endpoints96/fifteen stages");
  same(component.retry_budget,S.component.prior_budget,"Original cumulative charge remains literal");
  same(S.component.prior_budget.aggregate_debit,{wall_seconds:221,cpu_seconds:202},"No reset of221 wall202 CPU charge");
  same(S.component.prior_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged cumulative1200 group caps");
  req(S.strict_input_selection.base_objects===25&&S.strict_input_selection.base_files===60&&S.strict_input_selection.existing_supplier_objects===3&&S.strict_input_selection.accepted340_objects===1,"Strict base25 plus three existing suppliers plus accepted340");
  req(S.counts.parent_objects===29&&S.counts.parent_context_files===74&&S.counts.initial_context_files===84&&S.counts.final_objects===34&&S.counts.final_context_files===89,"Exact29/74 to29/84 to34/89");
  req(!component.targets.some(r=>r.module===component.accepted340.module),"Accepted340 remains outside the new native queue");
  const segment=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b));
  same(segment(H,"def validate_remaining5_input_contract","def source_preflight"),segment(oldH,"def validate_remaining5_input_contract","def source_preflight"),"Strict remaining5 selection guard is byte-literal");
  same(segment(H,"    def actual_component_binding","    def execute_component"),segment(oldH,"    def actual_component_binding","    def execute_component").replace("self.future_a0_authenticated","self.post_next18_authenticated"),"Binding changes only its complete-current-custody predicate");
  same(segment(H,"    def execute_component","    def run"),segment(oldH,"    def execute_component","    def run").replace("remaining5-future-a0-host-preparation-failure","remaining5-post-next18-host-preparation-failure"),"Native invocation is unchanged except failure namespace");
  same(segment(H,"def export_original_component_bindings","def collect"),segment(oldH,"def export_original_component_bindings","def collect"),"Original two-binding exporter is byte-literal");
  const producer=P.producer.files;
  for(const [k,v] of Object.entries(producer)){U.assertIdentity(id(v.raw),norm(v.record),"producer "+k);checks.push("Exact held next18 producer "+k);}
  const producerSpec=JSON.parse(producer.spec.raw);
  same(S.producer_reference.parent,producerSpec.parent,"Literal original accepted A0 parent metadata");
  same(S.producer_reference.accepted_a0,producerSpec.accepted_a0,"Literal original accepted A0 native authority");
  same(S.producer_reference.source_files,producerSpec.source_files,"Literal eighteen-source producer closure inputs");
  const p=S.parent;
  req(p.artifact.id===17964920078&&p.artifact.bytes===2178043270&&p.artifact.sha256==="dfcafa010b1ac0360c66a40672ee4ccd6bef080c98ec27c9e0ba0d232ca66b48","Only genuine current349 primary is selected");
  req(p.source_commit==="7ab35a36e2048d2d73598ce7c0e16427434d18a5"&&p.run_id===52080664428&&p.job_id===161036356606&&p.attempt===1,"Exact current primary source/run/job");
  req(p.regular_files===952&&p.primary_payload_files===951&&p.primary_binding_record.computed_git_blob==="53a73fd7edffcb935d7a440e59587727cf0cb625","Exact complete primary inventory and binding");
  req(p.original_optional_companion.artifact_id===null&&p.original_optional_companion.manifest_body_in_current_primary===false&&p.original_optional_companion.manifest_body_held===false,"Absent companion and manifest remain absent");
  req(S.forbidden_artifact_ids.includes(17962474776)&&!S.forbidden_artifact_ids.includes(17964920078),"Already-used original A0 endpoint remains forbidden");
  req(p.root_custody_review==="3d16ce659a013504553e4b594dd2531a136f3ecd"&&p.root_native_admission===p.root_custody_review&&p.independent_native_review==="af055d51611849b9d1dc484f0ca585973eaf4b85","Only genuine already-completed349 Root and peer authority is bound");
  req(S.skeleton.actual_parent_authority_bound===true&&S.skeleton.adapter_logic_complete===true,"Completed parent authority is distinct from the inactive current gate");
  req(Object.values(S.future).every(v=>v===null),"No future current execution/output authority fabricated");
  req(A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"Current activation remains inactive");
  req(A.parent_artifact_id===p.artifact.id&&A.controller_git_blob===norm(P.selected.host.record).computed_git_blob&&A.spec_git_blob===norm(P.selected.spec.record).computed_git_blob&&A.selector_git_blob===norm(P.selected.selector.record).computed_git_blob&&A.workflow_git_blob===norm(P.selected.workflow.record).computed_git_blob,"All final selected activation pins agree");
  has(H,'require_future_parent_ready(spec)\n    workspace, tmp',"Preflight NULL gate precedes environment/source work");
  has(H,'require_future_parent_ready(self.spec)\n        token = os.environ.get("GH_TOKEN", "")',"Run NULL gate precedes current metadata/provider work");
  const authBody=segment(H,"    def authenticate_post_next18","    def validate_retained_a0_snapshot");
  for(const [needle,label] of [
    ['self.archive_record["bytes"] == p["artifact"]["bytes"]',"Whole current archive byte pin"],
    ['self.archive_record["sha256"] == p["artifact"]["sha256"]',"Whole current archive SHA pin"],
    ['self.read_member(archive,members[binding_name],p["primary_binding_record"])',"Pinned complete binding original"],
    ['set(members) == {prefix+name for name in original_files} | {binding_name}',"Whole ZIP to complete-table bijection"],
    ['len(original_files) == binding["copied_files"] == p["primary_payload_files"]',"Every951 payload accounted"],
    ['p["excluded_post_upload_manifest"] not in members',"Reject absent post-upload manifest as an original member"],
    ['expanded_bytes == sum(info.file_size for info in members.values())',"Exact whole expanded-byte accounting"],
    ['expanded_bytes <= lim["parent_expanded_bytes"]',"Finite whole expansion bound"],
    ['sum(record["bytes"] for record in rows.values()) <= lim["materialized_parent_selected_bytes"]',"Finite materialized snapshot bound"],
    ['for relative in sorted(original_files):',"Iterate every original payload"],
    ['destination = None',"Nonselected originals are authenticated without materialization"],
    ['self.stream_member(archive,members[name],original_files[relative],destination)',"Each original uses inherited complete byte/CRC streaming"],
    ['set(expected_parent)',"Complete parentA0 manifest correspondence"],
    ['expected_record(original_files[name],record,"exact retained parentA0 "+name)',"Every retained A0 original joins its old manifest"],
    ['expected_record(inner_manifest["files"][inner_compact],compact_record',"One exact separately carried compact320"],
    ['len(producer_rows) == ref["source_record_count"] == 18',"All eighteen original next18 source records"],
    ['{name for name in rows if name.startswith(prefix+"source/")}',"No added or missing original source snapshot"],
    ['"original_A0_prior_budget"',"Original A0 prior resource record preserved"],
    ['optional_original(contract["attempt_member"]',"Actual next18 attempt presence and identity checked"],
    ['optional_original(contract["acceptance_member"]',"Actual next18 acceptance presence and identity checked"],
    ['"Actual next18 failure cannot be relabelled as success"',"Success/failure qualification preserved"],
    ['self.validate_retained_a0_snapshot(inner_snapshot,retained_records,compact_record)',"Separate complete retained-A0 validation"],
    ['"retained_A0_archive_live_hash_claimed":False',"No old A0 ZIP live-hash claim"],
    ['"retained_A0_archive_reconstructed":False',"No old A0 ZIP reconstruction"],
    ['"A0_objects_installed":0,"next18_objects_installed":0',"Newer native objects remain outside remaining5 context"]
  ])has(authBody,needle,label);
  const inner=segment(H,"    def validate_retained_a0_snapshot","    def actual_component_binding");
  for(const [needle,label] of [
    ['set(member_records) == set(rows) | {p["manifest_member"]}',"Whole retained A0 selected-member bijection"],
    ['"Missing exact original340 manifest/binding provenance"',"Both historical340 provenance originals retained"],
    ['len(parent_prefixes) == len(set(parent_prefixes)) == 5',"All five original340 current prefixes required"],
    ['"An original340 current source/context/evidence member is missing"',"Every original340 current member required"],
    ['expected_record(original_files[member],record,"unchanged original340 current "+name)',"Original340 current byte identities preserved"],
    ['history["context_source"],history["source"]',"Accepted340 source retained"],
    ['history["context_audit"],history["audit"]',"Accepted340 full audit retained"],
    ['history["context_object"],history["object"]',"Accepted340 exact object retained"],
    ['for name, expected in history["originals"].items():',"All admitted-first original receipts retained"],
    ['file_record(object_path,history["object"]["bytes"],tick=self.remaining)',"Accepted340 object rehashed from actual carried bytes"],
    ['"accepted_prefix_compile_replay_audit":0',"No accepted-first compile/replay/audit"],
    ['"historical_archive_endpoint_requests":0',"No old archive endpoint"]
  ])has(inner,needle,label);
  const exporter=segment(H,"def export_original_component_bindings","def collect");
  req(S.host_binding_export.prefix==="REMAINING5_HOST_BINDING"&&S.host_binding_export.maximum_files===2&&S.host_binding_export.chunk_raw_bytes===12288&&S.host_binding_export.chunk_base64_bytes===16384,"Separate bounded original-binding stream");
  req(S.output_raw_contract.native_success_raw_files===106&&S.output_raw_contract.external_host_binding_files===2,"Literal106 native-original plus2 original-binding contract retained");
  has(exporter,'missing.append(member)\n            continue',"Missing binding originals are not synthesized");
  has(H,'"status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY"',"Incomplete custody cannot be reported complete");
  has(H,'fallback.append(str(path))',"Failed tree relocation remains in fallback custody");
  has(H,'"unverified_diagnostic_files": unverified, "custody_errors": errors',"Diagnostic partial bytes retained explicitly");
  has(H,'"provider_requests_by_component": 0',"No hidden component provider request");

  const incident=JSON.parse(auth(I.incident,"Genuine optional-upload incident","b92caaa8ba9ebed7d20055b27662016ff7fde87a"));
  const partition=JSON.parse(auth(I.partition,"Root historical upload partition","a575a24ff2f4f00b9ddfbb6a9ac8cd4cf9a6f91c"));
  auth(I.short_paths,"Exact historical short path text","8dd433cb1eccd3f3b153aa7b51bcda44e3fb825d");
  req(partition.observed_selected_paths===701&&partition.observed_path_value_bytes===131648&&partition.short_value_bytes===683&&partition.short_paths.length===9,"Observed701-path incident has a separately qualified nine-root partition");
  req(partition.all_selected_paths_covered_exactly_once===true&&partition.archive_requests===0&&partition.native_actions===0,"Historical partition is a source observation with no acquisition or native action");
  same(partition.source_incident.computed_git_blob,id(I.incident.body).computed_git_blob,"Historical partition joins the exact incident");
  req(incident.native_reruns_authorized===0||incident.native_reruns_authorized===false,"Upload failure does not authorize a native rerun");
  req(S.companion.maximum_upload_roots===9&&S.companion.maximum_upload_path_bytes===4096&&S.companion.maximum_files===1024&&S.companion.maximum_bytes===1610612736,"Explicit short-path and whole-companion bounds");
  for(const [needle,label] of [
    ['upload_relative = [out.name+"/"+prefix.rstrip("/")',"Whole exact prefix roots"],
    ['len(upload_relative) == len(set(upload_relative)) <= spec["companion"]["maximum_upload_roots"] == 9',"Distinct at-most-nine roots"],
    ['len(("\\n".join(upload_paths)+"\\n").encode("utf-8")) <= spec["companion"]["maximum_upload_path_bytes"] == 4096',"Bounded actual UTF8 upload argument"],
    ['os.walk(root,followlinks=False)',"Complete actual directory expansion with no symlink following"],
    ['not root.is_symlink()', "Upload roots cannot redirect"],
    ['not child.is_symlink()', "Upload descendants cannot redirect"],
    ['matched == set(physical) and len(matched) == len(selected)+1',"Actual filesystem matched-set equality is mandatory"],
    ['"paths":"\\n".join(upload_paths)',"Action receives short roots rather than per-file arguments"],
    ['total+len(raw) <= MAX_SELECTED_BYTES and len(selected)+1 <= MAX_FILES',"Manifest and all selected bytes share the finite bound"],
    ['MAX_WALL_SECONDS = 240',"Finite selector240-second deadline"],
    ['3600-job_elapsed >= MAX_WALL_SECONDS+300+60',"Upload300 plus margin60 fits unchanged job60min"],
    ['spec["paths"]["archive"] not in selected_names',"Recursive whole primary excluded from companion"],
    ['not any(name.startswith("input/") for name in selected_names)',"Expanded preparation input excluded from companion"],
    ['{name for name in files if name.startswith(parent_prefix)} == set(expected_parent)',"Complete selected parent snapshot retained exactly"],
    ['host.expected_record(files[name],record,"unchanged complete primary snapshot "+name)',"Every carried selected original preserves identity"],
    ['OMITTED_NO_PARTIAL_COMPANION_SELECTION',"Failure omits companion without partial truncation"]
  ])has(C,needle,label);
  req(S.limits.parent_max_archive_bytes===3221225472&&S.limits.parent_expanded_bytes===3221225472&&S.limits.materialized_parent_selected_bytes===1610612736,"Whole primary3GiB and selected1.5GiB bounds fit the observed carrier");
  req(S.limits.prepare_wall_seconds===1200&&S.limits.download_wall_seconds===900&&S.limits.collection_wall_seconds===300,"Finite host preparation, download and custody budgets");
  req(S.transport.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","Unchanged already reviewed transport implementation");
  const T=B[S.transport.computed_git_blob].body;
  has(T,'def stream_member(self, archive, info, expected, destination=None):',"Inherited hash-only stream supports unselected payloads");
  has(T,'expected_record(rec, projected(expected), info.filename)',"Inherited every-member byte/SHA/Git check remains complete");
  has(T,'if destination is not None:',"Unselected payloads do not become duplicate archive files");
  has(W,"permissions:\n  contents: read\n  actions: read","Workflow has no write/ref permission");
  req((W.match(/include-hidden-files: true/g)||[]).length===2,"Both whole and optional custody include hidden originals");
  req((W.match(/continue-on-error: true/g)||[]).length===2&& (W.match(/timeout-minutes: 5/g)||[]).length===2,"Only the bounded optional companion steps may fail without reversing native outcome");
  has(W,"timeout-minutes: 60","Unchanged full job deadline");
  has(W,"steps.primary.outcome == 'success'","Companion follows successful primary preservation");
  has(W,"path: \u0024{{ steps.compact.outputs.paths }}","Upload consumes only validated short-root output");
  for(const k of ["host","spec","selector"])has(W,P.selected[k].record.computed_git_blob,"Final workflow byte pin "+k);
  const root=P.actual349.root_admission,peer=P.actual349.independent_review;
  U.assertIdentity(id(root.raw),norm(root.record),"Root original349 admission");
  U.assertIdentity(id(peer.raw),norm(peer.record),"Independent original349 review");
  req(root.record.computed_git_blob===p.root_native_admission&&peer.record.computed_git_blob===p.independent_native_review,"Final authority records are complete and exact");
  const R=JSON.parse(root.raw),Q=JSON.parse(peer.raw);
  req(R.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"&&Q.status==="PASS_INDEPENDENT_CURRENT_NEXT18_NATIVE_RESULT","Only completed prior next18 evidence is reused");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])req(R.execution[k]===p[k]&&Q.execution[k]===p[k],"Final prior authority execution "+k);
  req(R.artifact_metadata.total_count===1&&R.artifact_metadata.artifacts[0].id===p.artifact.id&&R.optional_companion_upload.artifact===null,"Final prior admission confirms one primary and no companion");
  const preH=B["bca4f977aa2dc59963e018a82e4e36509f526c48"].body;
  const preC=B["a2f2bc4ce93199fd4827a43d905fdfae6a586275"].body;
  req(H===preH.replace("6965478889c66ff6ddf842960b2dc4e58316b7a2",P.selected.spec.record.computed_git_blob),"Final host amendment changes only bound-spec pin");
  req(C===preC.replaceAll("bca4f977aa2dc59963e018a82e4e36509f526c48",P.selected.host.record.computed_git_blob).replaceAll(B["bca4f977aa2dc59963e018a82e4e36509f526c48"].record.sha256,P.selected.host.record.sha256),"Final selector amendment changes only host identity");
  const finalIndex=JSON.parse(auth(I.author_index,"Sealed final source index","9d8cca54b004e112e292333a97a39ea141ab5ebb"));
  req(finalIndex.activation_state==="INACTIVE_UNBOUND"&&finalIndex.current_native_acceptance===null,"Final author index does not invent a current execution");
  for(const k of Object.keys(P.selected))same(finalIndex.selected_runtime[k],{path:P.selected[k].path,record:P.selected[k].record},"Index selected path and byte record "+k);
  const av=auth(I.author_verifier,"New focused author355 executable","903ce5c9aec49316953189c66060ce0539e80ae6");
  const ac=auth(I.author_checks,"Saved focused author355 checks","c5a4987371360c35a1fc08f3a11b42aa0bda736b");
  const runAuthor=Function(av+";return verifyRemainingFivePrimary349Source;")();
  const reproduction=runAuthor(P,U),reproductionRaw=JSON.stringify(reproduction,null,2)+"\n";
  req(reproduction.checks===355&&reproductionRaw===ac,"New author355 reproduces byte-exactly once");
  req(I.disclosure.includes("earlier A0")&&I.disclosure.includes("actual349"),"Earlier source involvement and prior outcome review disclosed");
  req(Object.values(I.actions).every(x=>x===0),"No Python, native, provider, original acquisition, ref, or old suite action");
  return {
    schema:"p196-current-gaps-remaining5-primary-host-peer-checks-v1",
    status:"PASS_FOCUSED_SOURCE_REVIEW_CURRENT_EXECUTION_UNBOUND",
    checks:checks.length,items:checks,
    selected:Object.fromEntries(Object.entries(P.selected).map(([k,v])=>[k,v.record])),
    complete_inverse:{pairs:15,stages:55,positions:94,source_bodies:Object.keys(B).length},
    author_reproduction:{checks:355,exact:true,invocations:1,output:id(reproductionRaw)},
    scope:{modules:5,endpoints:7,arguments:96,stages:15,prior_wall:221,prior_cpu:202,group_cap:1200,restored_objects:29,initial_files:84,final_objects:34,final_files:89,success_native_raw:106,separate_binding_originals:2},
    carrier:{artifact_id:p.artifact.id,bytes:p.artifact.bytes,sha256:p.artifact.sha256,payloads:951,regular_files:952,archive_bytes_acquired:false,old_A0_zip_reconstructed:false,absent_companion_manifest_synthesized:false},
    upload:{maximum_roots:9,maximum_utf8_path_bytes:4096,maximum_files:1024,maximum_bytes:1610612736,requires_actual_filesystem_set_equality:true,historical_partition_is_not_a_filesystem_fixture:true},
    current_native_execution:null,publication_qualification:"Source-only. The final parent authority is genuine past349 evidence; new activation/base/review/clearance and execution remain unbound. The exact primary archive and binding body remain unrequested. No old native or source suite was repeated.",
    actions:I.actions,source_involvement:I.disclosure
  };
}
