function verifyA0Consumer25HostIndependentSource(I,U) {
  "use strict";
  const checks=[];
  function req(ok,name,details){const row={name,pass:!!ok};if(details!==undefined)row.details=details;checks.push(row);if(!ok)throw Object.assign(new Error(name),{checks});}
  function canonical(x){if(Array.isArray(x))return "["+x.map(canonical).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";return JSON.stringify(x);}
  function eq(a,b,name){req(canonical(a)===canonical(b),name);}
  function keys(a,b,name){eq(Object.keys(a).sort(),b.slice().sort(),name);}
  function norm(r){req(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.computed_git_blob||r.git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256),"Complete byte identity");req(!r.git_blob||!r.computed_git_blob||r.git_blob===r.computed_git_blob,"No conflicting Git alias");return {bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256};}
  function authenticate(w,name){req(w&&typeof w.body==="string"&&w.record,"Whole text wrapper "+name);const r=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));eq(r,norm(w.record),"Whole original byte authentication "+name);return w.body;}
  function json(w,name){return JSON.parse(authenticate(w,name));}
  function has(t,needle,name){req(t.includes(needle),name||("Literal source: "+needle));}
  function ordered(t,needles,name){let last=-1;for(const needle of needles){const at=t.indexOf(needle,last+1);req(at>last,name+": "+needle);last=at;}}
  function section(t,anchor,next){const a=t.indexOf(anchor);req(a>=0,"Source section exists "+anchor);const b=next?t.indexOf(next,a+anchor.length):t.length;req(b>a,"Source section ends "+anchor);return t.slice(a,b);}
  function fieldReads(t,v){return [...new Set([...t.matchAll(new RegExp("\\b"+v+"\\[\"([A-Za-z_][A-Za-z_0-9]*)\"\\]","g"))].map(m=>m[1]))].sort();}
  function dictKeys(t,anchor){
    const a=t.indexOf(anchor);req(a>=0,"Dictionary constructor anchor "+anchor);
    const start=t.indexOf("{",a+anchor.length),out=[];req(start>=0,"Dictionary opening "+anchor);
    let depth=0,i=start,previous="",end=-1;
    while(i<t.length){const c=t[i];if(c==="#" ){const n=t.indexOf("\n",i);i=n<0?t.length:n+1;continue;}
      if(c==="\""||c==="'"){const quote=c,triple=t.slice(i,i+3)===c+c+c;let j=i+(triple?3:1),text="";
        while(j<t.length){if(t[j]==="\\"){text+=t.slice(j,j+2);j+=2;continue;}if(triple?t.slice(j,j+3)===quote+quote+quote:t[j]===quote)break;text+=t[j++];}
        const after=j+(triple?3:1);let k=after;while(/\s/.test(t[k]||"")&&k<t.length)k++;
        if(depth===1&&(previous==="{"||previous===",")&&t[k]===":")out.push(text);
        previous="string";i=after;continue;
      }
      if(c==="{"){depth++;previous="{";}else if(c==="}"){depth--;if(depth===0){end=i;break;}previous="}";}
      else if(!/\s/.test(c)){previous=c;}
      i++;
    }
    req(end>=0,"Complete dictionary constructor "+anchor);return out;
  }
  req(I.schema==="p196-a0-consumer25-host-independent-source-input-v1","Independent source input schema");
  const A=json(I.author_source_input,"author complete source input");
  const IX=json(I.author_index,"author index");
  const AR=json(I.author_review,"saved author review");
  const AC=json(I.author_checks,"saved author checks without invocation");
  const CT=json(I.output_contract,"host output contract");
  const PT=json(I.parent_template,"NULL parent authority template");
  const MP=json(I.materializer_peer,"reused immutable materializer peer");
  authenticate(I.utility,"byte utility");
  req(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Exact byte utility");
  for(const [ik,ak] of [["controller","host"],["spec","spec"],["workflow","workflow"],["inactive","inactive"]])req(norm(IX.selected[ik]).computed_git_blob===A.selected[ak],"Selected identity agrees across input and index "+ik);
  req(norm(IX.api).computed_git_blob===A.selected.api,"Selected API identity agrees");
  const wanted={host:"66357427ca48f2a531bd2d2c484d29a9f8529256",spec:"2fb19c7f721f3754a990e1ed5ab1f4d4fe39f479",workflow:"d8cd9595cee3fb7ddfb46d6815406b79a0484a1e",inactive:"b206dd7c4b3f1daad6d192094a6be7a3a4ec6451",api:"b8925aa4723bfd20ffd3c45b61f5658e8ce6d223"};
  for(const [k,v]of Object.entries(wanted))req(A.selected[k]===v,"Exact selected "+k);
  const V=A.inverse,P=V.pool;
  req(Object.keys(P).length===44,"Complete44-body source pool");
  for(const [git,w]of Object.entries(P)){authenticate(w,"source pool "+git);req(norm(w.record).computed_git_blob===git,"Source pool key "+git);}
  eq(V.selected,A.selected,"Inverse selected body map");eq(V.fixed,A.fixed,"Inverse immutable dependency map");
  let stages=0,positions=0;
  for(const [pi,p]of V.pairs.entries()){
    let current=p.before_ref===null?"":P[p.before_ref].body;
    req((p.before_ref===null)===p.before_absent,"Explicit creation history "+pi);
    let currentRef=p.before_ref;
    for(const [si,s]of p.stages.entries()){
      req(s.before_ref===currentRef,"Contiguous source derivation "+pi+"/"+si);
      const before=current;let after=before,last=Infinity;
      for(const x of s.spans.slice().sort((a,b)=>b.offset-a.offset)){
        req(Number.isSafeInteger(x.offset)&&x.offset>=0&&x.offset+x.before.length<=last,"Nonoverlapping source edit "+pi+"/"+si);
        req(before.slice(x.offset,x.offset+x.before.length)===x.before,"Literal before span "+pi+"/"+si);
        after=after.slice(0,x.offset)+x.after+after.slice(x.offset+x.before.length);last=x.offset;positions++;
      }
      req(after===P[s.after_ref].body,"Complete forward source edit "+pi+"/"+si);
      let inverse=after,shift=0;
      const adjusted=s.spans.slice().sort((a,b)=>a.offset-b.offset).map(x=>{const y={...x,afterOffset:x.offset+shift};shift+=x.after.length-x.before.length;return y;});
      for(const x of adjusted.reverse()){req(inverse.slice(x.afterOffset,x.afterOffset+x.after.length)===x.after,"Literal reverse span "+pi+"/"+si);inverse=inverse.slice(0,x.afterOffset)+x.before+inverse.slice(x.afterOffset+x.after.length);}
      req(inverse===before,"Complete reverse source edit "+pi+"/"+si);
      current=after;currentRef=s.after_ref;stages++;
    }
    req(currentRef===p.after_ref&&current===P[p.after_ref].body,"Whole selected derivation "+pi);
  }
  eq([V.pairs.length,stages,positions],[12,15,15],"Full12-pair15-stage15-position inverse");
  eq([V.pair_count,V.stage_count,V.position_count],[12,15,15],"Declared complete inverse counts");
  const invRaw=JSON.stringify(V,null,2)+"\n";
  eq(U.rawIdentity(U.utf8Encode(invRaw,U.LIMITS.logical_record_bytes)),norm(IX.full_inverse),"Full standalone inverse recovered byte-exactly");
  const body=k=>P[k].body,parse=k=>JSON.parse(body(k));
  const H=body(wanted.host),S=parse(wanted.spec),W=body(wanted.workflow),N=parse(wanted.inactive),API=parse(wanted.api);
  const NS=parse(A.fixed.native_scope),NA=parse(A.fixed.native_api),NO=parse(A.fixed.native_output_contract);
  const M=body(A.fixed.materializer),MS=parse(A.fixed.materializer_spec),TR=body(A.fixed.transport),RT=body(A.fixed.runtime_helper);
  const PH=body(A.fixed.producer_host),PS=parse(A.fixed.producer_spec);
  const DM=parse(A.fixed.data_manifest),DR=parse(A.fixed.recipient_receipt),DI=parse(A.fixed.data_index);
  req(IX.source_check_invocations===1&&IX.source_check_count===418&&IX.source_check_failures===0,"Saved author418 evidence retained");
  req(AC.check_count===418&&AC.checks.length===418&&AC.checks.every(c=>c.pass===true),"Whole saved author result418 all pass without replay");
  req(I.operations.author418_replays===0&&I.operations.materializer913_replays===0&&I.operations.DATA294_replays===0,"Historical gates not rerun");
  eq(Object.values(I.operations),Object.values(I.operations).map(()=>0),"All forbidden execution and acquisition counters zero before this source gate");
  req(I.current_parent===null&&I.current_execution===null&&I.current_native_acceptance===null,"No invented future authority");
  req(S.implementation_complete===true&&S.state==="INACTIVE_SOURCE_ONLY_FUTURE177_RUNTIME_COMPACT_UNBOUND","Complete inactive host source");
  const nullParent=["source_commit","base_commit","run_id","job_id","attempt","artifact","creation_record","inner_archive_record","compact_binding_record","primary_binding_record","primary_payload_files","runtime_retirement_record","runtime_adoption_record","independent_runtime_review_record","authority_record","archive_requests_before_current_host"];
  for(const k of nullParent)req(S.parent[k]===null,"Parent slot remains NULL "+k);
  req(Object.values(S.future).every(x=>x===null),"Every current future slot NULL");
  req(S.pending_source_files.length===1&&S.pending_source_files[0].path===S.parent.authority_file,"Only the future exact authority row is pending");
  const loadSpec=section(H,"def load_spec():","def require_parent("),parent=section(H,"def require_parent(","def validate_parent_authority(");
  has(loadSpec,'ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25',"load_spec accepts future exact state");
  has(parent,'s["state"] == "ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"',"require_parent exact state");
  has(parent,'p["authority_file"] in rows and rows[p["authority_file"]] == pin(p["authority_record"])',"Future authority source-row closure");
  has(parent,'require(not s["pending_source_files"]',"All pending rows must close before intake");
  const pf=section(H,"def source_preflight(","class Exact39RuntimeCompactHost");
  ordered(pf,["require_parent(s)","h.current_environment","validate_parent_authority"],"Parent guard precedes source and parent authority processing");
  has(H,'workspace,tmp,source,component,scope,scope_raw,authority = source_preflight(s,raw)',"Both preflight and run use guarded source preflight");
  const run=section(H,"    def run(self):","    def close(");
  ordered(run,["self.current_job(token)","self.acquire(token)","self.authenticate_parent()","self.materialize_runtime()","self.materialize_exact39()","self.execute_component()"],"One exact intake then runtime DATA native order");
  req(!run.includes("while ")&&!run.includes("for "),"No retry loop in current run");
  has(TR,'self.counts["parent_archive_endpoint_requests"] == 0',"Inherited sole original endpoint guard");
  has(TR,'self.counts["parent_storage_transfers"] = 1',"One storage transfer with exact state");
  has(TR,'require(total == art["bytes"] and digest.hexdigest() == art["sha256"]',"Whole acquired original identity check");
  has(TR,'Neither the signed URL nor the bearer token is recorded',"Transport avoids credential recording");
  has(TR,'require(all(job.get(k) == v for k, v in fields.items())',"Inherited current metadata requires exact current job/source/workflow");

  req(S.source_files.length===47&&S.source_file_count===47&&S.source_preflight_count===50,"Fixed47 supplied plus3 preflight sources");
  req(new Set(S.source_files.map(x=>x.path)).size===47,"Unique supplied source paths");
  const runtime=new Map(S.source_files.map(r=>[r.path,norm(r)]));
  const packet=S.workflow.packet_directory;
  for(const [name,k]of [["a0_consumer25_host.py","host"],["host-spec.json","spec"],["workflow.inactive.yml","workflow"],["run-activation.json","inactive"]])runtime.set(packet+"/"+name,norm(P[wanted[k]].record));
  req(runtime.size===51,"Complete inactive51-file runtime closure");
  const publication=new Map(IX.exact_publication_rows.map(r=>[r.path,norm(r)]));
  req(publication.size===IX.exact_publication_rows.length&&publication.size===60&&IX.publication_files_including_index===61,"Sole61-publication path contract including index");
  for(const [path,record]of runtime){req(publication.has(path),"Runtime path physically recoverable "+path);eq(publication.get(path),record,"Runtime publication identity "+path);}
  const dataParts=new Map(DM.parts.map(r=>[norm(r.text).computed_git_blob,r]));
  for(const row of S.source_files){const r=norm(row);if(P[r.computed_git_blob])eq(norm(P[r.computed_git_blob].record),r,"Supplied complete body identity "+row.path);else {req(dataParts.has(r.computed_git_blob),"Only previously delivered exact DATA part may be external "+row.path);eq(norm(dataParts.get(r.computed_git_blob).text),r,"DATA part source identity "+row.path);}}
  req(S.data.parts.length===DM.part_count&&DM.part_count===23,"Exact23 part count from saved manifest");
  eq(S.data.parts,DM.parts,"Literal manifest part rows");
  eq(A.static_data_closure.parts,DM.parts,"Author reused exact part identity table");
  eq(norm(S.data.selected38_archive),norm(DM.source),"Complete selected38 identity");
  eq(norm(S.data.selected38_archive),norm(DR.complete_zip),"Existing recipient complete ZIP identity reused");
  req(DR.status==="PASS_EXACT23_TEXT_AND_RAW_PARTS_COMPLETE_SELECTED_ZIP_BYTES_AUTHENTICATED","Existing DATA recipient verdict");
  req(DR.parts.length===23&&DR.recipient_validation.zip_archive_opened===false&&DR.recipient_validation.zip_member_bytes_revalidated===false,"Recipient byte custody is not independent ZIP validation");
  let partOffset=0;
  for(let k=0;k<23;k++){const a=DM.parts[k],b=DR.parts[k];req(a.index===k&&b.index===k&&a.offset===partOffset&&b.offset===partOffset&&a.file===b.file,"Part order and offset "+k);eq(norm(a.text),norm(b.text_record),"Prior complete part text record "+k);eq(norm(a.raw),norm(b.raw_record),"Prior raw part record "+k);req(b.canonical_base64===true&&b.complete_json_body_readback===true&&b.recipient_text_acquisition_attempts===1,"Prior single complete part custody "+k);partOffset+=a.raw.bytes;const path=S.data.directory+"/"+a.file;req(runtime.has(path),"Exact original part leaf filename "+k);eq(runtime.get(path),norm(a.text),"Exact runtime part filename and identity "+k);}
  req(partOffset===11815226&&S.data.selected38_archive.computed_git_blob==="e32e0ca6ac9549b7a3aa851c311b6982e840927f","Whole fixed selected DATA length and Git");
  req(DI.materializer_invocations===undefined&&DI.operations.materializer_invocations===0,"No materializer execution inferred from DATA index");
  eq([S.data.prevalidation_count,S.data.host_validation_count,S.data.direct_count,S.data.context_files,S.data.sidecar_files],[116,1,117,78,38],"Exact116 DATA plus genuine117th boundary");
  req(A.static_data_closure.part_bodies_not_duplicated_or_decoded_by_source_review===true,"No repeated DATA part decoding");
  eq(norm(S.data.materializer.record),norm(P[A.fixed.materializer].record),"Literal reviewed materializer");
  eq(norm(S.data.materializer_spec.record),norm(P[A.fixed.materializer_spec].record),"Literal materializer specification");
  req(A.fixed.materializer==="4528be60d6555cf03316c17a4a8407a9e44404aa"&&A.fixed.materializer_spec==="507822e9205f849e1109403f23163b3f1fe8907f","Unchanged913-reviewed DATA sources");
  req(MP.current_materialization===null&&MP.current_runtime_authority===null&&MP.current_native_result===null,"Reused913 source verdict remains unexecuted");
  const nativePre=Object.fromEntries([...Object.entries(NS.accepted_context).map(([k,v])=>["context/"+k,v]),...Object.entries(NS.accepted_sidecar_custody).map(([k,v])=>["sidecars/"+k,v])]);
  const nativePreNorm=Object.fromEntries(Object.entries(nativePre).map(([k,v])=>[k,norm(v)]));
  eq(S.data.exact_prevalidation_files,nativePreNorm,"Every DATA116 record matches native accepted39 and sidecars");
  eq(MS.exact_output_files,nativePreNorm,"Immutable materializer yields exact native116 identity map");
  req(Object.keys(NS.accepted_context).length===78&&Object.keys(NS.accepted_sidecar_custody).length===38,"Native78 context plus38 separate sidecars");
  eq(NS.direct_input_paths.slice().sort(),[...Object.keys(nativePre),"authority/host-input-validation.json"].sort(),"Exact native117 direct paths");
  eq(S.component.binding_keys,NA.binding_keys,"Native22 binding keys literal");
  eq(S.component.host_validation,NA.host_input_validation,"Native22 genuine validation fields literal");
  eq(S.component.stage_order,NS.stage_order,"Compile audit replay stage order unchanged");
  eq(S.component.native_limits,NS.limits,"All native resource limits unchanged");
  eq(NS.stage_order.map(r=>r.kind),["compile","audit","replay"],"Distinct A0 three-call order");
  req(NS.limits.aggregate_active_seconds===180&&NS.limits.overall_cpu_seconds===180&&NS.limits.virtual_memory_bytes===8589934592&&NS.limits.sampled_rss_bytes===3221225472,"Original180 active CPU and8GiB AS3GiB RSS");
  req(NS.compiler_version_processes===0&&NS.extra_native_processes===0&&NS.support_calls===0&&NS.history_calls===0,"No version support history or extra native process");
  eq(S.native_success_members,NO.success_originals.map(r=>r.member),"Complete exact24 member set from native output contract");
  const expectedMembers=[];
  for(const stage of NS.stage_order){for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedMembers.push("stages/"+stage.name+"/"+f);expectedMembers.push("stage-inputs/"+stage.name+".json","stage-results/"+stage.name+".json");}
  expectedMembers.push("a0-consumer25-parent-validation.json","runtime-original-validation.json","a0-consumer25-acceptance.json","attempt-result.json","auxiliary-products/01_compile_consumer.json","auxiliary-products/02_full13_full12_audit.json");
  eq(S.native_success_members,expectedMembers,"Literal18 stage originals plus six receipts equals24");
  eq(API.native_output.members,expectedMembers,"HostAPI exact24 originals");
  req(API.native_output.compiler_version_calls===0&&API.native_output.separate_host_original_count===2,"Two host originals remain outside native24");
  const AP=section(H,"    def authenticate_parent(","    def materialize_runtime(");
  const parentCompact=section(PH,"def compact(spec):","def main():");
  const creationKeys=dictKeys(parentCompact,"report = ");
  const compactKeys=dictKeys(parentCompact,"compact_binding = ");
  const primaryKeys=dictKeys(section(PH,"def collect(","def compact_json("),"result = ");
  for(const field of fieldReads(AP,"creation"))req(creationKeys.includes(field),"Literal parent creation field exists "+field);
  for(const field of fieldReads(AP,"compact"))req(compactKeys.includes(field),"Literal parent compact binding field exists "+field);
  for(const field of fieldReads(AP,"primary"))req(primaryKeys.includes(field),"Literal parent primary binding field exists "+field);
  const policy=PS.reusable_compact;
  eq(S.producer.compact_policy,policy,"Complete literal reusable compact policy");
  eq(S.runtime_archive_record,PS.runtime_archive_record,"Exact runtime ZIP shared with producer");
  eq(S.runtime,NS.runtime,"R95 runtime descriptor matches native scope");
  req(S.parent.current_native_credit_from177===0&&S.parent.all_parent_project_objects_installed===0,"No parent177 mathematical credit or objects");
  has(AP,'set(members) == {cfg["archive_file"],cfg["creation_file"]}',"Outer wrapper exactly archive plus creation");
  has(AP,'self.stream_member(outer,members[cfg["archive_file"]],pin(p["inner_archive_record"]))',"Whole virtual inner ZIP authenticated before seek");
  has(AP,'view = h.TimedSeekReader(stream,pin(p["inner_archive_record"])["bytes"],self.prepare_remaining)',"Virtual bounded inner view");
  has(AP,'(zipfile.ZIP_STORED,)',"Inner stored ZIP format pinned");
  has(AP,'set(inner_members) == {prefix+name for name in files} | {binding_name}',"Complete selected-file and manifest bijection");
  has(AP,'match(record,primary["files"][name],"compact-to-primary "+name)',"Every compact selected member joins original primary");
  has(AP,'source["source_records"] == s["producer"]["source_records"]',"Whole original source snapshot map");
  has(AP,'member = "source/"+name.replace("/","__")',"Parent flattened source snapshot layout");
  has(PH,'member = "source/"+path.replace("/","__")',"Literal parent writes matching flattened source layout");
  has(H,'new_bytes(self.out/"source"/safe_relative(relative),body,self.out,readonly=True)',"Distinct current writer preserves repository-relative path layout");
  has(AP,'destination = self.out/s["paths"]["runtime_zip"] if name == runtime_name else None',"Only runtime ZIP materialized from parent proof carrier");
  has(AP,'self.stream_member(inner,inner_members[prefix+name],pin(expected),destination)',"Every selected member receives complete stream authentication");
  has(AP,'"runtime_only_project_objects_installed":0',"Explicit no parent project installation");
  has(AP,'"parent_target_native_acceptance_claimed":False',"No parent target acceptance claimed");
  has(AP,'"inner_archive_materialized":False',"No duplicate inner ZIP extraction");
  has(AP,'match(file_record(outer_path,p["artifact"]["bytes"],tick=self.prepare_remaining)',"Physical wrapper reauthenticated");
  const PA=section(H,"def validate_parent_authority(","def source_preflight(");
  eq(Object.keys(PT).sort(),S.parent_authority_contract.exact_fields.slice().sort(),"Future authority exact20-field constructor");
  eq(Object.keys(PT.originals).sort(),S.parent_authority_contract.required_originals.slice().sort(),"Four complete parent original wrappers");
  req(Object.values(PT.execution).every(v=>v===null)&&PT.artifact===null&&Object.values(PT.originals).every(v=>v===null),"Future authority original/execution values remain NULL");
  req(S.parent_authority_contract.current_admission_of177_required===false,"Parent177 native admission not a runtime custody prerequisite");
  has(PA,'marker_json(originals["primary_custody_marker"],"FOUNDATION177_CUSTODY")',"Exact original primary marker");
  has(PA,'marker_json(originals["compact_marker"],s["producer"]["compact_policy"]["marker"])',"Exact original compact marker");
  has(PA,'compact["created"] is True and compact["usable_compact"] is True',"Creation-only optional upload never admitted as complete runtime");

  const R=section(H,"    def materialize_runtime(","    def reassemble_selected38(");
  ordered(R,["self.parent_authenticated","manifest = original_json(raw","expanded = sum(","required = expanded+tar_bytes","require(free >= required","adapter.extract_runtime(runtime_zip)","self.g.runtime_inventory"],"Observed runtime manifest and free space before exact extraction");
  has(R,'adapter.remaining,adapter.event = self.prepare_remaining,self.event',"Inherited runtime deadline and events supplied");
  has(R,'adapter.counts = {"runtime_archive_endpoint_request_attempts":0}',"No local runtime provider request");
  has(R,'match(records[core["relative_path"]],core',"All three exact Runtime36/R95 core identities checked");
  for(const needle of ['manifest_path = self.runtime / rt["manifest_relative_path"]','tar_path = self.runtime / "runtime.tar.gz"','"COMPLETE_PINNED4672_RUNTIME_MATERIALIZED"','"expanded_regular_bytes": total_bytes','"runtime_file_fingerprints": records'])has(RT,needle,"Inherited runtime receipt interface "+needle);
  req(S.limits.minimum_free_bytes_before_intake===4294967296&&S.limits.runtime_total_file_bytes===8589934592,"Observed pre-intake free space distinct from extraction ceiling");
  req(S.limits.post_manifest_safety_reserve_bytes===1073741824&&S.limits.nonarchive_bytes===536870912,"Finite post-manifest reserves");
  const D=section(H,"    def materialize_exact39(","    def prepare_component_binding(");
  ordered(D,["self.parent_authenticated and self.runtime_manifest_record","self.reassemble_selected38()","self.materializer.materialize(args)","receipt = original_json","self.custody_files = [","validation = {",'new_bytes(self.inputs/"authority/host-input-validation.json"',"len(exact_files(self.inputs)) == 117"],"Whole DATA116 then genuine current117 construction");
  for(const name of ["spec","selected38_zip","ray_transport","ray_source","output","receipt"])has(D,name+"=","Literal materializer argument "+name);
  for(const needle of ['len(installed_raw) == 114','len(s["exact_output_files"]) == 116','len(infos) == s["limits"]["member_count"] == 121','ray_raw = base64.b64decode(encoded, validate=True)','require(base64.b64encode(ray_raw) == encoded','require(actual == s["exact_output_files"]','"runtime_authentication": False','"host_input_validation_created": False'])has(M,needle,"Immutable DATA source boundary "+needle);
  const reassemble=section(H,"    def reassemble_selected38(","    def materialize_exact39(");
  for(const needle of ['row["index"] == index and row["offset"] == total','base64.b64decode(value["payload_base64"].encode("ascii"),validate=True)','base64.b64encode(raw).decode("ascii") == value["payload_base64"]','match(identity(raw),row["raw"]','match(file_record(target,d["selected38_archive"]["bytes"]'])has(reassemble,needle,"Future exact DATA reassembly "+needle);
  eq(dictKeys(D,"validation = ").sort(),NA.host_input_validation.required_fields.slice().sort(),"Literal emitted117th validation22 keys");
  has(D,'"current_execution":self.current_execution()',"All five genuine current execution fields in117th");
  has(H,'return {"source_commit":self.source["source_commit"],"base_commit":self.source["base_commit"],',"Current source and base exact");
  has(H,'"run_id":self.source["run_id"],"job_id":self.job_id,"attempt":self.source["attempt"]}',"Current run job attempt exact");
  has(D,'"root_host_source_review":self.source["root_host_review"]',"Genuine117th Root-review join");
  has(D,'"physical_transport_record":native_pin(self.archive_record)',"117th uses whole physical wrapper");
  has(D,'"protected_custody_files":self.custody_files',"117th protects bounded custody");
  const custody=section(D,"self.custody_files = [","        authorities = ");
  eq([...custody.matchAll(/"role":"([^"]+)"/g)].map(m=>m[1]),["WHOLE_GENUINE_RUNTIME_COMPACT_PROVIDER_ARTIFACT","EXACT_ORIGINAL_R95_ZIP","COMPLETE_SELECTED38_DATA_REASSEMBLY","COMPLETE_ACCEPTED_RAY_TRANSPORT","GENUINE_COMPACT_CREATION_ORIGINAL","GENUINE_COMPLETE_COMPACT_BINDING","GENUINE_COMPLETE_PRIMARY_BINDING"],"Seven physical custody files and roles");
  const B=section(H,"    def prepare_component_binding(","    def execute_component(");
  eq(dictKeys(B,"binding = ").concat(["source_commit","base_commit","run_id","job_id","attempt"]).sort(),NA.binding_keys.slice().sort(),"Literal current binding22 keys");
  for(const needle of ['"job_name":s["workflow"]["job_key"]','"root_source_review":self.source["root_host_review"]','"current_host_source_review":self.source["root_host_review"]','"physical_transport_record":native_pin(self.archive_record)','"custody_files":self.custody_files','self.component.check_binding(binding,self.scope)'])has(B,needle,"Current binding and native interface "+needle);
  eq(NS.prior_native_costs,{attempts:0,active_seconds:0},"Original zero-prior native accounting");
  const E=section(H,"    def execute_component(","    def run(");
  ordered(E,["self.prepare_component_binding()",'for relative,expected in self.source["source_records"].items():',"self.component.A0TwelfthGrowingConsumer25(","gate.objects == {}","self.component_started = True","gate.run()","gate.close_receipt(failure)","len(gate.raw_exporter.completed) == 24","for item in self.custody_files:"],"Native initialization and closure sequence");
  has(E,'not gate.raw_exporter.missing_members and not gate.export_errors',"Success requires complete worker export");
  has(E,'self.spec["native_success_members"]',"Success exact24 member set");
  has(E,'"immutable original custody after native close"',"All original custody rehashed after native close");
  const bindingCfg=S.host_binding_export;
  eq(bindingCfg.members,["receipts/current-component-binding.json","receipts/host-input-validation.original.json"],"Two separate original names");
  req(bindingCfg.schema==="p196-a0-consumer25-host-original-binding-validation-export-v1"&&bindingCfg.prefix==="A0_CONSUMER25_HOST_BINDING"&&bindingCfg.first_transfer_id===10000000000,"Separate export schema prefix and ID");
  eq([bindingCfg.maximum_files,bindingCfg.chunk_raw_bytes,bindingCfg.chunk_base64_bytes,bindingCfg.per_file_bytes,bindingCfg.total_original_bytes,bindingCfg.console_bytes,bindingCfg.wall_seconds],[2,12288,16384,1048576,2097152,4194304,20],"Finite separate export boundary");
  req(bindingCfg.native_raw_members_added===0&&bindingCfg.missing_originals_synthesized===0&&bindingCfg.original_bytes_rewritten===0,"No native membership mutation or missing-byte synthesis");
  const X=section(H,"def export_original_component_binding(","def retire_verified_runtime_scratch(");
  for(const needle of ['A0_CONSUMER25_HOST_BINDING','p196-a0-consumer25-host-original-binding-validation-export-v1','10000000000'])has(X,needle,"Selected export literal "+needle);
  const RET=section(H,"def retire_verified_runtime_scratch(","def collect(");
  ordered(RET,['host.get("component_closed")','zip_record = file_record','materialization,_,materialization_record','manifest,manifest_raw,manifest_record','tar_record = file_record','for row in manifest["files"]','require(observed == leaves|extra','shutil.rmtree(runtime)','Retained original R95 after scratch retirement'],"Verified runtime retirement before primary");
  for(const needle of ['"SCRATCH_RETAINED_NATIVE_NOT_CLOSED"','total == materialization["expanded_regular_bytes"]','"whole_current_runtime_artifact_removed":False','"native_outputs_removed":False,"original_evidence_removed":False','"free_space_delta_is_not_logical_byte_count":True'])has(RET,needle,"Runtime retirement qualification "+needle);
  const COL=section(H,"def collect(","def main():");
  ordered(COL,["export_original_component_binding(s,out)","retire_verified_runtime_scratch(s,out,remaining)",'for role,directory in (("input"','names = exact_files(out','result = {','new_json(out/s["paths"]["binding"]'],"Export retirement move inventory collection order");
  for(const needle of ['"PARTIAL_DIAGNOSTIC_CUSTODY_NO_ACCEPTANCE"','set(files)|set(unverified) == names','"raw_native_success_count":24,"separate_host_originals":2','"current_primary_zip_created_by_host":False','"optional_companion_created":False','"native_acceptance_claimed":False','require(not errors and not unverified and not fallback'])has(COL,needle,"Complete or diagnostic custody boundary "+needle);
  req(S.limits.collection_total_bytes===5368709120&&S.limits.collection_wall_seconds===300&&S.limits.collection_file_limit===4096,"Finite output collection envelope");
  eq([...W.matchAll(/^\s+id: ([A-Za-z_0-9]+)$/gm)].map(m=>m[1]),["preflight","native","collect","primary"],"Workflow exact four-phase order");
  has(W,"  "+S.workflow.job_key+":","Exact workflow job key");
  has(W,"    name: "+S.workflow.job_name,"Exact displayed job");has(W,"name: "+S.workflow.name,"Exact workflow name");
  has(W,wanted.host,"Workflow selected controller");has(W,wanted.spec,"Workflow selected spec");
  for(const needle of ["timeout --signal=TERM --kill-after=5s 2400s","ulimit -v 8388608","persist-credentials: false","compression-level: 0","if-no-files-found: error"])has(W,needle,"Workflow bounded execution and custody "+needle);
  req((W.match(/GH_TOKEN:/g)||[]).length===1,"Only acquisition step receives token");
  for(const k of ["base_commit","root_host_review","fresh_carrier_clearance","parent_artifact_id"])req(N[k]===null,"Inactive activation NULL "+k);
  req(N.state==="INACTIVE_SOURCE_ONLY"&&N.controller_git_blob===wanted.host&&N.spec_git_blob===wanted.spec&&N.workflow_git_blob===wanted.workflow,"Inactive selected source pins");
  eq(Object.keys(N).sort(),["schema","state","repository","branch","workflow_name","job_key","job_name","workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob","parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].sort(),"Literal15-field outer activation");
  eq(API.native_binding_keys,NA.binding_keys,"HostAPI binding fields");
  eq(API.host_input_validation,NA.host_input_validation,"HostAPI genuine117th fields");
  eq(API.native_external_expected_fields,["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","host_input_validation_original","physical_transport_expected","materialization_paths","raw_file_records"],"Exact22-field native actual bridge");
  eq(API.materialization_paths,{input_root:null,runtime_root:null,custody_files:null},"Materialization paths NULL");
  const dq=CT.decoder_qualification;
  eq([dq.generic_f0b_max_file_bytes,dq.generic_f0b_max_total_bytes,dq.generic_f0b_max_original_LOG_bytes,dq.worker_stream_cap_bytes],[8388608,25165824,33554432,16777216],"Unchanged generic decoder and worker caps");
  req(dq.bounds_unchanged&&dq.successful_actual_bridge_requires_complete_authentic_decoder_result&&dq.incomplete_or_oversize_output_is_not_acceptance,"Incomplete or oversize export is not admission");
  req(I.reading.complete_selected_host===true&&I.reading.invoked_transport_runtime_and_materializer_boundaries===true&&I.reading.parent177_literal_constructor_comparison===true,"Complete independent functional reading recorded");
  req(I.disclosure.prior_native_component_authorship&&I.disclosure.prior_DATA_authorship&&I.disclosure.independent_of_current_Zero_host_authorship,"Prior authorship and current independence disclosed");
  req(I.qualifications.current_parent_binding_requires_separate_exact_source_delta===true&&I.qualifications.source_verdict_is_not_runtime_success===true&&I.qualifications.recipient_ZIP_validation_not_repeated===true,"Source-only and DATA custody qualifications");
  return {schema:"p196-a0-consumer25-host-independent-source-checks-v1",status:"PASS_INDEPENDENT_FUNCTIONAL_SOURCE_FUTURE_PARENT_UNBOUND",selected:wanted,source_pool_bodies:44,inverse:{pairs:12,stages:15,positions:15},runtime_files:51,preflight_files:50,pending_parent_source_rows:1,native_scope:{modules:1,endpoints:2,arguments:25,full_arities:[13,12],stages:3,stage_order:["compile","audit","replay"],native_originals:24,separate_originals:2},exact_data:{prevalidation:116,current_host_validation:1,direct_inputs:117,source_object_pairs:39,separate_sidecars:38},current_parent:null,current_execution:null,native_acceptance:null,selected_source_corrections:[],forbidden_operations:I.operations,checks,check_count:checks.length};
}
