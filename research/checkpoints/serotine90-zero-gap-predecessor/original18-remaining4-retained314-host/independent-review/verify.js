function verifyRetained314TransportIndependent(input) {
  const U = Function(input.byte_utility.body + "\nreturn P196RawDataBytes;")();
  const checks=[];
  function check(name,ok,detail){if(!ok)throw Error("FAILED "+name+(detail?": "+detail:""));checks.push({name,status:"PASS"});}
  function ident(raw){return U.rawIdentity(U.utf8Encode(raw));}
  function pin(x){return {bytes:x.bytes,sha256:x.sha256,computed_git_blob:x.computed_git_blob??x.git_blob};}
  function equal(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&equal(a[k],b[k]));}
  function record(name,raw,expected){check(name,equal(ident(raw),pin(expected)));}
  function includes(name,body,texts){check(name,texts.every(t=>body.includes(t)));}
  function ordered(name,body,texts){let last=-1;check(name,texts.every(t=>{let p=body.indexOf(t,last+1);if(p<0)return false;last=p;return true;}));}
  function occurrences(s,x){const a=[];for(let i=0;;){const p=s.indexOf(x,i);if(p<0)break;a.push(p);i=p+x.length;}return a;}
  function units(raw){
    const hits=[...raw.matchAll(/^( {0,4})(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*/gm)],out={};let cls="";
    for(let i=0;i<hits.length;i++){const h=hits[i],kind=h[0].trimStart().startsWith("class ")?"class":"def";if(h[1]===""&&kind==="class")cls=h[2];if(h[1]===""&&kind==="def")cls="";out[(h[1]&&cls?cls+".":"")+h[2]]=raw.slice(h.index,i+1<hits.length?hits[i+1].index:raw.length);}return out;
  }
  record("byte utility full identity",input.byte_utility.body,input.byte_utility.record);
  check("frozen byte utility",ident(input.byte_utility.body).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  record("complete focused author input",input.packet.body,input.packet.record);
  check("selected author input identity",ident(input.packet.body).computed_git_blob==="e83a46c15d8e00e0d8d946ee9fd73ba855e39160");
  const v=JSON.parse(input.packet.body),inv=v.inverse,pairs=Object.fromEntries(inv.pairs.map(p=>[p.name,p]));
  check("six complete derivation pairs",inv.file_pairs===6&&inv.pairs.length===6&&inv.changed_derivations===4&&inv.literal_copies===2);
  check("full inverse identity",ident(JSON.stringify(inv,null,2)+"\n").computed_git_blob==="a24e2e7dcfdf83f818da161bbb6434a93bc0df5b");
  const expectedPins={host:["233dbf1f63cc0afe8d23620357c0b1455f5021ac","cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"],spec:["6888c4f9c475eda3b2e6113feec4e33e438e5a56","6d47eab85ce419b9deb1276663e1b27b66cbde16"],workflow:["cdc426e0ba266bb6214f4c30d57b00e25bdb4a58","ca9c61428bdefe6d14cf3e52c00f3a521fc1503e"],activation:["849c94da68e901d0f553fb51c1cc2d6ff6eca9da","0f6c2bdf523b3153ebf577e2e3461ee289d9c9c0"],selected_source:["829795348d9a806c05d88c48f8745f137b978ae3","829795348d9a806c05d88c48f8745f137b978ae3"],effective_scope:["91664476534743807d20ef0f4ea3378332e1b5e3","91664476534743807d20ef0f4ea3378332e1b5e3"]};
  let stageCount=0,positionCount=0;
  for(const p of inv.pairs){
    record(p.name+" complete baseline",p.before,p.before_identity);record(p.name+" complete selected",p.after,p.after_identity);
    check(p.name+" exact frozen endpoints",expectedPins[p.name][0]===p.before_identity.computed_git_blob&&expectedPins[p.name][1]===p.after_identity.computed_git_blob);
    check(p.name+" new destination preserves donor path",p.path!==p.before_path&&p.publication_action==="NEW_PATH_FROM_EXACT_IMMUTABLE_BASELINE");
    let current=p.before;
    for(const [i,s]of p.stages.entries()){
      stageCount++;positionCount+=s.positions.length;
      record(p.name+" stage"+i+" before",current,s.before);
      check(p.name+" stage"+i+" exact occurrences",s.old.length>0&&equal(occurrences(current,s.old),s.positions));
      let next=current;for(const at of [...s.positions].reverse())next=next.slice(0,at)+s.new+next.slice(at+s.old.length);
      record(p.name+" stage"+i+" after",next,s.after);
      let reverse=next;const delta=s.new.length-s.old.length;
      for(let j=s.positions.length-1;j>=0;j--){const at=s.positions[j]+j*delta;check(p.name+" stage"+i+" reverse span"+j,reverse.slice(at,at+s.new.length)===s.new);reverse=reverse.slice(0,at)+s.old+reverse.slice(at+s.new.length);}
      check(p.name+" stage"+i+" full inverse",reverse===current);current=next;
    }
    check(p.name+" full forward derivation",current===p.after);
    if(p.stages.length===0)check(p.name+" literal copied body",p.before===p.after);
  }
  check("14 stages and22 positioned replacements",stageCount===14&&positionCount===22&&inv.stages===14&&inv.positions===22);
  const inherited=Object.fromEntries(v.inherited.map(x=>[x.name,x]));
  check("eight inherited complete components",v.inherited.length===8);
  const s=JSON.parse(pairs.spec.after),old=JSON.parse(pairs.spec.before),activation=JSON.parse(pairs.activation.after);
  for(const x of v.inherited){record("inherited "+x.name,x.body,x.record);check("inherited "+x.name+" source pin",equal(pin(x.record),pin(s.frozen[x.name]))&&x.path===s.frozen[x.name].path&&x.disposition==="BYTE_IDENTICAL_FROZEN_COMPONENT");}
  for(const key of ["original311","original302","frozen","runtime","current_job_metadata","limits","native_limits"])check("unchanged "+key,equal(s[key],old[key]));
  check("unchanged effective source and scope",equal(pin(s.effective_scope),pin(old.effective_scope))&&equal(s.source_decision.selected_source,old.source_decision.selected_source));
  check("unchanged native counts plus explicit311 prohibition",equal(s.counts,{...old.counts,old311_requests:0}));
  check("same source review and inverse",s.source_decision.source_review===old.source_decision.source_review&&s.source_decision.inverse_git_blob===old.source_decision.inverse_git_blob);
  const hp=units(pairs.host.before),hn=units(pairs.host.after);
  const changed=["load_spec","require_bound","source_preflight","RemainingFourHost.event","RemainingFourHost.current_job","RemainingFourHost.normalized_upload_members","RemainingFourHost.authenticate_parent_and_original","RemainingFourHost.authenticate_retained311","RemainingFourHost.materialize_inputs","RemainingFourHost.actual_binding","RemainingFourHost.close","remaining"].sort();
  check("only declared Python units changed",equal(Object.keys(hn).filter(k=>hp[k]!==hn[k]).sort(),changed)&&Object.keys(hp).every(k=>k in hn));
  for(const key of Object.keys(hn).filter(k=>!changed.includes(k)))check("literal inherited unit "+key,hn[key]===hp[key]);
  for(const key of ["load_spec","source_preflight","RemainingFourHost.current_job","RemainingFourHost.materialize_inputs"]){
    check("schema-only "+key,hp[key].replaceAll("p196-original18-retained311-remaining4-","p196-original18-retained314-remaining4-").replaceAll("ROOT_BOUND_FOR_ONE_RETAINED311_CARRIER_AND_REMAINING4","ROOT_BOUND_FOR_ONE_RETAINED314_CARRIER_AND_REMAINING4")===hn[key]);
  }
  const p=s.parent,q=s.original311,r=s.upload_recovery;
  const obs=v.observed;
  for(const [key,item]of Object.entries(obs))if(item&&typeof item.body==="string")record("observed "+key,item.body,item.record);
  const term=JSON.parse(obs.terminal.body),custody=JSON.parse(obs.custody_summary.body),binding302=JSON.parse(obs.original302_binding.body);
  check("actual314 terminal identity",obs.terminal.record.computed_git_blob==="952f86aee1910b117bed4e5ca5d7f783b238fad5");
  check("actual314 complete log identity",obs.original314_log.record.computed_git_blob==="6b49857b043aba9952082e826a63c5e464dea2c6");
  check("actual314 source run job attempt",["source_commit","base_commit","run_id","job_id","attempt"].every(k=>p[k]===term[k])&&p.run_id===52040468355&&p.job_id===160907746222);
  check("actual314 artifact bound",p.artifact.id===term.artifact.id&&p.artifact.bytes===term.artifact.bytes&&p.artifact.sha256===term.artifact.sha256&&p.artifact.id===17948526424);
  check("actual314 no Lean failure boundary",term.native_processes===0&&term.new_native_acceptance===false&&equal(term.failure,p.failure)&&p.failure.message==="Retained311 complete inventory differs");
  check("actual314 binding and custody summary",equal(pin(p.binding),pin(custody.binding_record))&&custody.files===28&&custody.custody_errors===0&&custody.unverified_files===0&&custody.native_acceptance===false);
  check("actual314 raw log contains failure",obs.original314_log.body.includes('ORIGINAL18_REMAINING4_FAILURE {"message": "Retained311 complete inventory differs", "type": "RuntimeError"}'));
  const logLines=obs.original314_log.body.split("\n"),summaryLine=logLines.find(x=>x.includes("ORIGINAL18_REMAINING4_CUSTODY "));
  check("custody summary comes from actual saved log",!!summaryLine&&equal(JSON.parse(summaryLine.slice(summaryLine.indexOf("ORIGINAL18_REMAINING4_CUSTODY ")+"ORIGINAL18_REMAINING4_CUSTODY ".length)),custody));
  record("complete saved311 upload log",input.original311_log.body,input.original311_log.record);
  check("saved311 log identity",input.original311_log.record.computed_git_blob==="59969bb519ec39f0b8f0565c4272caa34a70d800");
  const oldLog=input.original311_log.body.split("\n");
  check("all seven311 upload observations literal",obs.original311_upload_observations.length===7&&obs.original311_upload_observations.every(x=>oldLog[x.n-1]===x.l));
  check("observed311 fixed upload root and406 physical files",input.original311_log.body.includes("path: /home/runner/work/_temp/p196-original18-remaining5-host-evidence")&&input.original311_log.body.includes("With the provided path, there will be 406 files uploaded")&&input.original311_log.body.includes("include-hidden-files: false"));
  check("observed314 fixed upload root and29 physical files",obs.original314_log.body.includes("path: /home/runner/work/_temp/p196-original18-remaining4-host-evidence")&&obs.original314_log.body.includes("With the provided path, there will be 29 files uploaded")&&obs.original314_log.body.includes("The least common ancestor is /home/runner/work/_temp."));
  check("both exact prefixes",r.outer314_prefix==="p196-original18-remaining4-host-evidence/"&&r.inner311_prefix==="p196-original18-remaining5-host-evidence/");
  check("separate physical and logical counts",r.outer314_zip_regular_files===29&&r.inner311_zip_regular_files===406&&r.inner311_logical_regular_files===407&&q.payload_files===406);
  check("original302 binding raw identity",obs.original302_binding.record.computed_git_blob==="6c0e010da83e43829bddb3c77ab84ceabf062cb2"&&equal(pin(obs.original302_binding.record),pin(s.original302.host_binding)));
  const prefix=q.historical_original302_prefix,omitted=r.omitted_member.slice(prefix.length),twin=r.visible_twin_member.slice(prefix.length);
  check("named omitted path and visible twin inside same302 view",r.omitted_member.startsWith(prefix)&&r.visible_twin_member.startsWith(prefix)&&prefix==="original302-files/");
  const hidden=Object.keys(binding302.files).filter(k=>k.split("/").some(x=>x.startsWith(".")));
  check("sole historical hidden source",equal(hidden,[omitted]));
  check("original302 both source records identical",equal(pin(binding302.files[omitted]),pin(binding302.files[twin]))&&equal(pin(binding302.files[omitted]),pin(r.exact_identity)));
  check("pinned5924-byte workflow",r.exact_identity.bytes===5924&&r.exact_identity.computed_git_blob==="78c4f09f62c8c05176b4ce0f360e59cdf0d35beb");
  const norm=hn["RemainingFourHost.normalized_upload_members"],outer=hn["RemainingFourHost.authenticate_parent_and_original"],inner=hn["RemainingFourHost.authenticate_retained311"],bind=hn["RemainingFourHost.actual_binding"];
  includes("normalization validates all physical names",norm,['self.zip_members(archive, lim["parent_zip_entries"], lim["parent_uncompressed_bytes"])',"info.filename.startswith(prefix)",'info.filename.rstrip("/") == prefix[:-1]',"require(not outside and len(physical) == regular_files"]);
  includes("normalization strips only fixed leading prefix",norm,["require(name.startswith(prefix)","logical = name[len(prefix):]","safe_relative(logical)","require(logical not in members"]);
  check("no basename or suffix normalization implementation",!norm.includes(".endswith(prefix)")&&!norm.includes(".rpartition(")&&!norm.includes(".rsplit(")&&!norm.includes(".name"));
  includes("outer exact inventory and immutable binding",outer,['p["binding"]["member"] in members','set(members) == expected_names','binding["copied_files"] == p["payload_files"] == len(binding["files"])','binding["custody_errors"] == []','binding["unverified_diagnostic_files"] == {}']);
  includes("outer historical311 identity stays separate",outer,['binding["whole_parent_artifact"] == q["artifact"]','expected["bytes"] == q["artifact"]["bytes"]','expected["sha256"] == q["artifact"]["sha256"]','destination = None']);
  includes("outer source and pre-native failure are required",outer,['failed["failure"] == p["failure"]','failed["native_started"] is False and failed["native_failure"] is None','source["source_records"] == p["reviewed_source_records"]','job["id"] == p["job_id"] and job["run_id"] == p["run_id"]']);
  includes("outer failure cannot become acceptance",outer,['binding["child_directory_relocated_once"] is False','binding["observed_continuation_acceptance_record"] is None','binding["native_acceptance_claimed_by_collector"] is False','"current314_native_acceptance": False']);
  ordered("all outer bytes precede nested view",outer,["record = self.stream_member", 'require(len(records) == p["regular_files"]', 'with archive.open(members[p["retained_original311_member"]]',"TimedSeekReader", "self.authenticate_retained311"]);
  includes("whole314 immutability and no nested copy",outer,['"nested311_materialized_zip_copies": 0','fingerprint(path.lstat()) == whole_before','zipfile.ZipFile(reader, "r")']);
  includes("exact singleton omission guard",inner,["omitted in binding[\"files\"] and twin in binding[\"files\"]","omitted not in members and twin in members","set(members) == expected_names - {omitted}",'len(members) == recovery["inner311_zip_regular_files"]']);
  includes("both descriptor identities required",inner,['for name in (omitted, twin):','projected(binding["files"][name])','projected(recovery["exact_identity"])']);
  ordered("twin received and checked before restoration",inner,["rec = self.stream_member", "twin_record, twin_raw = file_record", 'expected_record(twin_record, projected(recovery["exact_identity"])',"restored_record = new_bytes",'expected_record(restored_record, projected(binding["files"][omitted])',"self.parent_files[omitted] = restored_record"]);
  includes("restoration remains byte-derived not synthesized",inner,["twin_raw, self.out, readonly=True",'small_total += recovery["exact_identity"]["bytes"]','small_total <= lim["nonarchive_bytes"]']);
  includes("original302 complete identity map required",inner,['projected(original["host_binding"])','set(mapped_originals) ==','len(mapped_originals) == 202','expected_record(rec, projected(pin), "retained exact original302 member " + name)']);
  includes("raw bindings preserved verbatim",inner,['new_bytes(view / p["binding"]["member"], raw, self.out, readonly=True)']);
  check("no historical binding rewrite",!inner.includes("new_json(view / p[\"binding\"][\"member\"]")&&!inner.includes("old_binding[\"files\"][omitted] ="));
  includes("restoration receipt carries exact provenance",inner,['"EXACT_SOURCE_RESTORED_FROM_AUTHENTICATED_CARRIED_VISIBLE_TWIN"','"outer314_binding_record"','"retained311_binding_record"','"original302_binding_record": old_record','"restored_bytes_claimed_as_original311_zip_member": False','"historical_binding_bytes_modified": False','"other_missing_members_allowed": []']);
  includes("logical and received members distinguished",inner,['"ALL407_LOGICAL_MEMBERS_AUTHENTICATED_WITH_ONE_EXACT_VISIBLE_TWIN_RESTORATION"','"archive_regular_members": len(members)','"logical_regular_members": len(self.parent_files)','"historical_source_restoration_record": self.hidden_restoration_record']);
  check("old all407 physical claim removed",!pairs.host.after.includes("ALL407_MEMBERS_AUTHENTICATED_WITH_COMPLETE311_CUSTODY"));
  includes("retained306 and295 distinctions",inner,['destination = None','"retained_whole306_record": old_whole_record','"historical295_payload_read_again": False','"historical302_virtual_archive_records": inherited']);
  includes("native binding separates current and inherited authority",bind,['art = self.spec["parent"]["artifact"]','"continuation311"','"continuation314"','"transport_artifact": self.spec["parent"]["artifact"]','"retained311_archive_record": self.retained311_archive_record','"native_authority_is_retained311": True','"new314_native_acceptance": False']);
  const records={};records[old.workflow.controller_path]=pairs.host.before_identity;records[old.workflow.spec_path]=pairs.spec.before_identity;records[old.workflow.inactive_path]=pairs.workflow.before_identity;
  for(const rec of [...Object.values(old.frozen),old.effective_scope,{path:old.source_decision.path,...old.source_decision.selected_source}])records[rec.path]=pin(rec);
  check("full13 historical source-gate records reproduce",Object.keys(records).length===13&&Object.keys(p.reviewed_source_records).length===13&&Object.entries(records).every(([k,r])=>equal(pin(r),pin(p.reviewed_source_records[k]))));
  check("historical failure scope preserves executed counts",equal(p.native_scope,old.counts));
  check("no old archive endpoints authorized",[q.artifact.id,q.historical306_artifact.id,s.original302.artifact.id].every(id=>s.forbidden_new_artifact_ids.includes(id))&&!s.forbidden_new_artifact_ids.includes(p.artifact.id));
  check("limits unchanged at1200 and900 seconds",s.limits.prepare_wall_seconds===1200&&s.limits.download_wall_seconds===900&&equal(s.limits,old.limits));
  includes("unchanged request counter gate",hn["RemainingFourHost.response_parent"],['self.counts["parent_archive_endpoint_requests"] == 0','self.spec["parent"]["artifact"]["id"]']);
  includes("restored snapshot included in new upload",pairs.workflow.after,["include-hidden-files: true","compression-level: 0","if-no-files-found: error"]);
  includes("upload stays inside owned output and fallback",pairs.workflow.after,["${{ runner.temp }}/p196-original18-retained314-remaining4-host-evidence","${{ runner.temp }}/p196-original18-standalone"]);
  check("no broad temp upload",!pairs.workflow.after.includes("path: ${{ runner.temp }}\n")&&!pairs.workflow.after.includes("${{ github.workspace }}"));
  ordered("hosted preflight precedes sole acquisition",pairs.workflow.after,["remaining4_host.py preflight","remaining4_host.py run","remaining4_host.py collect","actions/upload-artifact@v4"]);
  includes("unchanged one-thread and memory workflow limits",pairs.workflow.after,['timeout-minutes: 60','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"',"ulimit -v 8388608","cancel-in-progress: false"]);
  check("workflow and controller pins coupled",activation.workflow_git_blob===pairs.workflow.after_identity.computed_git_blob&&activation.spec_git_blob===pairs.spec.after_identity.computed_git_blob&&activation.controller_git_blob===pairs.host.after_identity.computed_git_blob&&activation.parent_artifact_id===p.artifact.id);
  check("inactive actual execution binding",activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null);
  includes("two-path activation guard retained",hn.source_preflight,["len(delta) == 5",'changed == {w["active_path"]: "A", w["activation_path"]: "M"}','ast.parse(self_raw.decode("utf-8")']);
  check("source-only boundaries retained",v.limitations.python_ast_or_controller_execution===false&&v.limitations.new_original_requests===0&&v.limitations.native_processes===0&&v.limitations.current_native_acceptance===false);
  check("artifact-only parent bodies remain honest",v.limitations.original314_binding_body==="ARTIFACT_ONLY_REQUIRE_LIVE_IDENTITY_CHECK"&&v.limitations.original311_binding_body==="ARTIFACT_ONLY_REQUIRE_LIVE_IDENTITY_CHECK");
  check("no prior native review rerun requested",v.parent_native_authority.re_review_requested===false&&v.parent_native_authority.peer==="7d2790a5cc986ad20705531344f54bdf1f528904");
  return {schema:"p196-retained314-transport-independent-checks-v1",status:"PASS_SOURCE_ONLY_NO_RUNTIME_EXECUTION",check_count:checks.length,checks,source:pairs.host.after_identity,scope:{fresh_modules:4,full_endpoints:5,arguments:69,stages:[15,26],retained_objects:21,final_objects:25},inverse:{pairs:6,stages:14,positions:22},provider_native_ref_actions:0,python_ast_executed:false,original314_archive_acquired:false,current_native_acceptance:false};
}
