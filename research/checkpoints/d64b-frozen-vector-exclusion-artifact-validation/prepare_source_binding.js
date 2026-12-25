function bindActualIntake(load,hashes){
 const o=load("carry_frozenvector_exclusion_intake_actual_outcome"),m=load("carry_frozenvector_exclusion_intake_manifest");
 const r=load("carry_frozenvector_exclusion_intake_actual_report"),s=load("carry_frozenvector_exclusion_intake_actual_receipt");
 const checks=[];function ck(name,ok,detail){checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);}
 const lines=load("carry_frozenvector_exclusion_intake_actual_canonical_full_log_text").replace(/^\uFEFF/,"").split("\n").map(x=>x.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,""));
 for(const [label,key] of [["SOURCE_BOUND_RECEIPT","receipt"],["CANONICAL_REPORT","report"]]){
  const start="D64B_"+label+"_BEGIN",end="D64B_"+label+"_END";
  const a=lines.map((x,i)=>x===start?i:-1).filter(x=>x>=0),b=lines.map((x,i)=>x===end?i:-1).filter(x=>x>=0);
  ck("unique-footer:"+key,a.length===1&&b.length===1&&b[0]>a[0],{start:a,end:b});
  const raw=lines.slice(a[0]+1,b[0]).join("\n")+"\n";
  ck("exact-footer:"+key,raw===load("carry_frozenvector_exclusion_intake_actual_"+key+"_text"),hashes(raw));
  ck("footer-digest:"+key,lines.includes("D64B_"+label+"_SHA256="+hashes(raw).sha256),hashes(raw));
 }
 ck("canonical-success",o.status==="PASS_CANONICAL_AWAITING_FIRST_INTAKE"&&o.run.status==="completed"&&o.run.conclusion==="success",o.status);
 ck("canonical-identity",o.source_commit==="19e6e88b50c741f1f0452d58e755432b2583f4da"&&o.source_tree==="6e27aa003fcc4c781007becd7f2fe6e00b0fdf13"&&o.base_commit===m.base_commit,{source:o.source_commit,tree:o.source_tree,base:o.base_commit});
 ck("receipt-report-identity",s.source_commit===o.source_commit&&r.source_commit===o.source_commit&&s.base_commit===m.base_commit&&r.base===m.base_commit,{source:r.source_commit,base:r.base});
 ck("successful-records",s.status==="VERIFIED_CHANGED_ONLY"&&s.errors.length===0&&r.status==="passed"&&r.errors.length===0,{receipt:s.status,report:r.status});
 ck("four-selected",JSON.stringify([...r.requested_build_modules].sort())===JSON.stringify([...m.new_modules].sort())&&m.new_modules.length===4,m.new_modules);
 const replay=r.phases.kernel_replay;
 ck("actual-replay-partition",replay.module_count===4&&replay.requested_replay_count===4&&replay.accepted_unchanged_count===0&&replay.incomplete_count===0,{module_count:replay.module_count,fresh:replay.requested_replay_count,reused:replay.accepted_unchanged_count,incomplete:replay.incomplete_count,keys:replay.accepted_module_keys});
 for(const [name,row] of Object.entries(m.modules))ck("source-report:"+name,r.source_modules_sha256[name]===row.sha256,{sha256:row.sha256});
 for(const phase of ["rules","build","kernel_replay","axioms"])ck("phase:"+phase,r.phases[phase].status==="passed"&&!r.phases[phase].errors?.length,r.phases[phase].status);
 ck("required-fresh",JSON.stringify(m.required_fresh_modules)===JSON.stringify(["P196.N76LiteralBridge.FrozenVectorExclusion"]),m.required_fresh_modules);
 ck("one-endpoint",r.phases.axioms.endpoint_entries_checked===1&&m.required_final_endpoints.length===1,m.required_final_endpoints);
 const before=s.files.filter(x=>x.path==="kernel-replay-before.json"),after=s.files.filter(x=>x.path==="kernel-replay-ok.json");
 ck("two-ledgers",before.length===1&&after.length===1,{before,after});
 const ancillary=load("carry_frozenvector_exclusion_intake_prospective_contract").expected_ancillary_names;
 const names=[...s.files.map(x=>x.path),...ancillary].sort();
 ck("derived63members",s.files.length===47&&ancillary.length===16&&names.length===63&&new Set(names).size===63,{receipt:47,ancillary:16,total:names.length});
 ck("safe-derived-names",names.every(p=>!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>!x||x==="."||x==="..")),names);
 const peer=load("carry_frozenvector_exclusion_intake_actual_canonical_controls_peer");
 ck("canonical-peer",peer.status==="PASS"&&peer.candidate_commit===o.source_commit&&peer.candidate_tree===o.source_tree,{status:peer.status,candidate:peer.candidate_commit,tree:peer.candidate_tree});
 const ve=[],le=[];
 function sub(text,old,next,edits){const count=text.split(old).length-1;if(!count)throw Error("missing-binding:"+old);edits.push({old,new:next,count});return text.split(old).join(next);}
 let v=load("carry_frozenvector_exclusion_intake_prospective_validator_text");
 for(const [old,next] of [
  ["'UNBOUND_ACTUAL_REPORT_SHA256'","'"+o.report.sha256+"'"],
  ["'UNBOUND_ACTUAL_RECEIPT_SHA256'","'"+o.receipt.sha256+"'"],
  ["assert replay['accepted_unchanged_count']=='UNBOUND_ACTUAL_UNCHANGED_REPLAYS' and replay['requested_replay_count']=='UNBOUND_ACTUAL_FRESH_REPLAYS'","assert replay['accepted_unchanged_count']==0 and replay['requested_replay_count']==4"]
 ])v=sub(v,old,next,ve);
 let l=load("carry_frozenvector_exclusion_intake_prospective_launcher_text");
 for(const [old,next] of [
  ["UNBOUND_ACTUAL_ARCHIVE_SHA256",o.artifact.digest.slice(7)],
  ["UNBOUND_ACTUAL_DELIVERY_SHA256",load("carry_frozenvector_exclusion_intake_actual_delivery_pin").sha256],
  ["UNBOUND_ACTUAL_REPORT_SHA256",o.report.sha256],
  ["UNBOUND_ACTUAL_RECEIPT_SHA256",o.receipt.sha256],
  [load("carry_frozenvector_exclusion_intake_prospective_validator_pin").sha256,hashes(v).sha256],
  ["'UNBOUND_ACTUAL_ARCHIVE_SIZE_BYTES'",String(o.artifact.size_in_bytes)],
  ["'--artifact-id', 'UNBOUND_ACTUAL_ARTIFACT_ID'","'--artifact-id', '"+o.artifact.id+"'"],
  ["'canonical_artifact_id': 'UNBOUND_ACTUAL_ARTIFACT_ID'","'canonical_artifact_id': "+o.artifact.id]
 ])l=sub(l,old,next,le);
 function inverse(text,edits){for(const e of [...edits].reverse()){ck("inverse-count:"+e.old.slice(0,60),text.split(e.new).length-1===e.count,{count:e.count});text=text.split(e.new).join(e.old);}return text;}
 ck("validator-inverse-exact",inverse(v,ve)===load("carry_frozenvector_exclusion_intake_prospective_validator_text"),{groups:ve.length});
 ck("launcher-inverse-exact",inverse(l,le)===load("carry_frozenvector_exclusion_intake_prospective_launcher_text"),{groups:le.length});
 ck("no-unbound-source",!v.includes("UNBOUND")&&!l.includes("UNBOUND"),{validator:hashes(v),launcher:hashes(l)});
 const inputs=JSON.parse(l.match(/^INPUTS = (.*)$/m)[1]);
 ck("six-inputs",Object.keys(inputs).length===6,inputs);
 const comparison={schema:"p196-frozen-vector-exclusion-actual-intake-binding-owner-comparison-v1",status:"PASS_METADATA_ONLY_NOT_OWNER_VALIDATOR",checks_passed:checks.length,checks,actual_outcome:load("carry_frozenvector_exclusion_intake_actual_outcome_pin"),original_immutable_job_log:load("carry_frozenvector_exclusion_intake_actual_canonical_full_log_pin"),expected_member_names:names,source_scope:331,report_all_repository_source_keys:Object.keys(r.source_modules_sha256).length,original_archive_downloads:0,owner_validator_invocations:0,compiler_invocations:0,Actions_log_requests:0,original_queries:0};
 return {validator:v,launcher:l,input_pins:inputs,expected_archive_members:names,before_ledger:before[0],after_ledger:after[0],edits:{validator:ve,launcher:le},comparison};
}