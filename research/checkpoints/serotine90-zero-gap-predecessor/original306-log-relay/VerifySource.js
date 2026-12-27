function verifyRelaySourcePacket(i) {
 const U=new Function(i.utility+";return P196RawDataBytes;")(), id=s=>U.rawIdentity(U.utf8Encode(s));
 const rows=[], ok=(name,value)=>{if(!value)throw new Error(name);rows.push({name,pass:true});};
 const files=Object.fromEntries(i.files.map(f=>[f.name,f]));
 for(const f of i.files)ok("whole creation "+f.name,f.before===""&&JSON.stringify(id(f.after))===JSON.stringify(f.after_identity));
 const s=JSON.parse(files["relay-spec.json"].after),a=JSON.parse(files["run-activation.json"].after),w=files["workflow.inactive.yml"].after,c=files["relay_log.py"].after;
 for(const [key,name]of [["controller_git_blob","relay_log.py"],["spec_git_blob","relay-spec.json"],["workflow_git_blob","workflow.inactive.yml"]])ok("activation pin "+key,a[key]===id(files[name].after).computed_git_blob);
 ok("inactive authority",a.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_review","fresh_log_clearance","allow_issue505_recovery_comment"].every(k=>a[k]===null));
 ok("future authority NULL",Object.values(s.future).every(x=>x===null));
 for(const [name,o]of Object.entries(i.observations))ok("actual observation "+name,id(o.raw).computed_git_blob===o.pin);
 const jobs=JSON.parse(i.observations.jobs.raw),j=jobs.jobs[0],o=s.old_run;
 ok("one actual observed job",jobs.total_count===1&&jobs.jobs.length===1);
 for(const [key,value]of Object.entries({id:o.job_id,run_id:o.run_id,run_attempt:1,head_sha:o.head_sha,workflow_name:o.workflow_name,name:o.job_name,status:"completed",conclusion:"failure",completed_at:o.completed_at}))ok("literal actual job "+key,j[key]===value);
 ok("exact306 source",o.run_id===52030181685&&o.job_id===160874489354&&o.head_sha==="8445c9ee93a6a9a60a0f672fe8fac4637aade881");
 ok("24MiB log bound",s.limits.log_bytes===25165824);
 ok("one comment bound",s.issue_number===505&&s.limits.issue_comments===1&&s.limits.comment_bytes===16384);
 ok("one log/no archive lineage",s.lineage.this_direct_job_log_endpoint_limit===1&&s.lineage.original302_archive_requests===0&&s.lineage.original306_archive_requests===0&&s.lineage.underlying_prior_provider_attempts==="UNKNOWN");
 ok("selected9/stage12 pin",s.selected_members.length===9&&new Set(s.selected_members).size===9&&s.fixed_member_pins["child/evidence/stage-results/12-compile.json"].computed_git_blob==="7c1405bd2b37fa8a28c7feedcb76333ee7642206");
 ok("pinned binding full identity",s.original_binding.bytes===53332&&s.original_binding.computed_git_blob==="6c0e010da83e43829bddb3c77ab84ceabf062cb2"&&s.original_binding.sha256==="9cfd949f9e8b17219544ebe0e61e0af94569637aaeee5fcc55bba6a27bfb6e99");
 ok("permissions",w.includes("  contents: write\n  issues: write\n  actions: read\n"));
 ok("absolute360 deadline",w.includes("timeout --signal=TERM --kill-after=10s 350s")&&w.includes("timeout-minutes: 12")&&s.limits.os_timeout_seconds===360);
 ok("always retain partial",w.includes("if: always()")&&w.includes(s.output_directory));
 ok("workflow complete source/spec pins",w.includes(id(c).computed_git_blob)&&w.includes(id(files["relay-spec.json"].after).computed_git_blob));
 const pair=Object.fromEntries(i.amendment.pairs.map(p=>[p.name,p]));
 for(const p of i.amendment.pairs){ok("amendment before "+p.name,JSON.stringify(id(p.before))===JSON.stringify(p.before_identity));ok("amendment after "+p.name,JSON.stringify(id(p.after))===JSON.stringify(p.after_identity));}
 const x=i.amendment.source_span;
 ok("only BOM source correction",pair.source.before.split(x.before).length===2&&pair.source.before.replace(x.before,x.after)===c&&pair.source.after===c);
 let expected=pair.workflow.before.replace(id(pair.source.before).computed_git_blob,id(c).computed_git_blob).replace(i.amendment.timeout.before,i.amendment.timeout.after);
 ok("workflow only deadline/pin correction",expected===w&&pair.workflow.after===w);
 const oldA=JSON.parse(pair.activation.before);oldA.controller_git_blob=id(c).computed_git_blob;oldA.workflow_git_blob=id(w).computed_git_blob;
 ok("activation only exact pins",JSON.stringify(oldA,null,2)+"\n"===pair.activation.after&&pair.activation.after===files["run-activation.json"].after);
 ok("producer format literal evidence",id(i.producer.raw).computed_git_blob==="70f5e0b2796d6cabaefbd4f1403ab0d5fe9c8d09"&&i.producer.raw.includes('ORIGINAL302_RAW_CHUNK ')&&s.chunk_raw_bytes===49152);
 return{schema:"p196-original306-relay-focused-source-checks-v1",status:"PASS_SOURCE_ONLY",count:rows.length,checks:rows,python_or_native_execution:false,positive_relay_execution:false,provider_requests:0,ref_changes:0};
}