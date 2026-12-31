function reviewDataRepair(x,H) {
 const checks=[], C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);}, eq=(a,b)=>H.canon(a)===H.canon(b), J=v=>JSON.stringify(v,null,2)+"\n", d=JSON.parse(x.delta), baseT=JSON.parse(x.base_template), nextT=JSON.parse(x.template);
 for(const role of ["worker","workflow"]){
  const from=x["base_"+role],to=x[role],part=d[role];
  C(role+" exact original and current pins",eq(H.fingerprint(from),part.before)&&eq(H.fingerprint(to),part.after));
  C(role+" bounded exact edit count",part.operations.length===(role==="worker"?7:5));
  let v=from;
  for(const op of part.operations){C(role+" unique forward "+op.label,v.split(op.before).length===2);v=v.replace(op.before,op.after);}
  C(role+" complete forward",v===to);
  for(const op of [...part.operations].reverse()){C(role+" unique inverse "+op.label,v.split(op.after).length===2);v=v.replace(op.after,op.before);}
  C(role+" complete inverse",v===from);
 }
 C("template exact original/current pins",eq(H.fingerprint(x.base_template),d.template.before)&&eq(H.fingerprint(x.template),d.template.after));
 C("template seven nonroot changes",d.template.nonroot_operations.length===7&&d.template.nonroot_operations.every(o=>o.path.length===1));
 const transformed=JSON.parse(x.base_template);
 for(const o of d.template.nonroot_operations){const k=o.path[0];C("metadata preimage "+k,o.kind==="add"?!Object.hasOwn(transformed,k):eq(transformed[k],o.before));transformed[k]=o.after;}
 C("template whole forward",J(transformed)===x.template);
 for(const o of [...d.template.nonroot_operations].reverse()){const k=o.path[0];if(o.kind==="add")delete transformed[k];else transformed[k]=o.before;}
 C("template whole inverse",J(transformed)===x.base_template);
 const cfg=s=>JSON.parse(JSON.parse(s.match(/^CONFIG = json\.loads\((.*)\)$/m)[1]));
 C("original fixed four archives and twenty object configuration unchanged",eq(cfg(x.worker),cfg(x.base_worker))&&eq(cfg(x.worker),nextT.fixed_config));
 C("disabled no execution candidate",nextT.enabled===false&&nextT.native_runs===0&&nextT.provider_runs===0&&nextT.git_writes===0&&nextT.component_admission===false);
 C("new ACT path only",nextT.publication_paths.activation.endsWith("/ACT_REPAIR01.json")&&x.workflow.includes("paths:\n      - "+nextT.publication_paths.activation+"\n")&&!x.workflow.includes('fetch(packet+"/ACTIVATION.json"'));
 C("executing worker and workflow bound",eq(nextT.approved_controller,((p)=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1}))(H.fingerprint(x.worker)))&&eq(nextT.approved_workflow,((p)=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1}))(H.fingerprint(x.workflow))));
 C("original failure preserved",eq(nextT.repair_history.original_complete_status,H.fingerprint(x.original_status))&&JSON.parse(x.original_status).error_type==="KeyError"&&JSON.parse(x.original_status).archives_completed===0&&JSON.parse(x.original_status).objects_bound===0);
 const body=(s,name)=>{const at=s.indexOf("def "+name+"(");if(at<0)throw Error(name);const end=s.indexOf("\ndef ",at+1);return s.slice(at,end<0?s.length:end);};
 for(const fn of ["remaining","read_response","archive_bytes","zip_name","inspect_archive","emit_lines"])C("unchanged "+fn,body(x.worker,fn)===body(x.base_worker,fn));
 const auth=body(x.worker,"authority_json"),val=body(x.worker,"validate_current"),out=body(x.worker,"emit_final_status"),main=body(x.worker,"main");
 C("API only two exact repository paths",auth.includes('path in (commit_path, prior_path)')&&auth.includes('(not allow_absent or path == prior_path)')&&x.worker.includes('API = "https://api.github.com/repos/" + REPO'));
 C("API bounded bytes and no pagination",auth.includes('not response.headers.get("Link")')&&auth.includes("read_response(response, 1024 * 1024)")&&auth.includes('range(1, 4)')&&auth.includes('min(30, remaining())'));
 C("actual head and one exact parent",val.includes('commit.get("sha") == head')&&val.includes('len(parents) == 1')&&val.includes('parents[0].get("sha") == ACTIVATION["approved_preparation_commit"]'));
 C("one exact added/modified ACT raw Git blob",val.includes('len(files) == 1')&&val.includes('files[0].get("filename") == ACTIVATION_PATH')&&val.includes('files[0].get("status") in ("added", "modified")')&&val.includes('"previous_filename" not in files[0]')&&val.includes('files[0].get("sha") == digest(ACTIVATION_SOURCE)["git_blob_sha1"]'));
 C("prepared ACT existence checked",val.includes('require(prior is None, "ADDED_ACTIVATION_WAS_ABSENT")')&&val.includes('prior.get("type") == "file"')&&val.includes('prior.get("path") == ACTIVATION_PATH'));
 C("unsupported event file fields removed",!val.includes('commit["removed"]')&&!val.includes('commit["added"]')&&!val.includes('commit["modified"]'));
 const tokenLines=x.worker.split("\n").filter(l=>/\bTOKEN\b/.test(l));
 C("token only masked input guard and fixed authenticated request",tokenLines.length===3&&tokenLines.some(l=>l.includes('os.environ.get("P196_DATA_TOKEN", "")'))&&tokenLines.some(l=>l.includes('"Authorization": "Bearer " + TOKEN'))&&tokenLines.some(l=>l.includes('16 <= len(TOKEN) <= 4096')));
 C("read-only workflow credentials",x.workflow.includes('permissions:\n  contents: read\n')&&!x.workflow.includes('contents: write')&&x.workflow.includes('P196_DATA_TOKEN: $'+'{{ secrets.GITHUB_TOKEN }}'));
 C("no redirect or archive token scope expansion",x.worker.includes("class NoRedirect")&&!body(x.worker,"archive_bytes").includes("TOKEN"));
 C("exact raw activation passed from bootstrap",x.workflow.includes('activation_raw=fetch(packet+"/ACT_REPAIR01.json",262144)')&&x.workflow.includes('"ACTIVATION_SOURCE":activation_raw'));
 C("status complete fixed bound",out.includes("len(raw) > 8192")&&out.includes("len(line) > 16384")&&out.includes('"base64": base64.b64encode(raw)')&&out.includes('**digest(raw)'));
 C("status nonblocking bounded write",out.includes('os.set_blocking(1, False)')&&out.includes("range(64)")&&out.includes("select.select([], [1], [], 0)")&&!out.includes("time.sleep"));
 C("status file preserved before stdout attempt",main.indexOf('exact_write("CAPTURE_STATUS.json", status_raw)')>=0&&main.indexOf('exact_write("CAPTURE_STATUS.json", status_raw)')<main.indexOf('emit_final_status(status_raw)'));
 C("stdout reservation inside old total",body(x.worker,"make_lines").includes('sum(len(line) for line in lines) + 16384 <= MAX_WIRE'));
 const limits={...nextT.prepared_limits};delete limits.final_status_document_bytes;delete limits.final_status_wire_reservation_bytes;
 C("all original resource bounds retained",eq(limits,baseT.prepared_limits)&&eq(nextT.fixed_config.limits,baseT.fixed_config.limits));
 C("no new code loader or mathematical action",!/\b(subprocess|pickle|ctypes|importlib)\b/.test(x.worker)&&!/\bexec\s*\(|\beval\s*\(/.test(x.worker));
 return {schema:"p196-root-data-repair01-current-checks-v1",status:"PASS_EXACT_DATA_REPAIR_STATIC_CONTROLS",current_comparisons:checks.length,checks,archive_acquisition:0,native_execution:0,provider_execution:0,component_admission:false};
}