function staticRecovery66(inputs,metadata,inverse,P){
const checks=[],eq=(name,a,b)=>checks.push({name,ok:P.equal(a,b)}),ok=(name,v)=>checks.push({name,ok:!!v});
const script=inputs.script.raw,workflow=inputs.workflow.raw,t=JSON.parse(inputs.template.raw);
for(const [name,x] of Object.entries({...inputs,...metadata}))eq("input.hash."+name,P.textPin(x.raw),x.identity);
for(const c of inverse.components){eq(c.name+".parent.pin",P.textPin(c.before),c.parent);eq(c.name+".current.pin",P.textPin(c.after),c.current);eq(c.name+".fetched",c.after,inputs[c.name==="disabled_activation_template"?"template":c.name].raw);let v=c.before;for(let i=0;i<c.operations.length;i++){const o=c.operations[i];eq(c.name+".forward.span."+i,v.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);v=v.slice(0,o.offset_utf16)+o.after+v.slice(o.offset_utf16+o.before.length);}eq(c.name+".forward.whole",v,c.after);for(let i=c.operations.length-1;i>=0;i--){const o=c.operations[i];eq(c.name+".reverse.span."+i,v.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);v=v.slice(0,o.offset_utf16)+o.before+v.slice(o.offset_utf16+o.after.length);}eq(c.name+".reverse.whole",v,c.before);}
eq("edit.counts",inverse.components.map(c=>c.operations.length),[42,12,1]);
const spans=s=>{const m=[...s.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)[^\n]*:/gm)],end=s.indexOf('if __name__=="__main__":');return m.map((x,i)=>({name:x[1],text:s.slice(x.index,i+1<m.length?m[i+1].index:end).trimEnd()}));};
const old=spans(inverse.components[0].before),now=spans(script),by=new Map(now.map(s=>[s.name,s.text])),prior=new Map(old.map(s=>[s.name,s.text]));
const preserved=now.filter(s=>prior.get(s.name)===s.text).map(s=>s.name),changed=now.filter(s=>prior.has(s.name)&&prior.get(s.name)!==s.text).map(s=>s.name),added=now.filter(s=>!prior.has(s.name)).map(s=>s.name);
eq("whole.helpers.preserved",preserved,["need","serial","pin","NoRedirect","request","api","file_at","read_blob","log_record","save_local","emit","is_critical","member_pin"]);eq("whole.changed.bodies",changed,["member_order","main"]);eq("whole.added.body",added,["download"]);
eq("template.script",t.script,inputs.script.identity);eq("template.workflow",t.workflow,inputs.workflow.identity);eq("template.disabled",t.status,"DISABLED_PREPARATION_TEMPLATE");eq("template.parent",t.expected_parent,null);eq("template.peer",t.independent_peer,null);eq("template.schema",t.schema,"P196_NATIVE66_READ_ONLY_RECOVERY_ACTIVATION_V1");
eq("template.io",t.io_policy,{git_writes:0,original_endpoint_requests:1,original_job_log_requests:0,compiler_calls:0,provider_calls:0,automatic_retry:false});
const jsonline=n=>JSON.parse(script.match(new RegExp("^"+n+"=(.+)$","m"))[1]),num=n=>Number(script.match(new RegExp("^"+n+"=(\\d+)$","m"))[1]);
eq("literal.repository",jsonline("REPO"),"taco-jpg/p196-algorithm");eq("literal.run",num("RUN"),t.original_run);eq("literal.job",num("JOB"),t.original_job);eq("literal.head",jsonline("HEAD"),t.original_head);eq("literal.artifact",num("ARTIFACT"),t.artifact_id);eq("literal.size",num("SIZE"),t.artifact_bytes);eq("literal.digest",jsonline("DIGEST"),t.artifact_sha256);eq("literal.metadata",jsonline("METADATA_PINS"),t.original_metadata);eq("template.archive",t.archive,{bytes:t.artifact_bytes,sha256:t.artifact_sha256});
const r=JSON.parse(metadata["ORIGINAL_RUN.json"].raw),j=JSON.parse(metadata["ORIGINAL_JOBS.json"].raw),a=JSON.parse(metadata["ORIGINAL_ARTIFACT.json"].raw),access=JSON.parse(metadata["ORIGINAL_ACCESS.json"].raw);
for(const [k,v]of Object.entries(t.original_metadata))eq("metadata.pin."+k,metadata[k].identity,v);
eq("run.binding",[r.id,r.head_sha,r.run_attempt,r.status,r.conclusion,r.repository.full_name],[t.original_run,t.original_head,1,"completed","failure","taco-jpg/p196-algorithm"]);
const jobs=j.jobs.filter(x=>x.id===t.original_job);eq("job.count",jobs.length,1);if(jobs.length===1)eq("job.authenticated.fields",[jobs[0].run_id,jobs[0].status,jobs[0].conclusion],[t.original_run,"completed","failure"]);
eq("artifact.binding",[a.id,a.size_in_bytes,a.digest,a.expired,a.workflow_run.id,a.workflow_run.head_sha],[t.artifact_id,t.artifact_bytes,"sha256:"+t.artifact_sha256,false,t.original_run,t.original_head]);
eq("access.identity",[access.run,access.job,access.head],[t.original_run,t.original_job,t.original_head]);eq("access.run",access.completed_run,t.original_metadata["ORIGINAL_RUN.json"]);eq("access.jobs",access.completed_jobs,t.original_metadata["ORIGINAL_JOBS.json"]);eq("access.artifact",access.artifact_metadata,t.original_metadata["ORIGINAL_ARTIFACT.json"]);eq("access.log.count",access.job_log_requests,2);eq("access.log.results",access.job_log_results,["Transport closed","Transport closed"]);
const required=[
['attempt','need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","Recovery rerun disabled")'],
['script.argv','len(sys.argv)==2 and source["git_blob"]==sys.argv[1]'],
['status','control["status"]=="ROOT_AUTHORIZED_NATIVE66_READ_ONLY_RECOVERY"'],
['peer','control.get("independent_peer") is not None'],
['parent','[p["sha"] for p in head["parents"]]==[parent]'],
['activation.diff','len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob'],
['workflow.pin','pin(workflow_raw)==control["workflow"]'],
['archive.single','DOWNLOAD_CAPTURE["artifact_api_requests"]==1'],
['archive.bound','len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST'],
['archive.save','archive_pin=save_local("archive/NATIVE66_ORIGINAL.zip",data)'],
['archive.limit','0<len(members)<=20000 and len(items)<=20000 and sum(x.file_size for x in items)<=536870912'],
['path.canonical','canonical==name and name not in names'],
['path.safe','not path.is_absolute() and ".." not in path.parts'],
['path.symlink','not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16)'],
['directory.empty','not item.is_dir() or item.file_size==0'],
['critical.limit','sum(item.file_size for item in members if is_critical(item.filename))<=33554432'],
['chunks','CHUNK_BYTES=6144'],
['log.limit','MAX_LOG_BYTES=67108864'],
['emit.pin','need(emitted==p,"Emitted member pin differs")'],
['batch.unknown','original_results=batch.get("results") if isinstance(batch,dict) else None'],
['uninvoked.unknown','original_uninvoked=batch.get("uninvoked") if isinstance(batch,dict) else None'],
['batch.present','"batch_present":batch is not None'],
['no.adoption','"canonical_adoption":False'],
['archive.not.published','"archive_git_blob_published":False'],
['stop.count','"original_endpoint_requests":DOWNLOAD_CAPTURE["artifact_api_requests"]']
];for(const [name,s]of required)ok("guard."+name,script.includes(s));
ok("download.after.activation",script.indexOf("    data=download()")>script.indexOf('need(access["job_log_requests"]'));
eq("download.call.count",(script.match(/^    data=download\(\)$/gm)||[]).length,1);
const dl=by.get("download");ok("download.token.free.signed",dl.includes("urllib.request.urlopen(urllib.request.Request(url),timeout=180)"));ok("download.no.redirect.auth",dl.includes("urllib.request.build_opener(NoRedirect).open(req,timeout=120)"));ok("download.https",dl.includes('parsed.scheme=="https" and bool(parsed.hostname)'));ok("download.no.loop",!/\b(for|while)\s/.test(dl));
ok("no.original.logs",!script.includes('"/actions/jobs/')&&!script.includes('"/actions/runs/'));ok("no.git.write",!/\b(POST|PATCH|PUT|DELETE)\b/.test(script));ok("no.compiler.process",!/\b(subprocess|Popen|os\.system|os\.popen|exec\(|eval\()\b/.test(script));
eq("workflow.permissions",workflow.match(/permissions:\n[\s\S]*?(?=\nconcurrency:)/)[0],"permissions:\n  contents: read\n  actions: read");
for(const s of ['if: github.run_attempt == 1','timeout-minutes: 25','cancel-in-progress: false','if: always()','actions/upload-artifact@v4','retention-days: 30','if-no-files-found: error',inputs.script.identity.git_blob,inputs.script.identity.sha256,String(inputs.script.identity.bytes)])ok("workflow."+s,workflow.includes(s));
ok("workflow.no.checkout",!workflow.includes("actions/checkout"));ok("workflow.no.write",!workflow.includes(": write"));
const p=JSON.parse(metadata.parent_peer.raw);eq("prior.closed",p.status,"CLOSED_NO_AMENDMENT");eq("prior.script",p.script,inverse.components[0].parent);eq("prior.workflow",p.workflow,inverse.components[1].parent);eq("prior.template",p.template,inverse.components[2].parent);
return {schema:"P196_NATIVE66_RECOVERY_INDEPENDENT_STATIC_CHECKS_V1",checks,total:checks.length,failed:checks.filter(x=>!x.ok),preserved_helpers:preserved,changed_bodies:changed,added_bodies:added,execution:"Static text and metadata only; reviewed Python/YAML, archive, source, compiler, provider and ref actions were not executed."};
}
function staticRecovery66Packet(author,inputs,metadata,P){
 const c=[],eq=(n,a,b)=>c.push({name:n,ok:P.equal(a,b)}),yes=(n,b)=>c.push({name:n,ok:!!b});const a=author.author_api.value,ix=author.author_index.value,m=author.author_map.value,oc=author.output_contract.value,p=JSON.parse(metadata.parent_peer.raw),t=JSON.parse(inputs.template.raw),pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 for(const [k,v]of Object.entries(author))eq("packet.hash."+k,P.textPin(v.raw),v.identity);
 for(const k of ["script","workflow"]){eq("api.pin."+k,pin(a.current[k]),inputs[k].identity);eq("api.body."+k,a.current[k].full_source,inputs[k].raw);eq("index.pin."+k,ix[k],inputs[k].identity);}
 eq("api.template.pin",pin(a.current.template),inputs.template.identity);eq("api.template.data",a.current.template.full_data,t);eq("index.template",ix.template,inputs.template.identity);eq("api.inverse",a.whole_inverse,inputs.inverse.identity);eq("index.inverse",ix.inverse,inputs.inverse.identity);eq("index.api",ix.api,author.author_api.identity);
 for(const [k,v]of Object.entries(a.inputs)){eq("api.input.pin."+k,v.pin,metadata[k].identity);eq("api.input.data."+k,v.data,JSON.parse(metadata[k].raw));}
 eq("api.predecessor.peer",a.predecessor.peer,metadata.parent_peer.identity);eq("api.predecessor.index",a.predecessor.index,p.author_index);eq("api.predecessor.api",a.predecessor.api,p.author_api);eq("api.predecessor.script",a.predecessor.script,p.script);eq("api.predecessor.workflow",a.predecessor.workflow,p.workflow);eq("api.download.donor",a.download_donor,metadata.download_donor.identity);
 eq("api.output.pin",a.output_contract.pin,author.output_contract.identity);eq("api.output.data",a.output_contract.data,oc);eq("api.io",a.io_policy,t.io_policy);
 eq("root.fields",a.root_interface.fill,["status","expected_parent","independent_peer"]);eq("index.root",ix.root_activation,a.root_interface);eq("handoff.index",author.author_handoff.value.index,author.author_index.identity);eq("handoff.api",author.author_handoff.value.api,author.author_api.identity);
 eq("output.metadata",oc.metadata_provenance.pins,t.original_metadata);eq("output.chunk",oc.chunk_contract.raw_bytes,6144);eq("output.limits",oc.limits,{max_line_bytes:16384,max_log_bytes:67108864,max_critical_raw_bytes:33554432,max_archive_entries:20000,max_archive_raw_bytes:536870912});
 eq("output.artifact.identity",[oc.archive_acquisition.artifact_id,oc.archive_acquisition.bytes,oc.archive_acquisition.sha256],[t.artifact_id,t.artifact_bytes,t.artifact_sha256]);
 eq("map.count",m.entries.length,16);eq("map.files",m.files.length,16);yes("map.unique",new Set(m.entries.map(e=>e.path)).size===16);yes("map.no.activation",m.entries.every(e=>!e.path.endsWith("/ACTIVATE.json")));
 for(const f of m.files){const e=m.entries.find(e=>e.path===f.path);yes("map.entry."+f.path,e);if(e){eq("map.blob."+f.path,e.sha,f.git_blob);eq("map.mode."+f.path,[e.type,e.mode],["blob","100644"]);}}
 for(const f of ix.files){const e=m.files.find(e=>e.path===f.path);yes("index.placement."+f.path,e);if(e)eq("index.filepin."+f.path,pin(e),pin(f));}
 return c;
}