function checkOriginal66Recovery(c,H){
 const checks=[]; const ck=(name,pass,actual,expected)=>checks.push({name,pass:!!pass,actual,expected});
 const eq=(name,a,b)=>ck(name,H.equal(a,b),a,b);
 for(const x of c.inverse.components){
  eq(x.name+" parent full byte pin",H.textPin(x.before),x.parent);
  eq(x.name+" current full byte pin",H.textPin(x.after),x.current);
  let f=x.before;
  for(let i=0;i<x.operations.length;i++){const o=x.operations[i];ck(x.name+" forward region "+i,f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}
  eq(x.name+" complete forward",H.textPin(f),x.current);
  let b=x.after;
  for(let i=x.operations.length-1;i>=0;i--){const o=x.operations[i];ck(x.name+" reverse region "+i,b.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);b=b.slice(0,o.offset_utf16)+o.before+b.slice(o.offset_utf16+o.after.length);}
  eq(x.name+" complete reverse",H.textPin(b),x.parent);
 }
 const s=c.script,w=c.workflow,t=c.template;
 eq("template source pin",t.script,H.textPin(s));eq("template workflow pin",t.workflow,H.textPin(w));
 eq("template remains disabled",t.status,"DISABLED_PREPARATION_TEMPLATE");eq("parent unset",t.expected_parent,null);eq("peer unset",t.independent_peer,null);
 eq("exact original run",t.original_run,52913307629);eq("exact original job",t.original_job,163815700704);
 eq("exact original head",t.original_head,"f5f192e5493a4e0039751fa65706f2d4915f6272");eq("attempt",t.original_run_attempt,1);
 eq("artifact id",t.artifact_id,18308803861);eq("artifact bytes",t.artifact_bytes,7852892);eq("artifact sha256",t.artifact_sha256,"19ee4d88a0f4c5bc6f0ca27490ebbf3f69b5911fe429d045044b27b54390c5ff");
 eq("archive expected descriptor",t.archive,{bytes:t.artifact_bytes,sha256:t.artifact_sha256});
 eq("I/O policy",t.io_policy,{git_writes:0,original_endpoint_requests:1,original_job_log_requests:0,compiler_calls:0,provider_calls:0,automatic_retry:false});
 for(const [name,v] of Object.entries(c.metadata))eq(name+" exact pin",t.original_metadata[name],v.pin);
 const run=c.metadata["ORIGINAL_RUN.json"].data,jobs=c.metadata["ORIGINAL_JOBS.json"].data,art=c.metadata["ORIGINAL_ARTIFACT.json"].data,access=c.metadata["ORIGINAL_ACCESS.json"].data;
 eq("run terminal binding",[run.id,run.head_sha,run.run_attempt,run.status,run.conclusion],[t.original_run,t.original_head,1,"completed","failure"]);
 const jj=jobs.jobs.filter(j=>j.id===t.original_job);eq("one authenticated job",jj.length,1);
 if(jj.length===1){eq("job actual wrapper fields",[jj[0].id,jj[0].run_id,jj[0].status,jj[0].conclusion],[t.original_job,t.original_run,"completed","failure"]);ck("no fabricated job head/attempt requirement",!s.includes('selected[0]["head_sha"]')&&!s.includes('selected[0]["run_attempt"]'));}
 eq("artifact exact metadata",[art.id,art.size_in_bytes,art.digest,art.expired,art.workflow_run.id,art.workflow_run.head_sha],[t.artifact_id,t.artifact_bytes,"sha256:"+t.artifact_sha256,false,t.original_run,t.original_head]);
 eq("access original binding",[access.run,access.job,access.head],[t.original_run,t.original_job,t.original_head]);
 eq("prior log attempts retained",[access.job_log_requests,access.job_log_results],[2,["Transport closed","Transport closed"]]);
 for(const [field,name] of [["completed_run","ORIGINAL_RUN.json"],["completed_jobs","ORIGINAL_JOBS.json"],["artifact_metadata","ORIGINAL_ARTIFACT.json"]])eq("access "+field,access[field],t.original_metadata[name]);
 const required=[
  ['activation-only comparison','len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob'],
  ['exact activation parent','[p["sha"] for p in head["parents"]]==[parent]'],
  ['script self hash','source["git_blob"]==sys.argv[1]'],['workflow self hash','pin(workflow_raw)==control["workflow"]'],
  ['immutable metadata equality','control["original_metadata"]==METADATA_PINS'],
  ['artifact owner','artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD'],
  ['one artifact request budget','DOWNLOAD_CAPTURE["artifact_api_requests"]==1'],
  ['size-limited download','data=response.read(SIZE+1)'],
  ['exact ZIP hash and size','len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST'],
  ['tokenless signed request','urllib.request.urlopen(urllib.request.Request(url),timeout=180)'],
  ['full ZIP local preservation','archive_pin=save_local("archive/NATIVE66_ORIGINAL.zip",data)'],
  ['every item manifest','for item in sorted(items,key=member_order):'],
  ['member streamed hashing','piece=stream.read(65536)'],
  ['critical emission identity','need(emitted==p,"Emitted member pin differs")'],
  ['unknown results remain unknown','original_results=batch.get("results") if isinstance(batch,dict) else None'],
  ['batch existence conditional','"batch_present":batch is not None'],
  ['computed Git identity qualified','"git_blob_published":False'],
  ['summary computed identity qualified','"archive_git_blob_published":False'],
  ['original log calls zero','"original_job_log_requests":0'],
  ['no canonical adoption','"canonical_adoption":False'],
  ['UTF8 base64 file records','"base64":base64.b64encode(piece).decode("ascii")'],
  ['chunk sequence','for seq in range(count):'],
  ['chunk file join','"file_sha256":p["sha256"]'],
  ['complete record after summary','summary_pin=emit("RECOVERY_SUMMARY.json",serial(summary))'],
  ['failure counts truthful','"original_endpoint_requests":DOWNLOAD_CAPTURE["artifact_api_requests"]']
 ];
 for(const [name,needle] of required)ck(name,s.includes(needle));
 for(const text of ["subprocess","os.system(","download_job_log","/logs",'method="POST"','method="PUT"','method="PATCH"',"PARTIAL_PIN","BATCH_PIN","ARCHIVE_PIN","PRIORITY_STDOUT"])ck("absent "+text,!s.includes(text));
 const expectedConstants={REPO:"taco-jpg/p196-algorithm",RUN:52913307629,JOB:163815700704,HEAD:t.original_head,ARTIFACT:t.artifact_id,SIZE:t.artifact_bytes,DIGEST:t.artifact_sha256,CHUNK_BYTES:6144,MAX_LOG_BYTES:67108864,CONTROL:"research/checkpoints/494839-native66-recovery/ACTIVATE.json",WORKFLOW:".github/workflows/research-494839-native66-evidence-recovery.yml"};
 for(const [k,v] of Object.entries(expectedConstants))ck("literal "+k,s.includes(k+"="+JSON.stringify(v)));
 ck("metadata literal dictionary",s.includes("METADATA_PINS="+JSON.stringify(t.original_metadata)));
 ck("only GET repository request",s.includes('method="GET"'));
 ck("archive bounds inherited",s.includes("sum(x.file_size for x in items)<=536870912")&&s.includes("len(items)<=20000"));
 ck("critical payload bound",s.includes("<=33554432"));
 ck("log line and aggregate bounds",s.includes("size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES"));
 ck("safe member paths inherited",s.includes('not path.is_absolute()')&&s.includes('".." not in path.parts')&&s.includes('"Duplicate or noncanonical member path"'));
 ck("no encrypted or symlink member",s.includes('not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16)'));
 ck("archive saved before ZIP traversal",s.indexOf('archive_pin=save_local')<s.indexOf('reader=zipfile.ZipFile'));
 ck("failure and batch first",s.includes('PRIORITY_TOP=["CONTROLLER_FAILURE.json","BATCH_RECEIPT.json"]'));
 ck("source stdout and stderr next",s.includes('return (1,0 if PurePosixPath(name).name=="STDOUT.txt" else 1,name)'));
 ck("no required batch for preentry",!s.includes('need(batch is not None'));
 ck("no zero-entry verdict",!s.includes('"source_invocations":0')&&!s.includes('"zero_source_entry":True'));
 ck("read-only workflow permissions",w.includes("permissions:\n  contents: read\n  actions: read")&&!w.includes("contents: write"));
 ck("activation-only workflow path",w.includes("paths:\n      - research/checkpoints/494839-native66-recovery/ACTIVATE.json"));
 ck("one recovery attempt",w.includes("if: github.run_attempt == 1"));
 ck("no repository checkout",!w.includes("uses: actions/checkout"));
 ck("workflow script Git hash",w.includes('blob = "'+t.script.git_blob+'"'));
 ck("workflow script size",w.includes("assert len(data) == "+t.script.bytes));
 ck("workflow script SHA256",w.includes('assert hashlib.sha256(data).hexdigest() == "'+t.script.sha256+'"'));
 ck("workflow whole output including ZIP",w.includes("path: ${{ runner.temp }}/p196-native66-recovery"));
 ck("always artifact preservation",w.includes("if: always()")&&w.includes("uses: actions/upload-artifact@v4"));
 function bodies(raw){const matches=[...raw.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)[^\n]*\n/gm)];return Object.fromEntries(matches.map((m,i)=>{let end=i+1<matches.length?matches[i+1].index:raw.indexOf('if __name__==',m.index);if(end<0)end=raw.length;return [m[1],raw.slice(m.index,end).replace(/\n+$/,"")];}));}
 const oldBodies=bodies(c.inverse.components[0].before),newBodies=bodies(s);
 const unchanged=Object.keys(oldBodies).filter(n=>!["main","member_order"].includes(n));
 for(const name of unchanged)eq("inherited function "+name,H.textPin(newBodies[name]),H.textPin(oldBodies[name]));
 eq("added function names",Object.keys(newBodies).filter(n=>!(n in oldBodies)),["download"]);
 return {schema:"P196_NATIVE66_RECOVERY_AUTHOR_CHECKS_V1",scope:"Static exact text and original metadata comparisons only; no Python, YAML, artifact, original log, source or provider execution.",count:checks.length,failures:checks.filter(x=>!x.pass),checks,unchanged_functions:unchanged,changed_functions:["main","member_order"],added_functions:["download"],trailing_function_separator_qualification:"Function snapshots exclude trailing separator newlines only; the complete source inverse preserves every byte."};
}
