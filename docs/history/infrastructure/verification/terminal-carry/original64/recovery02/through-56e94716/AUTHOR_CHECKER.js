function checkRecovery02(input,H) {
 const checks=[]; const add=(name,value)=>checks.push({name,pass:!!value});
 const s=input.script,w=input.workflow,old=input.old_script,oldw=input.old_workflow;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const spec=input.template;
 add("script exact pin",eq(H.textPin(s),spec.script));
 add("workflow exact pin",eq(H.textPin(w),spec.workflow));
 for(const [name,a,b,ops] of [["script",old,s,input.script_operations],["workflow",oldw,w,input.workflow_operations]]) {
  let f=a;for(let i=0;i<ops.length;i++){const e=ops[i];add(name+" forward region "+i,f.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);f=f.slice(0,e.offset_utf16)+e.after+f.slice(e.offset_utf16+e.before.length);}
  add(name+" whole forward",f===b);let r=b;
  for(let i=ops.length-1;i>=0;i--){const e=ops[i];add(name+" reverse region "+i,r.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);r=r.slice(0,e.offset_utf16)+e.before+r.slice(e.offset_utf16+e.after.length);}
  add(name+" whole inverse",r===a);
 }
 const keep=["def need(value,message):\n    if not value: raise RuntimeError(message)","def serial(value):\n    return (json.dumps(value,ensure_ascii=False,indent=2)+\"\\n\").encode(\"utf-8\")","def pin(data):\n    return {\"git_blob\":hashlib.sha1(b\"blob \"+str(len(data)).encode()+b\"\\0\"+data).hexdigest(),\n            \"bytes\":len(data),\"sha256\":hashlib.sha256(data).hexdigest()}"];
 for(let i=0;i<keep.length;i++) add("retained exact byte utility "+i,s.includes(keep[i])&&old.includes(keep[i]));
 for(const [key,val] of Object.entries({RUN:52899638109,JOB:163771010839,HEAD:"de643e2ee28598ec1c566d301696a7cda7c55a25",ARTIFACT:18302819255,SIZE:31382091,DIGEST:"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"})) add("unchanged original "+key,s.includes(key+"="+JSON.stringify(val))&&old.includes(key+"="+JSON.stringify(val)));
 const required=[
 'source["git_blob"]==sys.argv[1]','control["script"]==source',
 '[p["sha"] for p in head["parents"]]==[parent]',
 'len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob',
 'pin(workflow_raw)==control["workflow"]','os.environ.get("GITHUB_RUN_ATTEMPT")=="1"',
 'os.environ.get("GITHUB_REPOSITORY")==REPO',
 'run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1',
 'selected[0]["run_id"]==RUN and selected[0]["head_sha"]==HEAD and selected[0]["run_attempt"]==1',
 'artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==SIZE',
 'artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD',
 'pin(raw)==expected','data=read_blob(ARCHIVE_PIN)',
 'len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST',
 'sum(x.file_size for x in items)<=536870912','len(items)<=20000',
 'not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16)',
 'canonical==name and name not in names','not path.is_absolute()',
 '".." not in path.parts and "." not in path.parts',
 'count==item.file_size','reader.open(item)','need(emitted==p',
 'batch is None and p==BATCH_PIN and raw is not None',
 'need(batch is not None','records.sort(key=lambda x:x["name"])',
 'sorted(items,key=member_order)','CHUNK_BYTES=6144','MAX_LOG_BYTES=67108864',
 'size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES',
 '"sequence":seq,"chunks":count','"offset":seq*CHUNK_BYTES',
 '"sha256":hashlib.sha256(piece).hexdigest()','base64.b64encode(piece).decode("ascii")',
 'log_record("FILE_BEGIN"','log_record("FILE_END"','log_record("COMPLETE"',
 'OUT.mkdir(parents=True,exist_ok=False)','target.open("xb")',
 'sum(item.file_size for item in members if is_critical(item.filename))<=33554432',
 'for item in sorted(items,key=member_order):','sum(x.file_size for x in items)',
 '"canonical_adoption":False','HTTP403 was observed during the prior Git upload; its cause is not established.'
 ];
 for(const t of required) add("source requirement "+t,s.includes(t));
 add("priority stdout exact order",s.includes('PRIORITY_STDOUT=["source_69/STDOUT.txt","source_2/STDOUT.txt","source_23/STDOUT.txt","source_42/STDOUT.txt","source_45/STDOUT.txt","source_47/STDOUT.txt","source_64/STDOUT.txt"]'));
 add("critical output precedes bulk metadata",s.indexOf('for item in sorted(items,key=member_order):')<s.indexOf('for name,raw in metadata_raw.items():'));
 for(const term of ['"/actions/','"/git/trees"','"/git/ref','def put(', 'def download(', 'def download_job_log(', '"POST"', '"PATCH"','subprocess','Popen(','os.system(','eval(','exec(']) add("absent source operation "+term,!s.includes(term));
 add("GET only request",s.includes('method="GET"')&&s.includes('build_opener(NoRedirect)'));
 add("no local archive extraction",!s.includes("extractall")&&!s.includes(".extract("));
 for(const item of ["SOURCE_CONSUMED.json","RECEIPT.json","STDOUT.txt","STDERR.txt","UNINVOKED.json","SOURCE.lean.txt","INSTALLED_SUPPLIER.json","BATCH_RECEIPT.json","CONTROLLER_FAILURE.json"])add("critical file "+item,s.includes('"'+item+'"'));
 add("whole manifest includes all archive entries",s.includes("items=reader.infolist()")&&s.includes('for item in sorted(items,key=member_order):')&&s.includes('"members":records'));
 add("immutable metadata pins",s.includes("METADATA_PINS="+JSON.stringify(spec.original_metadata)));
 add("immutable ZIP pin",s.includes("ARCHIVE_PIN="+JSON.stringify(spec.archive)));
 add("immutable partial pin",s.includes("PARTIAL_PIN="+JSON.stringify(spec.partial_recovery)));
 add("immutable batch pin",s.includes("BATCH_PIN="+JSON.stringify(spec.batch)));
 add("template disabled",spec.status==="DISABLED_PREPARATION_TEMPLATE"&&spec.expected_parent===null&&spec.independent_peer===null);
 add("template zero calls policy",eq(spec.io_policy,{git_writes:0,original_endpoint_requests:0,original_job_log_requests:0,compiler_calls:0,provider_calls:0,automatic_retry:false}));
 for(const t of ["contents: read","timeout-minutes: 25","if: github.run_attempt == 1","if: always()","uses: actions/upload-artifact@v4","path: \${{ runner.temp }}/p196-native64-recovery02","if-no-files-found: error","research/checkpoints/494839-native64-recovery02/ACTIVATE.json"])add("workflow requirement "+t,w.includes(t));
 for(const t of ["contents: write","actions: write","actions/checkout","git push","workflow_dispatch","pull_request"])add("absent workflow operation "+t,!w.includes(t));
 add("workflow uses exact script twice",w.split(spec.script.git_blob).length-1===2);
 add("workflow exact bytes and SHA",w.includes("assert len(data) == "+spec.script.bytes)&&w.includes(spec.script.sha256));
 add("observed metadata archive join",eq(input.partial.preserved_entries.find(x=>x.path==="archive/NATIVE64_ORIGINAL.zip"),{path:"archive/NATIVE64_ORIGINAL.zip",...spec.archive}));
 add("raw batch exact pin",eq(input.batch_pin,spec.batch));
 for(const [name,p] of Object.entries(spec.original_metadata)){
  const original=input.metadata[name];
  add("full immutable original pin "+name,eq(original.pin,p));
  const record=input.partial.preserved_entries.find(x=>x.path==="metadata/"+name);
  add("partial prior metadata join "+name,eq(record,{path:"metadata/"+name,...p}));
 }
 add("actual frozen original run identity",input.metadata["ORIGINAL_RUN.json"].data.id===52899638109&&input.metadata["ORIGINAL_RUN.json"].data.head_sha===spec.original_head);
 const jobs=input.metadata["ORIGINAL_JOBS.json"].data.jobs;
 add("actual frozen original job identity",jobs.length===1&&jobs[0].id===163771010839&&jobs[0].run_id===52899638109&&jobs[0].head_sha===spec.original_head&&jobs[0].conclusion==="failure");
 const art=input.metadata["ORIGINAL_ARTIFACT.json"].data;
 add("actual frozen artifact identity",art.id===18302819255&&art.size_in_bytes===spec.archive.bytes&&art.digest==="sha256:"+spec.archive.sha256);
 return {schema:"P196_NATIVE64_READ_ONLY_RECOVERY02_STATIC_CHECKS_V1",checks:checks.length,failed:checks.filter(x=>!x.pass),comparisons:checks,script_executions:0,workflow_invocations:0,archive_reads:0};
}