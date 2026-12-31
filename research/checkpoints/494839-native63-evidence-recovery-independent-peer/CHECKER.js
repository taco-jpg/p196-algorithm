function review(input,H){
 const checks=[];const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const eq=(name,a,b)=>check(name,H.equal(a,b));
 const f=input.files;const s=f.script.whole_text,w=f.workflow.whole_text;
 const t=JSON.parse(f.template.whole_text),ot=JSON.parse(f.old_template.whole_text),p=JSON.parse(f.preparation.whole_text),d=JSON.parse(f.correction.whole_text);
 for(const[k,x]of Object.entries(f)){eq("Whole byte identity: "+k,H.textPin(x.whole_text),x.pin);}
 const constants={REPO:'"taco-jpg/p196-algorithm"',RUN:"52891594902",JOB:"163744663204",HEAD:'"9a688e3f0c48c6c99a6315e732ba2f65477ba661"',ARTIFACT:"18299661850",SIZE:"20636410",DIGEST:'"37a429335269b5cf035c7dee675550e51ad9dc1dbcd879ab3d6c2f9f39520878"',CONTROL:'"research/checkpoints/494839-native63-recovery/ACTIVATE.json"',WORKFLOW:'".github/workflows/research-494839-native63-evidence-recovery.yml"',OUT:'"research/checkpoints/494839-native63-original"'};
 for(const[k,v]of Object.entries(constants))check("Exact fixed "+k,s.split("\n").includes(k+"="+v));
 const values={original_run:52891594902,original_job:163744663204,original_head:"9a688e3f0c48c6c99a6315e732ba2f65477ba661",artifact_id:18299661850,artifact_bytes:20636410,artifact_sha256:"37a429335269b5cf035c7dee675550e51ad9dc1dbcd879ab3d6c2f9f39520878"};
 for(const[k,v]of Object.entries(values))eq("Disabled template original "+k,t[k],v);
 eq("Template current script",t.script,f.script.pin);eq("Template current workflow",t.workflow,f.workflow.pin);
 eq("Template disabled status",t.status,"DISABLED_PREPARATION_TEMPLATE");eq("Template unset parent",t.expected_parent,null);eq("Template unset independent peer",t.independent_peer,null);
 for(const k of ["source_invocations","provider_invocations","ref_updates_by_recovery"])eq("Template zero "+k,t[k],0);
 eq("Historical preparation source",p.source,f.old_script.pin);eq("Historical preparation workflow",p.workflow,f.old_workflow.pin);eq("Historical preparation template",p.template,f.old_template.pin);
 eq("Original outcomes remain unassessed",p.original_source_outcomes,"UNASSESSED_UNTIL_ORIGINAL_RECORDS_RECOVERED");
 eq("Retrieval attempts exactly two preserved failures",p.original_log_attempts.length,2);
 check("Both acquisition results are errors",p.original_log_attempts.every(x=>x.isError===true&&x.content[0].text.includes("Transport closed")));
 eq("Connector artifact identifier",p.connector_archive_download.artifact_id,values.artifact_id);
 eq("Correction before identity",d.before,f.old_script.pin);eq("Correction after identity",d.after,f.script.pin);eq("Exactly three measured reporting edits",d.edits.length,3);
 let cur=f.old_script.whole_text;
 for(let i=0;i<d.edits.length;i++){const e=d.edits[i];eq("Unique forward span "+i,cur.split(e.before).length-1,1);cur=cur.replace(e.before,e.after);}
 eq("Whole forward exact",cur,s);
 for(let i=d.edits.length-1;i>=0;i--){const e=d.edits[i];eq("Unique inverse span "+i,cur.split(e.after).length-1,1);cur=cur.replace(e.after,e.before);}
 eq("Whole reverse exact",cur,f.old_script.whole_text);
 eq("All helper code before main unchanged",s.slice(0,s.indexOf("def main():")),f.old_script.whole_text.slice(0,f.old_script.whole_text.indexOf("def main():")));
 let wf=f.old_workflow.whole_text;
 const wr=[
 [f.old_script.pin.git_blob,f.script.pin.git_blob,2],
 [String(f.old_script.pin.bytes),String(f.script.pin.bytes),1],
 [f.old_script.pin.sha256,f.script.pin.sha256,1]];
 for(const[a,b,n]of wr){eq("Workflow substitution count "+a,wf.split(a).length-1,n);wf=wf.split(a).join(b);}
 eq("Workflow only script identities changed",wf,w);
 const tExpected={...ot,script:f.script.pin,workflow:f.workflow.pin};eq("Template only source/workflow pins changed",t,tExpected);
 const required=[
 ["repository gate",'need(os.environ.get("GITHUB_REPOSITORY")==REPO'],
 ["attempt gate",'need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1"'],
 ["self bytes",'source=pin(Path(__file__).read_bytes())'],
 ["argv source identity",'source["git_blob"]==sys.argv[1]'],
 ["root authorization status",'control["status"]=="ROOT_AUTHORIZED_NATIVE63_EVIDENCE_RECOVERY"'],
 ["whole script control",'control["script"]==source'],
 ["exact run/job/head",'control["original_run"]==RUN and control["original_job"]==JOB and control["original_head"]==HEAD'],
 ["exact archive control",'control["artifact_id"]==ARTIFACT and control["artifact_bytes"]==SIZE and control["artifact_sha256"]==DIGEST'],
 ["sole activation parent",'[p["sha"] for p in head["parents"]]==[parent]'],
 ["activation-only path",'len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob'],
 ["whole workflow control",'pin(workflow_raw)==control["workflow"]'],
 ["original terminal and attempt",'run["head_sha"]==HEAD and run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="failure"'],
 ["selected original job",'len(selected)==1 and selected[0]["status"]=="completed"'],
 ["original archive metadata",'artifact["size_in_bytes"]==SIZE and not artifact["expired"] and artifact["digest"]=="sha256:"+DIGEST'],
 ["archive run owner",'artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD'],
 ["bounded download",'data=response.read(SIZE+1)'],
 ["exact archive hash",'len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST'],
 ["initial token redirect disabled",'urllib.request.build_opener(NoRedirect).open(req,timeout=120)'],
 ["signed url HTTPS",'parsed.scheme=="https" and bool(parsed.hostname)'],
 ["signed url no authorization header",'urllib.request.urlopen(urllib.request.Request(url),timeout=180)'],
 ["member count and bytes",'0<len(members)<=20000 and sum(x.file_size for x in members)<=536870912'],
 ["unsafe path checks",'name and "\\\\" not in name and not path.is_absolute() and ".." not in path.parts and "." not in path.parts'],
 ["canonical unique paths",'str(path)==name and name not in names'],
 ["encryption and symlink rejection",'not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16)'],
 ["in-memory ZIP reader",'reader=zipfile.ZipFile(io.BytesIO(data))'],
 ["every ordinary file read",'raw=reader.read(item)'],
 ["member uncompressed length",'len(raw)==item.file_size'],
 ["every ordinary file saved",'p=preserve("members/"+item.filename,raw)'],
 ["CRC retained",'records.append({"name":item.filename,**p,"zip_crc32":item.CRC})'],
 ["archive original bytes retained",'archive_pin=preserve("archive/NATIVE63_ORIGINAL.zip",data)'],
 ["metadata before members",'for name,raw in [("ORIGINAL_RUN.json",run_raw)'],
 ["batch uniqueness",'need(batch is None,"Multiple batch receipts")'],
 ["controller failure uniqueness",'need(failure is None,"Multiple controller failure records")'],
 ["physical consumption file count",'if basename=="SOURCE_CONSUMED.json": consumed.append(item.filename)'],
 ["results absent stays None",'original_results=batch.get("results") if isinstance(batch,dict) else None'],
 ["uninvoked absent stays None",'original_uninvoked=batch.get("uninvoked") if isinstance(batch,dict) else None'],
 ["status count absent stays None",'if isinstance(original_results,list) else None'],
 ["uninvoked count absent stays None",'uninvoked_count=len(original_uninvoked) if isinstance(original_uninvoked,list) else None'],
 ["batch presence recorded",'"batch_present":batch is not None'],
 ["no adoption claim",'"canonical_adoption":False'],
 ["no original run rerun claim",'"original_run_rerun":False'],
 ["byte custody qualification",'"qualification":"Exact original-byte preservation only; no new proof or theorem acceptance."'],
 ["manifest all ordinary records",'"summary":summary_pin,"members":records,"tree_entries":entries.copy(),"script":source'],
 ["published blob hash validated",'value["sha"]==p["git_blob"]'],
 ["detached parent from current read",'ref=api("/git/ref/heads/main")'],
 ["immutable tree create",'tree=api("/git/trees",{"base_tree":base_commit["tree"]["sha"],"tree":entries})'],
 ["immutable detached commit",'commit=api("/git/commits",{"message":"research: preserve original Native63 evidence without proof replay"'],
 ["no ref update claim",'"ref_updates":0'],
 ["no retry claim",'"automatic_retry":False']
 ];
 for(const[n,v]of required)check("Source "+n,s.includes(v));
 const forbids=[/\bsubprocess\b/,/\bPopen\b/,/os\.system\s*\(/,/\bexec(?:v|ve|vp|vpe)?\s*\(/,/\beval\s*\(/,/\bcompile\s*\(/,/\.extract(?:all)?\s*\(/,/\b(?:PATCH|DELETE|PUT)\b/,/api\("\/git\/refs?\/[^"]+",/];
 for(let i=0;i<forbids.length;i++)check("Forbidden effect absent "+i,!forbids[i].test(s));
 eq("Exactly one download call in main",(s.match(/^\s{4}data=download\(\)$/gm)||[]).length,1);
 eq("Exact POST endpoints",[...s.matchAll(/api\("(\/git\/(?:blobs|trees|commits))",\{/g)].map(x=>x[1]),["/git/blobs","/git/trees","/git/commits"]);
 eq("Archive bounded read at direct and signed responses",(s.match(/response\.read\(SIZE\+1\)/g)||[]).length,2);
 eq("Current batch presence both summaries",(s.match(/"batch_present":batch is not None/g)||[]).length,2);
 check("No old fabricated zero fallback",!s.includes('(batch or {}).get("uninvoked",[])'));
 const wrq=[
 "branches: [main]","research/checkpoints/494839-native63-recovery/ACTIVATE.json",
 "contents: write","actions: read","cancel-in-progress: false","if: github.run_attempt == 1","timeout-minutes: 25",
 "assert len(data) == "+f.script.pin.bytes,
 'assert hashlib.sha256(data).hexdigest() == "'+f.script.pin.sha256+'"',
 "with open('recover_original.py', 'xb') as output:",
 "run: python3 recover_original.py "+f.script.pin.git_blob
 ];
 for(const v of wrq)check("Workflow exact field "+v,w.includes(v));
 check("No checkout",!w.includes("actions/checkout"));check("No dispatch/manual rerun route",!w.includes("workflow_dispatch"));check("No source/build/provider steps",!/\b(lake|elan|lean|cmake|cargo|npm|pip)\b/i.test(w));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"P196_NATIVE63_RECOVERY_INDEPENDENT_CHECKS_V1",scope:"STATIC_TEXT_AND_JSON_ONLY",checks,count:checks.length,findings:failed,execution:{original_log_acquisitions:0,original_artifact_acquisitions:0,python_invocations:0,workflow_invocations:0,source_or_provider_invocations:0,ref_updates:0}};
}
