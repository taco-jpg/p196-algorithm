function guard17Peer(x,H) {
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=H.equal, pin=H.textPin;
 const id=(text,p)=>{const q=pin(text);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 const constant=(s,n)=>JSON.parse(s.match(new RegExp("^\\s*"+n+"=(.+)$","m"))[1]);
 const w=x.workflow,c=x.controller,i=x.interface,a=x.authority,t=x.template,iv=x.inverse,f=x.freeze;
 for(const n of ["workflow","controller","parent","frozen_workflow","frozen_controller"])ck("whole identity "+n,id(x[n],x.pins[n]));
 for(const n of ["workflow","controller","authority"]){ck("interface identity "+n,eq(i.disabled_controls[n],x.pins[n]));ck("template identity "+n,eq(t[n],x.pins[n]));}
 ck("disabled template",t.status==="TEMPLATE_DISABLED_NO_ACTIVATION"&&t.automatic_retry_allowed===false);
 ck("template stage placeholder",t.stage_commit==="ROOT_REPLACE_WITH_EXACT_PREPARED_STAGE_COMMIT");
 ck("inverse before identity",id(iv.before_utf8,iv.before));
 ck("inverse after identity",id(iv.after_utf8,iv.after));
 ck("inverse current body",iv.after_utf8===w);
 const pc=constant(x.parent,"CONTROLLER_PIN"),bc=constant(iv.before_utf8,"CONTROLLER_PIN");
 ck("executed predecessor differs only by prior freeze pin",x.parent.replace(JSON.stringify(pc),JSON.stringify(bc))===iv.before_utf8);
 let v=iv.before_utf8;
 ck("twelve successor regions",iv.operations.length===12);
 for(const [k,e]of iv.operations.entries()){ck("forward region "+k,v.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);v=v.slice(0,e.before_start_utf16)+e.after+v.slice(e.before_start_utf16+e.before.length);}
 ck("full forward",v===w);
 for(const[k,e]of [...iv.operations].reverse().entries()){ck("reverse region "+k,v.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);v=v.slice(0,e.after_start_utf16)+e.before+v.slice(e.after_start_utf16+e.after.length);}
 ck("full reverse",v===iv.before_utf8);
 const norm=s=>s.replace(/^name:.*$/m,"name: DISPLAY").replace(/^          CONTROLLER_PIN=.+$/m,"          CONTROLLER_PIN=PIN").replace(/^      - name: Copy.*$/m,"      - name: COPY_DISPLAY").replace(/original-guard(?:16|17)/g,"original-guardGEN");
 ck("bootstrap whole inherited remainder",norm(w)===norm(iv.before_utf8));
 ck("workflow controller",eq(constant(w,"CONTROLLER_PIN"),x.pins.controller));
 ck("controller authority",eq(constant(c,"AUTHORITY_PIN"),x.pins.authority));
 ck("controller manifest",eq(constant(c,"MANIFEST_PIN"),i.manifest));
 ck("authority manifest",eq(a.manifest,i.manifest));
 ck("authority selection",eq(a.selection,i.selection));
 ck("template manifest",eq(t.manifest,i.manifest));
 ck("template selection",eq(t.selection,i.selection));
 ck("disabled authority",a.status==="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
 ck("disabled controller",c.includes('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"'));
 ck("task identity",a.task===i.task&&t.task===i.task&&c.includes('TASK="'+i.task+'"'));
 ck("activation path identity",a.activation_path===i.physical_paths.activation&&w.includes('ACTIVATION_PATH="'+a.activation_path+'"'));
 ck("workflow path identity",a.workflow_path===i.physical_paths.workflow&&c.includes('WORKFLOW_PATH="'+a.workflow_path+'"'));
 const fragments=[
 ["main push","branches: [main]"],
 ["activation-only path","paths:\n      - "+i.physical_paths.activation+"\npermissions:"],
 ["read-only permissions","permissions:\n  contents: read\n  actions: read\n"],
 ["concurrency","group: p196-root494839-original-guard17-original1"],
 ["no cancellation","cancel-in-progress: false"],
 ["first job attempt","if: github.run_attempt == 1"],
 ["runner","runs-on: ubuntu-24.04"],
 ["job timeout","timeout-minutes: 360"],
 ["repository",'assert os.environ["GITHUB_REPOSITORY"]==REPO'],
 ["push",'assert os.environ["GITHUB_EVENT_NAME"]=="push"'],
 ["main ref",'assert os.environ["GITHUB_REF"]=="refs/heads/main"'],
 ["first attempt",'assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"'],
 ["API origin",'"https://api.github.com/repos/"+REPO+"/"+path'],
 ["HTTPS redirects",'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")'],
 ["token stripped",'if nxt is not None: nxt.remove_header("Authorization")'],
 ["network timeout","opener.open(req,timeout=60)"],
 ["bounded read","response.read(maximum+1)"],
 ["size guard","assert len(raw)<=maximum"],
 ["activation commit",'get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)'],
 ["activation encoding",'assert act["type"]=="file" and act["encoding"]=="base64"'],
 ["activation decode",'base64.b64decode("".join(act["content"].split()),validate=True)'],
 ["activation identity",'assert identity(activation_raw)["git_blob"]==act["sha"]'],
 ["activation controller",'assert activation["controller"]==CONTROLLER_PIN'],
 ["immutable controller",'get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)'],
 ["controller encoding",'assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"'],
 ["controller decode",'base64.b64decode("".join(doc["content"].split()),validate=True)'],
 ["full controller identity","assert identity(raw)==CONTROLLER_PIN"],
 ["Git hash", 'hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\0"+raw).hexdigest()'],
 ["SHA and size",'"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()'],
 ["activation output",'(root/"original-guard17-ACTIVATE.json").write_bytes(activation_raw)'],
 ["controller output",'(root/"original-guard17-controller.py").write_bytes(raw)'],
 ["exact process",'run: python3 "$RUNNER_TEMP/original-guard17-controller.py"'],
 ["always evidence","if: always()"],
 ["upload version","uses: actions/upload-artifact@v4"],
 ["artifact run","name: p196-root494839-original-guard17-${{ github.run_id }}-${{ github.run_attempt }}"],
 ["artifact path","path: ${{ runner.temp }}/p196-original-guard17-${{ github.run_id }}/"],
 ["artifact failure","if-no-files-found: error"],
 ["retention","retention-days: 30"]
 ];
 for(const[n,s]of fragments)ck(n,w.includes(s));
 ck("no checkout or manual dispatch",!/actions\/checkout|workflow_dispatch|\bgit\s+(?:clone|push|checkout)\b/.test(w));
 ck("controller artifact root",c.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard17-"+os.environ["GITHUB_RUN_ID"])'));
 ck("display scope",w.includes("Copy59 qualified providers, compile four sources and audit61 new types")&&i.counts.restored_fresh_objects===59&&i.counts.new_guard_sources===4&&i.counts.new_public_types===61);
 ck("source audit and process count",i.counts.source_processes_max===4&&i.counts.new_guard_ordered_axioms===47);
 ck("no held or eval",i.counts.quarantined_imported_type_audits_max===0&&i.counts.bounded_computational_eval_commands===0);
 ck("inherited source limits",eq(i.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 const ag=c.match(/def activation_guard\([^]*?(?=\ndef )/)[0];
 const guards=[
 ["frozen gate",'require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE","Disabled preparation cannot enter")'],
 ["Root authorization",'a["execution_authorized"] is True'],
 ["exact dictionary",'require(activation==expected,"Exact Root activation fields")'],
 ["sole stage parent",'[p["sha"] for p in commit["parents"]]==[stage]'],
 ["sole activation file",'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH'],
 ["new activation blob",'files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw)'],
 ["run and attempt one",'run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1'],
 ["workflow path",'run["path"]==WORKFLOW_PATH'],
 ["stage files",'for path,pin in stage_files: check(content_at(path,stage),pin,"Prepared stage "+path)'],
 ["activation filename",'"original-guard17-ACTIVATE.json"']
 ];
 for(const[n,s]of guards)ck("controller boundary "+n,ag.includes(s));
 ck("five prescribed changes",f.assignments===5&&f.records.reduce((n,r)=>n+r.edits.length,0)===5);
 ck("freeze interface",eq(f.interface,x.pins.interface));
 for(const r of f.records){
  ck("freeze before identity "+r.component,id(r.before_text,r.before));
  ck("freeze after identity "+r.component,id(r.after_text,r.after));
  ck("freeze before pin "+r.component,eq(r.before,x.pins[r.component]));
  ck("freeze after pin "+r.component,eq(r.after,x.pins["frozen_"+r.component]));
  let s=r.before_text;
  for(const[k,e]of r.edits.entries()){ck("freeze unique before "+r.component+k,s.split(e.before).length===2);s=s.replace(e.before,e.after);}
  ck("freeze full forward "+r.component,s===r.after_text);
  for(const[k,e]of [...r.edits].reverse().entries()){ck("freeze unique after "+r.component+k,s.split(e.after).length===2);s=s.replace(e.after,e.before);}
  ck("freeze full reverse "+r.component,s===r.before_text);
 }
 ck("authority only status and flag",eq(x.frozen_authority,{...a,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true}));
 const expected=c.replace('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(x.pins.authority),"AUTHORITY_PIN="+JSON.stringify(x.pins.frozen_authority));
 ck("controller only status and authority",x.frozen_controller===expected);
 ck("workflow only controller pin",x.frozen_workflow===w.replace(JSON.stringify(x.pins.controller),JSON.stringify(x.pins.frozen_controller)));
 ck("frozen workflow/controller join",eq(constant(x.frozen_workflow,"CONTROLLER_PIN"),x.pins.frozen_controller));
 ck("frozen controller/authority join",eq(constant(x.frozen_controller,"AUTHORITY_PIN"),x.pins.frozen_authority));
 ck("frozen manifest unchanged",eq(constant(x.frozen_controller,"MANIFEST_PIN"),i.manifest)&&eq(x.frozen_authority.manifest,i.manifest)&&eq(f.manifest,i.manifest));
 ck("frozen selection unchanged",eq(x.frozen_authority.selection,i.selection)&&eq(f.selection,i.selection));
 ck("activation guard unchanged",x.frozen_controller.match(/def activation_guard\([^]*?(?=\ndef )/)[0]===ag);
 ck("no function or source freeze changes",f.changed_function_bodies===0&&f.changed_sources===0);
 return{schema:"P196_GUARD17_BOUNDED_WORKFLOW_BOOTSTRAP_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,scope:"Static bounded workflow/bootstrap plus exact five-field Root freeze. No controller, source, workflow, provider, native or original endpoint execution."};
}