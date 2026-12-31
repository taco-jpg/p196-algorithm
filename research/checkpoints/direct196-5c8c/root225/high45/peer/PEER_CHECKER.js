function review(I,H){
 const rows=[],stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>stable(a)===stable(b), ck=(name,ok,detail)=>rows.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const A=JSON.parse(I.selected_author_inputs.body),F=A.files,P=JSON.parse(F.Plan.body),s=F.Controller.body,w=F.Workflow.body;
 const O=JSON.parse(I.initial_author_inputs.body),D=JSON.parse(F.Delta.body),OP=JSON.parse(F.DonorPlan.body);
 for(const [n,f]of Object.entries(F))ck("whole input identity: "+n,eq(H.pin(f.body),f.pin));
 for(const [n,f]of Object.entries(A.original_diagnostics))ck("whole original diagnostic: "+n,eq(H.pin(f.body),f.pin));
 for(const k of ["selected_author_inputs","initial_author_inputs","finding"])ck("peer input identity: "+k,eq(H.pin(I[k].body),I[k].pin));
 const C=n=>{let v=s.match(new RegExp("^"+n+"=(.+)$","m"))[1];return v.startsWith("json.loads(")?JSON.parse(JSON.parse(v.slice(11,-1))):JSON.parse(v);};
 const js=n=>JSON.parse(F[n].body),diag=n=>JSON.parse(A.original_diagnostics[n].body);
 const cfg=js("Config"),target=js("Target_target"),sp=js("SourcePlan"),m=js("Consumption"),c=js("Completion"),o=js("Outcome"),ob=diag("NATIVE_OBSERVATION.json");
 const source="45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e",module="P196.Direct196Overflow.BHighCarryShortBlock";
 ck("fixed original event",eq([C("RUN"),C("JOB"),C("HEAD"),C("ARTIFACT"),C("SIZE"),C("DIGEST"),C("SOURCE"),C("MODULE")],[52998579259,164098760170,"718a380d5eda663008b7d4b13bd90950d66a5103",18344195736,5332142,"6068a4e24760e724de883e4a1397977ffd4669ee392e84d2313a93c23546a5ac",source,module]));
 for(const [n,k]of [["PLAN_PIN",null],["ORIGINAL","original_artifact"],["WRITE_POLICY","write_policy"],["IO_POLICY","io_policy"],["LIMITS","limits"]])ck("declared exact contract: "+n,eq(C(n),k?P[k]:F.Plan.pin));
 ck("write policy literal donor",eq(P.write_policy,OP.write_policy));
 ck("IO policy literal donor",eq(P.io_policy,OP.io_policy));
 ck("only disclosed limit changes",eq({...P.limits,archive_entries:256},OP.limits)&&P.limits.archive_entries===384);
 ck("fixed artifact equals original outcome metadata",eq([P.original_artifact.artifact,P.original_artifact.archive_bytes,P.original_artifact.archive_sha256,P.original_artifact.head],[o.original_artifact.id,o.original_artifact.size_in_bytes,o.original_artifact.digest.slice(7),o.head]));
 ck("original success qualification",o.native_status==="PASS_LOCAL_ALL_FOUR_GATES"&&c.accepted===true&&c.actual_stages===4&&c.provider_executions===0);
 ck("complete report pin from three original receipts",eq(P.original.expected_report,c.result)&&eq(c.result,ob.report)&&eq(c.result,o.full_report));
 ck("object known anchor and unguessed SHA",eq(P.original.expected_object,{bytes:711704,git_blob:"09f1976fafd1f3c7ad1b03e920964363f3693efc",sha256:null})&&o.accepted_object.sha256===null);
 let fwd=F.DonorController.body;
 for(const [i,e]of D.controller.edits.entries()){
  let found=[],p=0;while((p=fwd.indexOf(e.from,p))!==-1){found.push(p);p+=e.from.length;}
  ck("indexed controller edit "+i,eq(found,e.from_offsets));
  for(const at of e.from_offsets.slice().sort((a,b)=>b-a))fwd=fwd.slice(0,at)+e.to+fwd.slice(at+e.from.length);
 }
 ck("entire controller forward identity",fwd===s&&eq(H.pin(fwd),D.controller.to));
 let rev=s;
 for(const e of D.controller.edits.slice().reverse())for(const at of e.to_offsets.slice().sort((a,b)=>b-a)){
  if(rev.slice(at,at+e.to.length)!==e.to)throw Error("Controller inverse mismatch");
  rev=rev.slice(0,at)+e.from+rev.slice(at+e.to.length);
 }
 ck("entire controller exact inverse",rev===F.DonorController.body);
 let wf=F.DonorWorkflow.body;const wr=[];
 for(const [from,to]of D.workflow.substitutions){let offsets=[],p=0;while((p=wf.indexOf(from,p))!==-1){offsets.push(p);p+=from.length;}wr.push({from,to,at:offsets.map((x,i)=>x+i*(to.length-from.length))});wf=wf.split(from).join(to);}
 ck("entire workflow forward identity",wf===w);
 for(const e of wr.reverse())for(const at of e.at.slice().reverse()){if(wf.slice(at,at+e.to.length)!==e.to)throw Error("Workflow inverse mismatch");wf=wf.slice(0,at)+e.from+wf.slice(at+e.to.length);}
 ck("entire workflow inverse",wf===F.DonorWorkflow.body);
 function funcs(x){const a=[...x.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*$/gm)],r={};for(let i=0;i<a.length;i++){let end=i+1<a.length?a[i+1].index:x.indexOf("\nif __name__",a[i].index);if(end<0)end=x.length;r[a[i][1]]=x.slice(a[i].index,end).trimEnd();}return r;}
 const df=funcs(F.DonorController.body),nf=funcs(s);
 const same=["need","serial","pin","NoRedirect","request","api","file_at","read_blob","download","save_local","member_pin","exact_pin","unique_suffix","bind_original","verified_original","publish_one","interrupted"];
 for(const n of same)ck("literal operative block: "+n,nf[n]===df[n]);
 ck("HIGH45-PUBLISH-BOUND-01 exact repair",O.files.Controller.body.replace("0<len(items)<=256","0<len(items)<=384")===s);
 ck("operative archive bound equals plan",nf.validate_members.includes("0<len(items)<=384")&&P.limits.archive_entries===384);
 ck("all other archive validation literal",nf.validate_members.replace("0<len(items)<=384","0<len(items)<=256")===df.validate_members);
 ck("repair plan unchanged",F.Plan.body===O.files.Plan.body);
 ck("repair workflow only selected source pin",O.files.Workflow.body.split(JSON.stringify(O.files.Controller.pin)).join(JSON.stringify(F.Controller.pin)).split(O.files.Controller.pin.git_blob).join(F.Controller.pin.git_blob)===w);

 const ss=P.selections,aux=P.auxiliary_verification,all=ss.concat(aux);
 ck("fourteen exact output roles",eq(ss.map(x=>x.role),["report","completion","source_consumption","ready","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit","accepted_object","work_object","original_preflight_process","copied_preflight_process","native_observation","native_process"]));
 ck("twelve distinct auxiliary roles",aux.length===12&&new Set(all.map(x=>x.role)).size===26);
 ck("unique canonical component suffixes",new Set(all.map(x=>x.unique_component_suffix)).size===26&&all.every(x=>x.unique_component_suffix.split("/").every(y=>y&&![".",".."].includes(y))&&!/[\\:\0]/.test(x.unique_component_suffix)));
 ck("controller and plan exact selectors",eq(C("SELECTORS"),ss.map(x=>[x.role,x.unique_component_suffix])));
 ck("controller and plan exact stages",eq(C("STAGE_LOGS"),P.stages));
 const expected={report:c.result,completion:F.Completion.pin,source_consumption:F.Consumption.pin,ready:m.ready,accepted_object:P.original.expected_object,work_object:P.original.expected_object,
 original_preflight_process:A.original_diagnostics["pure_original_preflight/PROCESS_RESULT.json"].pin,copied_preflight_process:A.original_diagnostics["pure_copied_provider_preflight/PROCESS_RESULT.json"].pin,
 native_observation:A.original_diagnostics["NATIVE_OBSERVATION.json"].pin,native_process:A.original_diagnostics["native_entry/PROCESS_RESULT.json"].pin,
 config:F.Config.pin,adapter:F.Adapter.pin,guard:F.Guard.pin,source:F.Target_source.pin,audit:F.Target_audit.pin,imported_axiom:F.Target_imported_axiom.pin,plan:F.SourcePlan.pin,target:F.Target_target.pin,
 preparation_observation:A.original_diagnostics["PREPARATION_OBSERVATION.json"].pin,native_dispatch:A.original_diagnostics["NATIVE_DISPATCH_ONCE.json"].pin,
 original_preflight_stderr:A.original_diagnostics["pure_original_preflight/STDERR.txt"].pin,copied_preflight_stderr:A.original_diagnostics["pure_copied_provider_preflight/STDERR.txt"].pin};
 for(const st of P.stages){const d=A.original_diagnostics["native_logs/"+st.label+".log"];expected["stage_"+st.kind]=d.pin;ck("stage exact original log: "+st.kind,eq(st.expected_log,d.pin));}
 for(const row of all)ck("role exact original identity: "+row.role,eq(row.expected,expected[row.role]));
 for(const role of ["source","audit","imported_axiom"])ck("target and config file join: "+role,eq(cfg.inputs[role].pin,expected[role])&&target[role+"_git_sha1"]===expected[role].git_blob&&eq(target[role+"_pin"],[expected[role].bytes,expected[role].sha256]));
 ck("queries and full type count",eq([target.source_queries.length,0,target.imported_axiom_queries.length,target.audit_queries.length],[1,0,2,1])&&target.literal_declarations===1&&eq(P.stages.map(x=>x.expected_queries),[1,0,2,1]));
 ck("four original copied provider modules",Object.keys(cfg.provider_basis.providers).length===4&&eq(Object.keys(cfg.provider_basis.providers).sort(),Object.keys(sp.providers).sort()));
 for(const [name,row]of Object.entries(cfg.provider_basis.providers))ck("whole provider pin pair: "+name,["source","object"].every(k=>["bytes","sha256","git_blob"].every(f=>row[k][f]===sp.providers[name][k][f])));
 ck("exact original context shape",eq(P.original_context,{provider_count:4,context_files:11,runtime_records:1497,marker_key:"copied_provider_ready",report_key:"copied_provider_context",ready_schema:"p196.root972.copied-provider-preparation.v1",ready_status:"PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED",ordered_native_events:[1,0,2,1]}));
 ck("source consumption exact controls",eq(m.ready,m.copied_provider_ready)&&eq(m.adapter,F.Adapter.pin)&&eq(m.config,F.Config.pin)&&eq(m.fresh_authority,F.Guard.pin)&&m.source===source&&m.module===module&&m.automatic_reentry_allowed===false);
 for(const [p,n]of [["pure_original_preflight",14],["pure_copied_provider_preflight",8]]){const r=diag(p+"/PROCESS_RESULT.json"),t=A.original_diagnostics[p+"/STDERR.txt"].body;ck("historical test receipt only: "+n,r.exit_code===0&&r.reaped===true&&r.processes_started===1&&!r.timed_out&&!r.interrupted_or_failed&&t.includes("Ran "+n+" tests in ")&&t.trimEnd().endsWith("OK"));}
 ck("native process original identity",eq(ob.process,diag("native_entry/PROCESS_RESULT.json"))&&ob.status==="PASS_NATIVE_RECEIPTS"&&ob.process.exit_code===0&&ob.process.reaped===true&&eq(ob.completion,F.Completion.pin)&&eq(ob.source_consumption,F.Consumption.pin));
 const dm=js("DonorManifest");
 ck("bounded entry rationale retains measured donor",dm.original_inventory.length===248&&P.archive_entry_bound_change.donor_actual_members===248&&P.archive_entry_bound_change.selected_bound===384&&P.archive_entry_bound_change.actual_high_member_count==="UNKNOWN_UNTIL_SINGLE_SELECTED_ARCHIVE_READ");
 const boot=JSON.parse(w.match(/EXPECTED=(\{[^\n]+\})/)[1]),act=js("ActivationTemplate"),stage=js("StageContract");
 ck("workflow complete bootstrap identity",eq(boot,F.Controller.pin)&&w.includes("run: python3 -B publish_original_blobs.py "+F.Controller.pin.git_blob));
 ck("workflow sole activation trigger",w.includes("paths:\n      - "+P.control.only_added_activation)&&w.includes("branches: [main]"));
 ck("workflow explicit permissions",w.includes("permissions:\n  contents: write\n  actions: read\n"));
 ck("workflow preserves failure outputs",w.includes("if: always()")&&w.includes("actions/upload-artifact@v4")&&w.includes("if-no-files-found: error")&&w.includes("cancel-in-progress: false"));
 ck("no native/test dispatch in workflow",!/\b(checkout|lean4checker|subprocess|pytest|unittest)\b/.test(w));
 ck("disabled exact activation template",act.status==="DISABLED_NOT_ACTIVATED"&&act.expected_parent===null&&act.independent_peer===null&&eq(act.script,F.Controller.pin)&&eq(act.plan,F.Plan.pin)&&eq(act.workflow,F.Workflow.pin)&&eq(act.write_policy,P.write_policy));
 ck("exact stage file tuple",stage.stage_files.length===3&&eq(stage.stage_files.map(x=>x.pin),[F.Controller.pin,F.Plan.pin,F.Workflow.pin])&&eq(stage.activation_template,F.ActivationTemplate.pin)&&stage.stage_files.every(x=>x.mode==="100644"));

 const snippets=[
 ["exact independent peer gate",'peer["status"]=="PASS_HOSTED45BBB6_BOUNDED_BLOB_PUBLICATION_REVIEW"','peer["failed"]==0 and peer["script"]==source','peer["plan"]==PLAN_PIN and peer["write_policy"]==WRITE_POLICY'],
 ["sole parent and only added activation",'[p["sha"] for p in head["parents"]]==[parent]','len(diff["files"])==1','diff["files"][0]["status"]=="added"','event["before"]==parent and event["after"]==trigger'],
 ["one acquisition and first attempt",'DOWNLOAD_CAPTURE["artifact_api_requests"]==1','"/actions/artifacts/"+str(ARTIFACT)+"/zip"','os.environ.get("GITHUB_RUN_ATTEMPT")=="1"','os.environ.get("GITHUB_RUN_NUMBER")=="1"'],
 ["both object copies verified",'bind_original(raw,recovered_object_pin,role+" pinned complete-report object bytes")','archived==work and raw("accepted_object")==raw("work_object")'],
 ["fixed finite queue and manifest last",'len(copies)==14 and 1<=len(queue)<=14','queue.append({"roles":["manifest"]','len(queue)<=15','PUBLISHED[-1]["roles"]==["manifest"]'],
 ["response and terminal bounds","MAX_LOG_BYTES=65536","size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES","response.read(65537)","len(response_raw)<=65536"],
 ["partial outcome preservation",'"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"','save_local("PUBLICATION_FAILURE.json"','"automatic_retry":False']
 ];
 for(const [name,...parts]of snippets)ck(name,parts.every(x=>s.includes(x)));
 ck("sole fixed POST endpoint",(s.match(/method="POST"/g)||[]).length===1&&s.includes('POST_URL="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"'));
 ck("no subprocess or dynamic execution",!/\bimport subprocess\b|\bos\.system\(|\bexec\(|\beval\(|\bos\.exec|\bos\.spawn/.test(s));
 ck("no job log endpoint",!s.includes('"/logs"')&&!s.includes("'/logs'"));
 ck("complete report verified before SHA authority",nf.object_pin_from_original_report.indexOf('bind_original(report_raw,original["expected_report"]')<nf.object_pin_from_original_report.indexOf('report=json.loads(report_raw)')&&nf.object_pin_from_original_report.includes('row["component_accepted"] is True'));
 ck("all archive verification precedes authorization",nf.main.indexOf("verified_original(original_raw,plan)")<nf.main.indexOf("PREWRITE_AUTHORIZED=True")&&nf.main.indexOf('save_local("PREWRITE_VERIFIED.json"')<nf.main.indexOf("PREWRITE_AUTHORIZED=True"));
 ck("POST attempt durable before request",nf.publish_one.indexOf("POST_ATTEMPTS.append(attempt)")<nf.publish_one.indexOf("with urllib.request.build_opener(NoRedirect).open(req")&&nf.publish_one.indexOf('save_local("publication/"+str(index).zfill(2)+".started.json"')<nf.publish_one.indexOf("POST_ATTEMPTS.append(attempt)"));
 ck("every POST full remote byte readback",nf.publish_one.includes("need(remote_raw==raw")&&nf.publish_one.indexOf("remote_raw=read_blob(expected)")<nf.publish_one.indexOf("PUBLISHED.append(verified)")&&!/\bwhile\b/.test(nf.publish_one));
 const result={schema:"p196.high45-publication-distinct-comparisons.v1",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,rows,
 scope:{python_calls:0,artifact_acquisitions:0,job_log_requests:0,native_calls:0,provider_calls:0,ref_actions:0,activation:0},
 qualification:"Executed JavaScript source/text/metadata comparisons. No publisher operation or original artifact acquisition was executed."};return result;
}

