function checkWorkflow(b,H){
 const checks=[],c=(label,v)=>checks.push({label,pass:!!v}),eq=(label,x,y)=>c(label,H.equal(x,y));
 const w=b.workflow,p=b.parent,i=b.interface,iv=b.inverse,fz=b.freeze;
 const con=(s,n)=>JSON.parse(s.match(new RegExp("^\\s*"+n+"=(\\{[^\\n]+\\})","m"))[1]);
 eq("workflow complete identity",H.textPin(w),i.disabled_controls.workflow);
 eq("controller complete identity",H.textPin(b.controller),i.disabled_controls.controller);
 eq("interface workflow/controller pin",con(w,"CONTROLLER_PIN"),i.disabled_controls.controller);
 eq("executed parent identity",H.textPin(p),b.parentPin);
 eq("executed parent controller",con(p,"CONTROLLER_PIN"),b.priorController);
 eq("author disabled baseline identity",H.textPin(iv.original_full_source),iv.before);
 eq("author whole successor",iv.current_full_source,w);
 eq("author successor identity",H.textPin(iv.current_full_source),iv.after);
 const old=con(iv.original_full_source,"CONTROLLER_PIN");
 eq("disabled baseline differs from executed parent only by freeze pin",p.replace(JSON.stringify(con(p,"CONTROLLER_PIN")),JSON.stringify(old)),iv.original_full_source);
 c("single parent pin occurrence",p.split(JSON.stringify(con(p,"CONTROLLER_PIN"))).length===2);
 c("12 sequential author edits",iv.operations.length===12&&iv.coordinate_convention==="Sequential intermediate UTF-16 offsets.");
 let cur=iv.original_full_source;
 for(const [n,e]of iv.operations.entries()){
  c("author forward span "+n,cur.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);
  cur=cur.slice(0,e.before_start_utf16)+e.after+cur.slice(e.before_start_utf16+e.before.length);
  if(n<9)eq("generation path "+n,[e.before,e.after],["original-guard17","original-guard18"]);
 }
 eq("author whole forward",cur,w);
 for(const [n,e]of [...iv.operations].reverse().entries()){
  c("author reverse span "+n,cur.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);
  cur=cur.slice(0,e.after_start_utf16)+e.before+cur.slice(e.after_start_utf16+e.after.length);
 }
 eq("author whole reverse",cur,iv.original_full_source);
 eq("display description",[iv.operations[9].before,iv.operations[9].after],["original guard17 with fifty-nine copied providers and four sources","original guard18 with83 copied providers and five sources"]);
 eq("display counts",[iv.operations[10].before,iv.operations[10].after],["Copy59 qualified providers, compile four sources and audit61 new types","Copy83 qualified providers, compile five sources and audit65 new types"]);
 eq("controller pin author edit",[JSON.parse(iv.operations[11].before),JSON.parse(iv.operations[11].after)],[old,i.disabled_controls.controller]);
 const required=[
 "branches: [main]","paths:\n      - research/checkpoints/494839-original-guard18/ACTIVATE.json",
 "permissions:\n  contents: read\n  actions: read","group: p196-root494839-original-guard18-original1",
 "cancel-in-progress: false","if: github.run_attempt == 1","runs-on: ubuntu-24.04","timeout-minutes: 360",
 'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
 'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'if not newurl.startswith("https://")','nxt.remove_header("Authorization")',
 "opener.open(req,timeout=60)","raw=response.read(maximum+1)","assert len(raw)<=maximum",
 'get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)',
 'act["type"]=="file" and act["encoding"]=="base64"','validate=True',
 'identity(activation_raw)["git_blob"]==act["sha"]','activation["controller"]==CONTROLLER_PIN',
 'get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)','doc["sha"]==CONTROLLER_PIN["git_blob"]',
 'assert identity(raw)==CONTROLLER_PIN',
 '(root/"original-guard18-ACTIVATE.json").write_bytes(activation_raw)',
 '(root/"original-guard18-controller.py").write_bytes(raw)',
 'run: python3 "$RUNNER_TEMP/original-guard18-controller.py"',
 "if: always()","uses: actions/upload-artifact@v4",
 'name: p196-root494839-original-guard18-'+'$'+'{{ github.run_id }}-'+'$'+'{{ github.run_attempt }}',
 'path: '+'$'+'{{ runner.temp }}/p196-original-guard18-'+'$'+'{{ github.run_id }}/',
 "if-no-files-found: error","retention-days: 30"
 ];
 for(const x of required)c("workflow boundary "+x,w.includes(x));
 c("no alternate trigger or checkout",!/workflow_dispatch|pull_request|actions\/checkout/.test(w));
 c("only two bootstrap data GETs",(w.match(/=get\(/g)||[]).length===2);
 c("pinned controller within JSON limit",4*Math.ceil(i.disabled_controls.controller.bytes/3)+4096<1024*1024);
 for(const key of ["controller","authority","workflow"])eq("template "+key,b.template[key],i.disabled_controls[key]);
 for(const key of ["manifest","selection"])eq("template "+key,b.template[key],i[key]);
 c("disabled nonretry template",b.template.status==="TEMPLATE_DISABLED_NO_ACTIVATION"&&b.template.automatic_retry_allowed===false);
 eq("five-source type/audit display",[i.counts.new_guard_sources,i.counts.new_public_types,i.counts.new_guard_ordered_axioms],[5,65,47]);
 eq("provider count display",[i.counts.restored_fresh_objects,i.counts.root361_qualified_objects,i.counts.total_restored_qualified_objects],[62,21,83]);
 c("no held audit in18",i.counts.quarantined_original_objects===0&&i.counts.quarantined_imported_type_audits_max===0);

 eq("controller authority pin",con(b.controller,"AUTHORITY_PIN"),i.disabled_controls.authority);
 eq("controller manifest pin",con(b.controller,"MANIFEST_PIN"),i.manifest);
 c("initial controller disabled",b.controller.includes('PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"'));
 c("activation component exact",b.controller.includes(b.activationGuard));
 for(const x of [
 'PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','a["execution_authorized"] is True',
 'require(activation==expected','[p["sha"] for p in commit["parents"]]==[stage]',
 'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH',
 'files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw)',
 'run["run_attempt"]==a["run_attempt"]==1','run["run_number"]==a["workflow_run_number"]==1',
 'run["repository"]["full_name"]==REPO and run["path"]==WORKFLOW_PATH',
 'check(content_at(path,stage),pin,"Prepared stage "+path)','"compiler_invocations":0'
 ])c("activation boundary "+x,b.activationGuard.includes(x));
 c("controller output matches upload",b.controller.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard18-"+os.environ["GITHUB_RUN_ID"])'));
 eq("reviewed Copy21 helper",i.external_root361_copy.helper,b.copyPeer.helper);
 eq("reviewed Copy21 descriptor",i.external_root361_copy.descriptor,b.copyPeer.descriptor);
 eq("Copy21 peer linked",i.external_root361_copy.independent_peer,b.copyPeer.review);
 eq("Copy21 qualification linked",i.external_root361_copy.scope_qualification,b.copyPeer.qualification);
 eq("freeze interface",fz.interface,b.interfacePin);
 c("exact five assignments",fz.edits.length===5);
 const expected=[
  {component:"authority",before:'"status": "AUTHOR_DISABLED_PENDING_ROOT_FREEZE"',after:'"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'},
  {component:"authority",before:'"execution_authorized": false',after:'"execution_authorized": true'},
  {component:"controller",before:'PLAN_STATUS="AUTHOR_DISABLED_PENDING_ROOT_FREEZE"',after:'PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'},
  {component:"controller",before:"AUTHORITY_PIN="+JSON.stringify(i.disabled_controls.authority),after:"AUTHORITY_PIN="+JSON.stringify(b.frozenPins.authority)},
  {component:"workflow",before:"CONTROLLER_PIN="+JSON.stringify(i.disabled_controls.controller),after:"CONTROLLER_PIN="+JSON.stringify(b.frozenPins.controller)}
 ];
 const texts={};
 for(const component of ["authority","controller","workflow"]){
  eq("freeze before pin "+component,fz.before[component].pin,i.disabled_controls[component]);
  eq("freeze before full identity "+component,H.textPin(fz.before[component].full_text),fz.before[component].pin);
  eq("freeze after pin "+component,fz.after[component].pin,b.frozenPins[component]);
  eq("freeze after full identity "+component,H.textPin(fz.after[component].full_text),fz.after[component].pin);
  texts[component]=fz.before[component].full_text;
 }
 eq("disabled controller literal",texts.controller,b.controller);eq("disabled workflow literal",texts.workflow,w);
 for(const [n,e]of fz.edits.entries()){
  eq("prescribed freeze assignment "+n,{component:e.component,before:e.before,after:e.after},expected[n]);
  const t=texts[e.component];c("freeze forward span "+n,t.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);
  texts[e.component]=t.slice(0,e.offset_utf16)+e.after+t.slice(e.offset_utf16+e.before.length);
 }
 for(const component of ["authority","controller","workflow"])eq("freeze whole forward "+component,texts[component],fz.after[component].full_text);
 eq("current frozen workflow",texts.workflow,b.frozenWorkflow);eq("current frozen controller",texts.controller,b.frozenController);
 eq("current frozen authority",JSON.parse(texts.authority),b.frozenAuthority);
 for(const [n,e]of [...fz.edits].reverse().entries()){
  const t=texts[e.component];c("freeze reverse span "+n,t.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);
  texts[e.component]=t.slice(0,e.offset_utf16)+e.before+t.slice(e.offset_utf16+e.after.length);
 }
 for(const component of ["authority","controller","workflow"])eq("freeze whole reverse "+component,texts[component],fz.before[component].full_text);
 eq("frozen bootstrap controller",con(b.frozenWorkflow,"CONTROLLER_PIN"),b.frozenPins.controller);
 eq("frozen controller authority",con(b.frozenController,"AUTHORITY_PIN"),b.frozenPins.authority);
 c("frozen authority explicit",b.frozenAuthority.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"&&b.frozenAuthority.execution_authorized===true);
 eq("unchanged frozen manifest",b.frozenAuthority.manifest,i.manifest);
 eq("unchanged frozen selection",b.frozenAuthority.selection,i.selection);
 c("freeze claims no activation",fz.activation_performed===false);
 c("freeze no other mutation credit",fz.comparisons.function_body_changes===0&&fz.comparisons.source_changes===0&&fz.comparisons.manifest_changes===0&&fz.comparisons.selection_changes===0);
 return{schema:"P196_SEMANTIC_GUARD18_WORKFLOW_FREEZE_CHECKS_V1",comparisons:checks.length,open_findings:checks.filter(x=>!x.pass).length,checks,execution:{workflow:0,controller:0,helper:0,source:0,provider:0,original_endpoints:0,ref_mutations:0}};
}