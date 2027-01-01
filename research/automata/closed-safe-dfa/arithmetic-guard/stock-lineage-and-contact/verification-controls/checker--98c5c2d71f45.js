function checkGuard34Bootstrap(x,H){
const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),same=(a,b)=>eq(pin(a),pin(b));
const w=x.workflow.raw,p=x.parent.raw,i=x.inverse.data,a=x.interface.data,c=x.controller.raw,t=x.template.data,auth=x.authority.data;
ck("workflow exact identity",same(H.textPin(w),a.artifacts.workflow));
ck("controller exact identity",same(H.textPin(c),a.artifacts.controller));
ck("authority exact identity",same(H.textPin(x.authority.raw),a.artifacts.authority));
ck("template exact identity",same(H.textPin(x.template.raw),a.artifacts.template));
ck("executed parent identity",same(H.textPin(p),i.before));
ck("whole before",p===i.before_utf8);ck("whole after",w===i.after_utf8);
let s=p;
for(const[n,r]of i.regions.entries()){ck("forward region "+n,s.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);s=s.slice(0,r.start_utf16)+r.after+s.slice(r.start_utf16+r.before.length);}
ck("whole forward exact",s===w);
for(const[n,r]of i.regions.slice().reverse().entries()){ck("reverse region "+n,s.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);s=s.slice(0,r.start_utf16)+r.before+s.slice(r.start_utf16+r.after.length);}
ck("whole reverse exact",s===p);
const wp=JSON.parse(w.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]);
ck("workflow controller binding",same(wp,a.artifacts.controller));
const cp=JSON.parse(c.match(/^AUTHORITY_PIN=(\{[^\n]+\})/m)[1]);
ck("controller authority binding",same(cp,a.artifacts.authority));
for(const k of ["controller","authority","manifest","selection","workflow"])ck("template "+k,same(t[k],a.artifacts[k]));
ck("template inert",t.status==="DISABLED_TEMPLATE_NOT_ACTIVATION"&&t.stage_commit===null&&t.automatic_retry_allowed===false);
ck("authority disabled",auth.status==="DISABLED_REVIEW_REQUIRED"&&auth.execution_authorized===false);
ck("controller disabled",c.includes('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'));
ck("freeze exact five fields",a.root_freeze.permitted_fields.length===5);
ck("fixed19 target count",a.source_order.length===19&&a.counts.new_guard_sources===19);
ck("complete75 types",a.source_order.reduce((n,r)=>n+r.public_types,0)===75&&a.counts.new_public_types===75);
ck("exact60 audits",a.source_order.reduce((n,r)=>n+r.ordered_audits.length,0)===60&&a.counts.total_source_ordered_axioms===60);
ck("saved54 zero replay",a.counts.restored_qualified_objects===54&&a.counts.old_source_or_type_replays===0&&a.counts.new_external_archive_acquisitions===0);

const needles=[
"push:\n    branches: [main]","paths:\n      - research/checkpoints/494839-original-guard34/ACTIVATE.json",
"permissions:\n  contents: read\n  actions: read","cancel-in-progress: false","if: github.run_attempt == 1",
"runs-on: ubuntu-24.04",'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
'nxt.remove_header("Authorization")',"response.read(maximum+1)","assert len(raw)<=maximum",
'"?ref="+os.environ["GITHUB_SHA"]','base64.b64decode("".join(act["content"].split()),validate=True)',
'assert identity(activation_raw)["git_blob"]==act["sha"]','assert activation["controller"]==CONTROLLER_PIN',
'doc["sha"]==CONTROLLER_PIN["git_blob"]','assert identity(raw)==CONTROLLER_PIN',
'(root/"original-guard34-ACTIVATE.json").write_bytes(activation_raw)',
'(root/"original-guard34-controller.py").write_bytes(raw)',
'run: python3 "$RUNNER_TEMP/original-guard34-controller.py"',"if: always()","uses: actions/upload-artifact@v4",
'path: $'+'{{ runner.temp }}/p196-original-guard34-$'+'{{ github.run_id }}/',"if-no-files-found: error"
];
for(const[n,v]of needles.entries())ck("bootstrap/retention invariant "+n,w.includes(v));
ck("no stale live workflow path",!w.includes("guard33"));
const gate=c.slice(c.indexOf("def activation_guard("),c.indexOf("\ndef select_path("));
for(const[n,v]of [
'PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"',
'/"original-guard34-ACTIVATE.json"',
'a["execution_authorized"] is True',
'require(activation==expected',
'[p["sha"] for p in commit["parents"]]==[stage]',
'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH',
'files[0]["status"]=="added"',
'run["run_attempt"]==a["run_attempt"]==1',
'run["run_number"]==a["workflow_run_number"]==1',
'run["path"]==WORKFLOW_PATH',
'(CHECKPOINT_ROOT+"/CONTROLLER.py",self_pin)',
'check(content_at(path,stage),pin'
].entries())ck("activation identity invariant "+n,gate.includes(v));
ck("canonical uppercase path",a.primary_paths.controller==="research/checkpoints/494839-original-guard34/CONTROLLER.py");
ck("activation path exact",a.primary_paths.activation==="research/checkpoints/494839-original-guard34/ACTIVATE.json");
ck("gate precedes source work",c.includes("a=activation_guard();m=validate_inputs(a)"));
return {schema:"P196_GUARD34_BOUNDED_BOOTSTRAP_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks};
}

function checkGuard34Freeze(x,H){
const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass});
const canon=v=>JSON.stringify(v),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),same=(a,b)=>canon(pin(a))===canon(pin(b));
const f=x.freeze.data,a=x.api.data,iface=x.interface.data;
const expected=[
{file:"authority",path:["status"],before:"DISABLED_REVIEW_REQUIRED",after:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"},
{file:"authority",path:["execution_authorized"],before:false,after:true},
{file:"controller",constant:"PLAN_STATUS",before:"DISABLED_REVIEW_REQUIRED",after:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"},
{file:"controller",constant:"AUTHORITY_PIN",after:"EXACT_FROZEN_AUTHORITY_PIN"},
{file:"workflow",constant:"CONTROLLER_PIN",after:"EXACT_FROZEN_CONTROLLER_PIN"}];
ck("exact five permitted fields",canon(f.permitted_fields)===canon(expected));
ck("three frozen files",f.files.length===3);
ck("frozen inverse interface",same(f.interface,x.interface.pin));
ck("frozen inverse manifest",same(f.manifest,iface.artifacts.manifest));
ck("frozen inverse selection",same(f.selection,iface.artifacts.selection));
const edits={authority:[
['  "status": "DISABLED_REVIEW_REQUIRED"','  "status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],
['  "execution_authorized": false','  "execution_authorized": true']],
controller:[
['PLAN_STATUS="DISABLED_REVIEW_REQUIRED"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],
['AUTHORITY_PIN='+canon(pin(x.before.authority.pin)),'AUTHORITY_PIN='+canon(pin(x.after.authority.pin))]],
workflow:[['CONTROLLER_PIN='+canon(pin(x.before.controller.pin)),'CONTROLLER_PIN='+canon(pin(x.after.controller.pin))]]};
for(const name of ["authority","controller","workflow"]){
const rows=f.files.filter(r=>r.name===name);ck(name+" unique inverse file",rows.length===1);if(rows.length!==1)continue;
const r=rows[0],b=x.before[name],n=x.after[name];
ck(name+" complete before identity",same(H.textPin(b.raw),r.before));
ck(name+" complete after identity",same(H.textPin(n.raw),r.after));
ck(name+" complete before bytes",r.whole_before===b.raw);
ck(name+" complete after bytes",r.whole_after===n.raw);
ck(name+" exact allowed edits",canon(r.edits)===canon(edits[name]));
let text=b.raw;
for(const [j,e]of r.edits.entries()){ck(name+" forward unique "+j,text.split(e[0]).length===2);text=text.replace(e[0],e[1]);}
ck(name+" exact whole forward",text===n.raw);
for(const[j,e]of r.edits.slice().reverse().entries()){ck(name+" reverse unique "+j,text.split(e[1]).length===2);text=text.replace(e[1],e[0]);}
ck(name+" exact whole reverse",text===b.raw);
ck(name+" restored identity",same(H.textPin(text),r.inverse_restored));
ck(name+" current API pin",same(a.artifacts[name],n.pin));
ck(name+" historical API pin",same(a.disabled_author_controls[name],b.pin));
}
const bAuth=JSON.parse(x.before.authority.raw),nAuth=JSON.parse(x.after.authority.raw);
ck("frozen authority exact status",nAuth.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"&&nAuth.execution_authorized===true);
const restored={...nAuth,status:bAuth.status,execution_authorized:bAuth.execution_authorized};
ck("all other authority values literal",canon(restored)===canon(bAuth));
ck("manifest unchanged",same(a.artifacts.manifest,iface.artifacts.manifest));
ck("selection unchanged",same(a.artifacts.selection,iface.artifacts.selection));
ck("interface unchanged",same(a.interface,x.interface.pin));
ck("inert template unchanged",same(a.artifacts.template,x.template.pin));
ck("canonical counts unchanged",canon(a.counts)===canon(iface.counts));
ck("API exact whole freeze",same(a.root_freeze.complete,x.freeze.pin));
ck("API permitted fields",canon(a.root_freeze.prescribed_fields)===canon(expected));
const root=x.map.data.root,rows=x.map.data.files;
const path=(p,q)=>{const r=rows.filter(r=>r.path===p);ck("one placement "+p,r.length===1);ck("exact placement "+p,r.length===1&&same(r[0],q));};
path(root+"/CONTROLLER.py",x.after.controller.pin);
path(root+"/AUTHORITY.json",x.after.authority.pin);
path(".github/workflows/research-494839-original-guard34-once.yml",x.after.workflow.pin);
path(root+"/disabled/CONTROLLER.py",x.before.controller.pin);
path(root+"/disabled/AUTHORITY.json",x.before.authority.pin);
path(root+"/ACTIVATE.disabled.template.json",x.template.pin);
path(root+"/INTERFACE.json",x.interface.pin);
path(root+"/FULL_API.json",x.api.pin);
ck("no activation in author map",!rows.some(r=>r.path===root+"/ACTIVATE.json"));
ck("exact parent and current workflow lengths",x.before.workflow.raw.length===x.after.workflow.raw.length);
return {schema:"P196_GUARD34_BOUNDED_FREEZE_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}

function checkGuard34BootstrapReview(x,H){const bootstrap=checkGuard34Bootstrap(x.bootstrap,H),freeze=checkGuard34Freeze(x.freeze,H);return {schema:'P196_GUARD34_BOOTSTRAP_AND_FREEZE_PEER_CHECKS_V1',comparisons:bootstrap.comparisons+freeze.comparisons,findings:[...bootstrap.findings,...freeze.findings],bootstrap,freeze};}
