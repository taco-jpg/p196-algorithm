function checkBootstrap31(X,H){
const out=[];const ok=(n,v)=>out.push({name:n,pass:!!v}),eq=H.equal;
const w=X.workflow,p=X.parent,c=X.controller,a=X.authority,i=X.interface,t=X.template,v=X.inverse;
const j=(raw,name)=>JSON.parse(new RegExp("^"+name+"=(\\{[^\\n]+\\})","m").exec(raw)[1]);
const f=(raw,name)=>{const start=raw.indexOf("def "+name+"("),end=raw.indexOf("\ndef ",start+1);return raw.slice(start,end<0?raw.length:end);};
ok("parent whole inverse",v.whole_before_utf8===p&&eq(H.textPin(p),v.before));
ok("current whole inverse",v.whole_after_utf8===w&&eq(H.textPin(w),v.after));
let expected=p.replaceAll("guard30","guard31").replace("with47 copied","with49 copied").replace("Copy47 saved","Copy49 saved").replace("audit82 types","audit89 types");
expected=expected.replace(/CONTROLLER_PIN=\{[^\n]+\}/,"CONTROLLER_PIN="+JSON.stringify(j(w,"          CONTROLLER_PIN")));
ok("complete inherited workflow except exact intended changes",expected===w);
ok("workflow exact controller identity",eq(j(w,"          CONTROLLER_PIN"),H.textPin(c)));
ok("controller exact authority identity",eq(j(c,"AUTHORITY_PIN"),H.textPin(X.authorityRaw)));
ok("controller exact manifest authority",eq(j(c,"MANIFEST_PIN"),a.manifest));
for(const [k,pin]of [["workflow",H.textPin(w)],["controller",H.textPin(c)],["authority",H.textPin(X.authorityRaw)]])ok("interface "+k,eq(i.artifacts[k],pin));
for(const k of ["controller","authority","manifest","selection","workflow"])ok("template exact "+k,eq(t[k],i.artifacts[k]));
ok("disabled authority correct schema",a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1"&&a.status==="DISABLED_REVIEW_REQUIRED"&&a.execution_authorized===false);
ok("disabled template inert",t.status==="DISABLED_TEMPLATE_NOT_ACTIVATION"&&t.stage_commit===null&&t.automatic_retry_allowed===false);
ok("controller disabled",c.includes('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'));
const paths=i.primary_paths;
ok("same current workflow path",paths.workflow===a.workflow_path&&c.includes('WORKFLOW_PATH="'+paths.workflow+'"'));
ok("same current activation path",paths.activation===a.activation_path&&w.includes('ACTIVATION_PATH="'+paths.activation+'"'));
ok("same current checkpoint",i.checkpoint_root===a.checkpoint_root&&c.includes('CHECKPOINT_ROOT="'+i.checkpoint_root+'"'));
ok("uppercase stage controller path",paths.controller===i.checkpoint_root+"/CONTROLLER.py"&&f(c,"activation_guard").includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));
ok("activation body literal parent with current temporary path",f(c,"activation_guard")===f(X.parentController,"activation_guard").replaceAll("guard30","guard31"));
const required=[
"branches: [main]","paths:\n      - research/checkpoints/494839-original-guard31/ACTIVATE.json",
"permissions:\n  contents: read\n  actions: read","group: p196-root494839-original-guard31-original1","cancel-in-progress: false",
"if: github.run_attempt == 1","runs-on: ubuntu-24.04","timeout-minutes: 360",
'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
'if nxt is not None: nxt.remove_header("Authorization")','raw=response.read(maximum+1)','assert len(raw)<=maximum',
'activation_raw=base64.b64decode("".join(act["content"].split()),validate=True)',
'assert identity(activation_raw)["git_blob"]==act["sha"]','assert activation["controller"]==CONTROLLER_PIN',
'doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)','assert identity(raw)==CONTROLLER_PIN',
'(root/"original-guard31-ACTIVATE.json").write_bytes(activation_raw)',
'(root/"original-guard31-controller.py").write_bytes(raw)',
'run: python3 "$RUNNER_TEMP/original-guard31-controller.py"',
"if: always()","uses: actions/upload-artifact@v4",
"path: ${{ runner.temp }}/p196-original-guard31-${{ github.run_id }}/","if-no-files-found: error","retention-days: 30"
];
for(const s of required)ok("literal bootstrap requirement "+s,w.includes(s));
ok("same temporary activation reader",c.includes('(Path(os.environ["RUNNER_TEMP"])/"original-guard31-ACTIVATE.json").read_bytes()'));
ok("same emitted artifact root",c.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard31-"+os.environ["GITHUB_RUN_ID"])'));
ok("no prior temporary writer/reader",!w.includes("original-guard30-controller")&&!c.includes('original-guard30-ACTIVATE.json'));
ok("current source/type display counts",i.counts.new_guard_sources===14&&i.counts.new_public_types===89&&i.counts.total_source_ordered_axioms===66&&i.counts.restored_qualified_objects===49);
ok("exact five permitted freeze fields",i.root_freeze.permitted_fields.length===5&&eq(i.root_freeze.permitted_fields.map(x=>[x.file,x.path??x.constant]),[["authority",["status"]],["authority",["execution_authorized"]],["controller","PLAN_STATUS"],["controller","AUTHORITY_PIN"],["workflow","CONTROLLER_PIN"]]));
return{schema:"P196_GUARD31_BOUNDED_BOOTSTRAP_CHECKS_V1",status:out.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,execution:{static_javascript_only:true,workflow:0,controller:0,source_provider_type:0,original_endpoints:0,refs:0}};
}
