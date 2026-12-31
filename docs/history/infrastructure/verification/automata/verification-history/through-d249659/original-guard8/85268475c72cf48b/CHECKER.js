function checkGuard8Workflow(I,H){
 const C=[];const ck=(topic,label,p)=>C.push({topic,label,pass:!!p});
 const old=I.parent,now=I.workflow,fin=I.frozen_workflow,inv=I.inverse,face=I.interface,fr=I.freeze;
 for(const [k,p]of Object.entries(I.pins))ck("identity",k,H.equal(H.textPin(I.raw[k]),p));
 ck("inverse","complete parent",inv.complete_before===old);
 ck("inverse","complete current",inv.complete_after===now);
 ck("inverse","parent pin",H.equal(inv.before,I.pins.parent));
 ck("inverse","current pin",H.equal(inv.after,I.pins.workflow));
 ck("inverse","twelve operations",inv.operations.length===12);
 let f=old;for(const o of inv.operations){ck("inverse","forward at "+o.at,f.slice(o.at,o.at+o.before.length)===o.before);f=f.slice(0,o.at)+o.after+f.slice(o.at+o.before.length);}
 ck("inverse","whole forward",f===now);
 let r=now;for(const o of inv.operations.slice().reverse()){ck("inverse","reverse at "+o.at,r.slice(o.at,o.at+o.after.length)===o.after);r=r.slice(0,o.at)+o.before+r.slice(o.at+o.after.length);}
 ck("inverse","whole reverse",r===old);
 const roles=Object.fromEntries(fr.subjects.map(s=>[s.role,s]));
 for(const [role,s]of Object.entries(roles)){
  ck("freeze",role+" before hash",H.equal(H.textPin(s.before.source_text),s.before.source));
  ck("freeze",role+" after hash",H.equal(H.textPin(s.after.source_text),s.after.source));
  ck("freeze",role+" interface before",H.equal(s.before.source,face.current[role]));
 }
 ck("freeze","same documented five fields",H.equal(fr.changes,face.freeze.order)&&fr.changes.length===5);
 ck("freeze","exact workflow after",roles.workflow.after.source_text===fin);
 ck("freeze","exact controller after",roles.controller.after.source_text===I.frozen_controller);
 ck("freeze","exact authority after",roles.authority.after.source_text===I.raw.authority);
 function rep(s,b,a,label){ck("freeze",label+" unique",s.split(b).length-1===1);return s.replace(b,a);}
 let ar=roles.authority.before.source_text;
 ar=rep(ar,'"status": "DISABLED_AWAITING_ROOT_FREEZE"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"',"authority status");
 ar=rep(ar,'"execution_authorized": false','"execution_authorized": true',"authority permission");
 ck("freeze","authority only two fields",ar===roles.authority.after.source_text);
 let cr=roles.controller.before.source_text;
 cr=rep(cr,'PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"',"controller status");
 cr=rep(cr,"AUTHORITY_PIN="+JSON.stringify(roles.authority.before.source),"AUTHORITY_PIN="+JSON.stringify(roles.authority.after.source),"controller authority");
 ck("freeze","controller only two assignments",cr===I.frozen_controller);
 let wr=rep(now,"CONTROLLER_PIN="+JSON.stringify(roles.controller.before.source),"CONTROLLER_PIN="+JSON.stringify(roles.controller.after.source),"workflow controller");
 ck("freeze","workflow only one assignment",wr===fin);
 ck("interface","workflow source",H.equal(face.current.workflow,I.pins.workflow));
 ck("interface","freeze linked interface",H.equal(fr.interface,I.pins.interface));
 ck("interface","repository",face.repository==="taco-jpg/p196-algorithm");
 ck("interface","task",face.task==="root494839-original-guard8");
 ck("interface","activation path",face.paths.activation==="research/checkpoints/494839-original-guard8/ACTIVATE.json");
 ck("interface","workflow path",face.paths.workflow===".github/workflows/research-494839-original-guard8-once.yml");
 ck("interface","counts7/46/75/23",face.counts.new_guard_sources===7&&face.counts.new_guard_ordered_axioms===46&&face.counts.new_public_types===75&&face.counts.restored_fresh_objects===23);
 ck("interface","unchanged1200/6GiB/j1",H.equal(face.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 const required=[
 ['main path trigger','paths:\n      - '+face.paths.activation],
 ['read permissions','permissions:\n  contents: read\n  actions: read'],
 ['concurrency','group: p196-root494839-original-guard8-original1\n  cancel-in-progress: false'],
 ['first attempt','if: github.run_attempt == 1'],
 ['fixed runner','runs-on: ubuntu-24.04'],
 ['repository env','assert os.environ["GITHUB_REPOSITORY"]==REPO'],
 ['push env','assert os.environ["GITHUB_EVENT_NAME"]=="push"'],
 ['main env','assert os.environ["GITHUB_REF"]=="refs/heads/main"'],
 ['attempt env','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"'],
 ['HTTPS redirects','if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")'],
 ['redirect token removal','if nxt is not None: nxt.remove_header("Authorization")'],
 ['bounded read','raw=response.read(maximum+1)'],
 ['read cap','assert len(raw)<=maximum'],
 ['timeout','opener.open(req,timeout=60)'],
 ['activation exact current head','act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)'],
 ['activation Git identity','assert identity(activation_raw)["git_blob"]==act["sha"]'],
 ['activation controller identity','assert activation["controller"]==CONTROLLER_PIN'],
 ['controller exact blob','doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)'],
 ['controller whole identity','assert identity(raw)==CONTROLLER_PIN'],
 ['base64 validation','base64.b64decode("".join(doc["content"].split()),validate=True)'],
 ['fixed activation local path','(root/"original-guard8-ACTIVATE.json").write_bytes(activation_raw)'],
 ['fixed controller local path','(root/"original-guard8-controller.py").write_bytes(raw)'],
 ['single controller invocation','run: python3 "$RUNNER_TEMP/original-guard8-controller.py"'],
 ['always preserve','if: always()\n        uses: actions/upload-artifact@v4'],
 ['artifact name','name: p196-root494839-original-guard8-${{ github.run_id }}-${{ github.run_attempt }}'],
 ['artifact fixed path','path: ${{ runner.temp }}/p196-original-guard8-${{ github.run_id }}/'],
 ['missing output fails','if-no-files-found: error'],
 ['retention30','retention-days: 30']
 ];
 for(const [label,part]of required)ck("workflow",label,fin.includes(part));
 ck("workflow","exact one controller invocation",(fin.match(/run: python3 "\$RUNNER_TEMP\/original-guard8-controller.py"/g)||[]).length===1);
 ck("workflow","only upload action",(fin.match(/^\s*uses: /gm)||[]).length===1&&!fin.includes("actions/checkout"));
 ck("workflow","bootstrap controller equals frozen object",H.equal(JSON.parse(fin.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]),I.pins.frozen_controller));
 const guards=[
 ['status frozen','PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],
 ['authority exact true','a["execution_authorized"] is True'],
 ['exact activation dictionary','require(activation==expected'],
 ['sole prepared parent','[p["sha"] for p in commit["parents"]]==[stage]'],
 ['one changed file','len(files)==1'],
 ['correct child path','files[0]["filename"]==ACTIVATION_PATH'],
 ['added only','files[0]["status"]=="added"'],
 ['child activation Git','files[0]["sha"]==blobsha(raw)'],
 ['run1','run["run_number"]==a["workflow_run_number"]==1'],
 ['attempt1','run["run_attempt"]==a["run_attempt"]==1'],
 ['exact workflow route','run["path"]==WORKFLOW_PATH'],
 ['stage exact leaf read','check(content_at(path,stage),pin,"Prepared stage "+path)']
 ];
 for(const [label,part]of guards)ck("activation boundary",label,I.activation_guard.includes(part));
 ck("output","controller OUT matches artifact",I.frozen_controller.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard8-"+os.environ["GITHUB_RUN_ID"])'));
 ck("output","same activation local path",I.activation_guard.includes('"original-guard8-ACTIVATE.json"'));
 ck("authority","same counts",H.equal(I.authority.counts,face.counts));
 ck("authority","same limits",H.equal(I.authority.limits,face.limits));
 ck("authority","same manifest and selection",H.equal(I.authority.manifest,face.current.manifest)&&H.equal(I.authority.selection,face.current.selection));
 return{schema:"P196_GUARD8_WORKFLOW_BOOTSTRAP_BOUNDARY_PEER_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass),source_or_control_execution:false};
}
