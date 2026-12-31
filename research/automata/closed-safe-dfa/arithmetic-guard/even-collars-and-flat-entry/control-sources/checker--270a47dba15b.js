function wfPeer16(I,H){
 const checks=[],eq=(n,a,b)=>checks.push({name:n,pass:H.equal(a,b)}),ok=(n,v)=>eq(n,!!v,true);
 const pin=(n,s,p)=>{const q=H.textPin(s);for(const k of ["git_blob","bytes","sha256"])eq(n+"."+k,q[k],p[k]);};
 const v=I.inverse,x=I.interface,f=I.freeze,w=I.workflow,c=I.controller;
 pin("workflow",w,x.disabled_controls.workflow);pin("controller",c,x.disabled_controls.controller);pin("parent",I.parent,v.parent_workflow);pin("template",I.templateRaw,x.activation_template);
 eq("inverse.before",v.before,I.parent);eq("inverse.after",v.after,w);eq("inverse.count",v.operations.length,12);
 let a=I.parent;
 for(let i=0;i<v.operations.length;i++){const p=v.operations[i];eq("forward."+i,a.slice(p.before_start_utf16,p.before_start_utf16+p.before.length),p.before);a=a.slice(0,p.before_start_utf16)+p.after+a.slice(p.before_start_utf16+p.before.length);}
 eq("whole.forward",a,w);a=w;
 for(let i=v.operations.length-1;i>=0;i--){const p=v.operations[i];eq("reverse."+i,a.slice(p.after_start_utf16,p.after_start_utf16+p.after.length),p.after);a=a.slice(0,p.after_start_utf16)+p.before+a.slice(p.after_start_utf16+p.after.length);}
 eq("whole.reverse",a,I.parent);
 for(let i=0;i<9;i++){eq("generation.old."+i,v.operations[i].before,"original-guard15");eq("generation.new."+i,v.operations[i].after,"original-guard16");}
 eq("other_changes",v.operations.slice(9).map(t=>t.after),[
 "original guard16 with fifty-four copied providers and seven sources",
 "CONTROLLER_PIN="+JSON.stringify(x.disabled_controls.controller),
 "Copy54 qualified providers, compile seven sources and audit71 new types"]);
 for(const key of ["controller","authority","workflow","manifest","selection"])eq("template."+key,I.template[key],x.disabled_controls[key]||x[key]);
 eq("template.disabled",I.template.status,"TEMPLATE_DISABLED_NO_ACTIVATION");eq("template.no_retry",I.template.automatic_retry_allowed,false);
 for(const [key,n]of [["restored_fresh_objects",54],["new_guard_sources",7],["new_public_types",71],["new_guard_ordered_axioms",59],["quarantined_imported_type_audits_max",0]])eq("interface."+key,x.counts[key],n);
 const wfSnippets=[
 'branches: [main]','- research/checkpoints/494839-original-guard16/ACTIVATE.json',
 'contents: read\n  actions: read','cancel-in-progress: false','if: github.run_attempt == 1',
 'runs-on: ubuntu-24.04','timeout-minutes: 360',
 'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
 'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
 'if nxt is not None: nxt.remove_header("Authorization")','opener.open(req,timeout=60)',
 'raw=response.read(maximum+1)','assert len(raw)<=maximum',
 'act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)',
 'assert act["type"]=="file" and act["encoding"]=="base64"',
 'assert identity(activation_raw)["git_blob"]==act["sha"]',
 'assert activation["controller"]==CONTROLLER_PIN',
 'doc=get("git/blobs/"+CONTROLLER_PIN["git_blob"],1024*1024)',
 'assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"',
 'assert identity(raw)==CONTROLLER_PIN',
 '(root/"original-guard16-ACTIVATE.json").write_bytes(activation_raw)',
 '(root/"original-guard16-controller.py").write_bytes(raw)',
 'run: python3 "$RUNNER_TEMP/original-guard16-controller.py"',
 'if: always()\n        uses: actions/upload-artifact@v4',
 'name: p196-root494839-original-guard16-${{ github.run_id }}-${{ github.run_attempt }}',
 'path: ${{ runner.temp }}/p196-original-guard16-${{ github.run_id }}/',
 'if-no-files-found: error','retention-days: 30'];
 wfSnippets.forEach((s,i)=>ok("bootstrap."+i,w.includes(s)));
 for(const s of ["actions/checkout","workflow_dispatch","contents: write","actions: write"])ok("no."+s,!w.includes(s));
 const guards=['require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','a["execution_authorized"] is True',
 'require(activation==expected,"Exact Root activation fields")','[p["sha"] for p in commit["parents"]]==[stage]',
 'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH','files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw)',
 'run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1',
 'run["path"]==WORKFLOW_PATH','for path,pin in stage_files: check(content_at(path,stage),pin,"Prepared stage "+path)',
 '(Path(os.environ["RUNNER_TEMP"])/"original-guard16-ACTIVATE.json").read_bytes()',
 'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard16-"+os.environ["GITHUB_RUN_ID"])'];
 guards.forEach((s,i)=>ok("controller.boundary."+i,c.includes(s)));
 for(const key of ["authority","controller","workflow"]){
  const z=f[key],before=I[key+"Raw"]||I[key],after=I["frozen_"+key+"Raw"]||I["frozen_"+key];
  pin("freeze."+key+".before",before,z.before);pin("freeze."+key+".after",after,z.after);
  eq("freeze."+key+".before_literal",before,z.before_text);eq("freeze."+key+".after_literal",after,z.after_text);
  if(z.replacements){let p=before;for(const [i,r]of z.replacements.entries()){eq("freeze."+key+".unique."+i,p.split(r.before).length-1,1);p=p.replace(r.before,r.after);}eq("freeze."+key+".forward",p,after);
   p=after;for(const r of [...z.replacements].reverse())p=p.replace(r.after,r.before);eq("freeze."+key+".reverse",p,before);}
 }
 eq("freeze.field_count",f.changed_fields,5);eq("freeze.no_source_change",f.source_changes,0);eq("freeze.no_function_change",f.function_body_changes,0);
 const ba=JSON.parse(I.authorityRaw),aa=JSON.parse(I.frozen_authorityRaw),expected={...ba,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true};
 eq("freeze.authority.exact_two_fields",aa,expected);
 eq("freeze.authority.exact_text",I.frozen_authorityRaw,I.authorityRaw.replace('"status": "AUTHOR_DISABLED_PENDING_ROOT_FREEZE"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace('"execution_authorized": false','"execution_authorized": true'));
 eq("freeze.workflow.single_field",f.workflow.replacements.length,1);
 eq("freeze.controller.two_fields",f.controller.replacements.length,2);
 eq("freeze.workflow.controller_pin",JSON.parse(I.frozen_workflow.match(/^\s*CONTROLLER_PIN=(.+)$/m)[1]),f.controller.after);
 eq("freeze.controller.authority_pin",JSON.parse(I.frozen_controller.match(/^AUTHORITY_PIN=(.+)$/m)[1]),f.authority.after);
 eq("freeze.manifest_unchanged",f.manifest_unchanged,x.manifest);eq("freeze.selection_unchanged",f.selection_unchanged,x.selection);
 const failures=checks.filter(q=>!q.pass);
 return {schema:"P196_GUARD16_BOUNDED_WORKFLOW_PEER_CHECKS_V1",comparison_count:checks.length,finding_count:failures.length,checks,failures,execution:{workflow:0,controller:0,source:0,provider:0,original_endpoints:0,refs:0}};
}