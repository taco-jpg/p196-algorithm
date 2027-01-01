function checkBootstrap33(D,H){
 const out=[],eq=(n,a,b)=>out.push({name:n,pass:JSON.stringify(a)===JSON.stringify(b)}),has=(n,s,x)=>out.push({name:n,pass:s.includes(x)});
 const v=D.inverse.data,x=D.interface.data,t=D.template.data,w=D.workflow.raw,c=D.controller.raw;
 for(const[n,r]of Object.entries(D))eq("whole identity "+n,H.textPin(r.raw),r.pin);
 eq("executed32 donor",v.before_utf8,D.parent.raw);eq("current workflow whole",v.after_utf8,w);
 let f=v.before_utf8;for(let j=0;j<v.regions.length;j++){const r=v.regions[j];eq("forward "+j,f.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}
 let b=v.after_utf8;for(let j=v.regions.length-1;j>=0;j--){const r=v.regions[j];eq("reverse "+j,b.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);b=b.slice(0,r.start_utf16)+r.before+b.slice(r.start_utf16+r.after.length);}
 eq("forward whole",f,w);eq("reverse whole",b,D.parent.raw);eq("twelve edits",v.regions.length,12);
 const cp=JSON.parse(w.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]);eq("workflow controller",cp,D.controller.pin);eq("interface controller",x.artifacts.controller,D.controller.pin);eq("interface workflow",x.artifacts.workflow,D.workflow.pin);eq("template controller",t.controller,D.controller.pin);eq("template workflow",t.workflow,D.workflow.pin);
 eq("template inert",t.status,"DISABLED_TEMPLATE_NOT_ACTIVATION");eq("template no stage",t.stage_commit,null);eq("no retry",t.automatic_retry_allowed,false);
 const root="research/checkpoints/494839-original-guard33";
 eq("uppercase canonical controller",x.primary_paths.controller,root+"/CONTROLLER.py");eq("activation path",x.primary_paths.activation,root+"/ACTIVATE.json");
 for(const z of ['branches: [main]',root+'/ACTIVATE.json','contents: read','actions: read','cancel-in-progress: false','if: github.run_attempt == 1','runs-on: ubuntu-24.04','if: always()','actions/upload-artifact@v4','if-no-files-found: error','nxt.remove_header("Authorization")','response.read(maximum+1)','assert identity(raw)==CONTROLLER_PIN','assert activation["controller"]==CONTROLLER_PIN','assert os.environ["GITHUB_EVENT_NAME"]=="push"','assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"'])has("inherited bootstrap "+z,w,z);
 for(const z of ['(root/"original-guard33-ACTIVATE.json").write_bytes(activation_raw)','(root/"original-guard33-controller.py").write_bytes(raw)','run: python3 "$RUNNER_TEMP/original-guard33-controller.py"','path: \${{ runner.temp }}/p196-original-guard33-\${{ github.run_id }}/'])has("current writer/reader "+z,w,z);
 for(const z of ['TASK="root494839-original-guard33"','PLAN_STATUS="DISABLED_REVIEW_REQUIRED"','"original-guard33-ACTIVATE.json").read_bytes()','OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard33-"+os.environ["GITHUB_RUN_ID"])'])has("controller path/status "+z,c,z);
 eq("counts54/14/63/49",[x.counts.restored_qualified_objects,x.counts.new_guard_sources,x.counts.new_public_types,x.counts.total_source_ordered_axioms],[54,14,63,49]);
 eq("five freeze fields",x.root_freeze.permitted_fields.length,5);
 return{schema:"P196_GUARD33_BOUNDED_BOOTSTRAP_CHECKS_V1",comparisons:out.length,findings:out.filter(z=>!z.pass),checks:out,execution:0};
}