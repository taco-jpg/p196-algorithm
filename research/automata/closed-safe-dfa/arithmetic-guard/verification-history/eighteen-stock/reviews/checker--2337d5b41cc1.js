function reviewGuard13Workflow(input,H){
 const rows=[];const ck=(id,ok)=>rows.push({id,pass:!!ok});
 const eq=(a,b)=>H.equal(a,b);const pin=H.textPin;
 const {inverse:i,rebind:r,iface:I,template:T,freeze:f,current}=input;
 ck("parent_whole_pin",eq(pin(i.before_text),i.before));ck("author_initial_whole_pin",eq(pin(i.after_text),i.after));
 let s=i.before_text;
 i.operations.forEach((o,k)=>{ck("forward_span_"+k,s.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);s=s.slice(0,o.before_start_utf16)+o.after+s.slice(o.before_start_utf16+o.before.length);});
 ck("forward_whole",s===i.after_text);
 s=i.after_text;[...i.operations].reverse().forEach((o,k)=>{ck("reverse_span_"+k,s.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);s=s.slice(0,o.after_start_utf16)+o.before+s.slice(o.after_start_utf16+o.after.length);});
 ck("reverse_whole",s===i.before_text);ck("exact_12_regions",i.operations.length===12);
 const w=r.metadata.find(x=>x.name==="workflow");
 ck("workflow_rebind_before",w.before_text===i.after_text);ck("workflow_rebind_after",w.after_text===current);
 ck("rebind_before_pin",eq(pin(w.before_text),w.before));ck("rebind_after_pin",eq(pin(w.after_text),w.after));
 const line=x=>x.match(/^          CONTROLLER_PIN=(.+)$/m)[1];
 ck("rebind_only_controller_pin",w.before_text.replace(line(w.before_text),line(w.after_text))===w.after_text);
 ck("interface_workflow",eq(I.workflow,pin(current)));ck("interface_controller",eq(JSON.parse(line(current)),I.controller));
 ck("template_controller",eq(T.controller,I.controller));ck("template_workflow",eq(T.workflow,I.workflow));ck("template_authority",eq(T.authority,I.authority));ck("template_manifest",eq(T.manifest,I.manifest));ck("template_selection",eq(T.selection,I.selection));
 ck("template_disabled",T.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION");ck("no_auto_retry",T.automatic_retry_allowed===false);
 ck("workflow_path",I.workflow_path===".github/workflows/research-494839-original-guard13-once.yml");ck("activation_path",I.activation_path==="research/checkpoints/494839-original-guard13/ACTIVATE.json");
 const fragments=[
 'branches: [main]','permissions:\n  contents: read\n  actions: read','cancel-in-progress: false','if: github.run_attempt == 1','timeout-minutes: 360',
 'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"','assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")','if nxt is not None: nxt.remove_header("Authorization")',
 'raw=response.read(maximum+1)','assert len(raw)<=maximum','timeout=60','validate=True','assert identity(activation_raw)["git_blob"]==act["sha"]',
 'assert activation["controller"]==CONTROLLER_PIN','assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"','assert identity(raw)==CONTROLLER_PIN',
 'root=pathlib.Path(os.environ["RUNNER_TEMP"])','if: always()','uses: actions/upload-artifact@v4','if-no-files-found: error','retention-days: 30'];
 fragments.forEach((x,k)=>{ck("bootstrap_boundary_"+k,current.includes(x));ck("parent_boundary_"+k,i.before_text.includes(x));});
 ck("no_checkout",!current.includes("actions/checkout"));ck("single_fixed_controller_process",(current.match(/run: python3 /g)||[]).length===1);
 ck("fixed_runtime_paths",current.includes('python3 "$RUNNER_TEMP/original-guard13-controller.py"')&&current.includes('path: ${{ runner.temp }}/p196-original-guard13-${{ github.run_id }}/'));
 ck("narrow_activation_diff",eq(I.root_activation.child_changes_exactly,[I.activation_path]));ck("root_requires_parent",I.root_activation.sole_parent==="EXACT_PREPARED_STAGE_COMMIT");
 for(const k of ["controller","authority","workflow"])for(const side of ["before","after"])ck("freeze_"+side+"_"+k+"_pin",eq(pin(f[side][k+"_text"]),f[side][k]));
 ck("freeze_current_workflow",f.before.workflow_text===current);ck("freeze_current_controller",eq(f.before.controller,I.controller));
 ck("freeze_current_authority",eq(f.before.authority,I.authority));ck("freeze_5_assignments",f.assignments.length===5);
 let fw=current,fc=f.before.controller_text,fa=JSON.parse(f.before.authority_text);
 f.assignments.forEach((o,k)=>{
  if(o.file==="authority"){ck("freeze_authority_old_"+k,eq(fa[o.path[0]],o.before));fa[o.path[0]]=o.after;}
  else {let z=o.file==="workflow"?fw:fc;ck("freeze_unique_"+k,z.split(o.before).length===2);z=z.replace(o.before,o.after);if(o.file==="workflow")fw=z;else fc=z;}
 });
 ck("freeze_workflow_exact",fw===f.after.workflow_text);ck("freeze_controller_exact",fc===f.after.controller_text);ck("freeze_authority_exact",eq(fa,JSON.parse(f.after.authority_text)));
 ck("frozen_bootstrap_controller",eq(JSON.parse(line(fw)),f.after.controller));ck("frozen_controller_authority",fc.includes('AUTHORITY_PIN='+JSON.stringify(f.after.authority)));
 ck("manifest_frozen_unchanged",eq(f.manifest,I.manifest));ck("selection_frozen_unchanged",eq(f.selection,I.selection));
 ck("workflow_no_execution",input.execution===false);
 return {schema:"P196_GUARD13_WORKFLOW_STATIC_PEER_CHECKS_V1",checks:rows,total:rows.length,failures:rows.filter(x=>!x.pass),execution:false};
}