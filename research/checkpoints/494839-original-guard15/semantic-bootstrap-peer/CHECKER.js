function checkGuard15Bootstrap(I,H){
 const checks=[],add=(name,ok)=>checks.push({name,ok:!!ok}),pin=H.textPin,eq=H.equal;
 for(const [name,v] of Object.entries(I.documents))add("identity."+name,eq(pin(v.raw),v.pin));
 const old=I.documents.parent_workflow.raw,cur=I.documents.workflow.raw,inv=I.inverse,fr=I.freeze,iface=I.interface,tmpl=I.template;
 add("inverse.before_literal",inv.before===old);add("inverse.after_literal",inv.after===cur);
 add("inverse.before_pin",eq(inv.before_pin,pin(old)));add("inverse.after_pin",eq(inv.after_pin,pin(cur)));
 add("inverse.twelve_edits",inv.edits.length===12);
 let s=old;
 inv.edits.forEach((e,j)=>{add("forward.span."+j,s.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);s=s.slice(0,e.before_start_utf16)+e.after+s.slice(e.before_start_utf16+e.before.length);});
 add("forward.whole",s===cur);
 [...inv.edits].reverse().forEach((e,j)=>{add("reverse.span."+j,s.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);s=s.slice(0,e.after_start_utf16)+e.before+s.slice(e.after_start_utf16+e.after.length);});
 add("reverse.whole",s===old);
 add("inverse.nine_generation_paths",inv.edits.filter(e=>e.before==="original-guard14"&&e.after==="original-guard15").length===9);
 add("inverse.three_other_edits",inv.edits.filter(e=>e.before!=="original-guard14").length===3);
 const required=[
 "on:\n  push:\n    branches: [main]",
 "      - research/checkpoints/494839-original-guard15/ACTIVATE.json",
 "permissions:\n  contents: read\n  actions: read",
 "  cancel-in-progress: false","    if: github.run_attempt == 1","    runs-on: ubuntu-24.04","    timeout-minutes: 360",
 'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
 'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',
 'if nxt is not None: nxt.remove_header("Authorization")',
 '"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"]',
 'with opener.open(req,timeout=60) as response:','raw=response.read(maximum+1)','assert len(raw)<=maximum',
 'assert act["type"]=="file" and act["encoding"]=="base64"',
 'base64.b64decode("".join(act["content"].split()),validate=True)',
 'assert identity(activation_raw)["git_blob"]==act["sha"]','assert activation["controller"]==CONTROLLER_PIN',
 'assert doc["sha"]==CONTROLLER_PIN["git_blob"] and doc["encoding"]=="base64"','assert identity(raw)==CONTROLLER_PIN',
 '(root/"original-guard15-ACTIVATE.json").write_bytes(activation_raw)',
 '(root/"original-guard15-controller.py").write_bytes(raw)',
 'run: python3 "$RUNNER_TEMP/original-guard15-controller.py"',
 '        if: always()','uses: actions/upload-artifact@v4',
 '          name: p196-root494839-original-guard15-${{ github.run_id }}-${{ github.run_attempt }}',
 '          path: ${{ runner.temp }}/p196-original-guard15-${{ github.run_id }}/',
 '          if-no-files-found: error','          retention-days: 30'];
 required.forEach((v,j)=>add("workflow.required."+j,cur.includes(v)));
 add("workflow.no_checkout",!cur.includes("actions/checkout"));add("workflow.no_dispatch",!cur.includes("workflow_dispatch"));
 add("workflow.no_write_permission",!/\b(?:contents|actions): write\b/.test(cur));
 const readPin=raw=>JSON.parse(raw.match(/^\s*CONTROLLER_PIN=(\{[^\n]+\})$/m)[1]);
 add("author_controller_pin",eq(readPin(cur),I.documents.controller.pin));
 add("frozen_controller_pin",eq(readPin(I.documents.frozen_workflow.raw),I.documents.frozen_controller.pin));
 for(const k of ["controller","workflow","manifest","selection","authority"])add("template.interface."+k,eq(tmpl[k],iface[k]));
 for(const k of ["controller","workflow"])add("interface.current."+k,eq(iface[k],I.documents[k].pin));
 add("interface.inverse",eq(iface.workflow_inverse,I.documents.inverse.pin));
 add("interface.template",eq(iface.activation_template,I.documents.template.pin));
 add("template.disabled",tmpl.status==="DISABLED_TEMPLATE_NOT_ACTIVATED");add("template.no_retry",tmpl.automatic_retry_allowed===false);
 add("four_sources",iface.counts.new_guard_sources===4&&iface.source_order.length===4);
 add("forty_types",iface.counts.new_public_types===40);add("held_ten_types",iface.counts.quarantined_public_types===10);
 add("fifty_three_copies",iface.counts.restored_fresh_objects===53);
 add("activation_only_child",eq(iface.root_activation.child_changes_exactly,[iface.activation_path]));
 add("activation_path",cur.includes("      - "+iface.activation_path));
 add("workflow_path",iface.workflow_path===".github/workflows/research-494839-original-guard15-once.yml");
 add("freeze.five_fields",fr.changed_fields===5&&iface.root_freeze.exact_assignment_count===5);
 add("freeze.manifest",eq(fr.manifest_unchanged,iface.manifest));add("freeze.selection",eq(fr.selection_unchanged,iface.selection));
 add("freeze.no_source_change",fr.source_changes===0);add("freeze.not_activated",fr.activated===false);
 const a0=JSON.parse(fr.authority.before_text),a1=JSON.parse(fr.authority.after_text);
 add("freeze.authority_exact_two_fields",eq({...a0,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true},a1));
 add("freeze.authority_before_pin",eq(pin(fr.authority.before_text),iface.authority));
 add("freeze.authority_after_pin",eq(pin(fr.authority.after_text),I.documents.frozen_authority.pin));
 add("freeze.authority_literal",fr.authority.after_text===I.documents.frozen_authority.raw);
 for(const k of ["controller","workflow"]){
  const f=fr[k],before=I.documents[k].raw,after=I.documents["frozen_"+k].raw;
  add("freeze."+k+".before",f.before_text===before);add("freeze."+k+".after",f.after_text===after);
  add("freeze."+k+".before_pin",eq(pin(before),f.before));add("freeze."+k+".after_pin",eq(pin(after),f.after));
  add("freeze."+k+".count",f.replacements.length===(k==="controller"?2:1));
  let v=before;f.replacements.forEach((e,j)=>{add("freeze."+k+".unique_before."+j,v.split(e.before).length===2);v=v.replace(e.before,e.after);});
  add("freeze."+k+".forward",v===after);
  [...f.replacements].reverse().forEach((e,j)=>{add("freeze."+k+".unique_after."+j,v.split(e.after).length===2);v=v.replace(e.after,e.before);});
  add("freeze."+k+".reverse",v===before);
 }
 const ctrl=I.documents.frozen_controller.raw;
 [
 'WORKFLOW_PATH="'+iface.workflow_path+'"','CHECKPOINT_ROOT="'+iface.checkpoint_root+'"',
 'PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"',
 'AUTHORITY_PIN='+JSON.stringify(I.documents.frozen_authority.pin),'MANIFEST_PIN='+JSON.stringify(iface.manifest),
 'require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No workflow retry")',
 'require(activation==expected,"Exact Root activation fields")',
 '[p["sha"] for p in commit["parents"]]==[stage]',
 'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH',
 'files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw)',
 'run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1',
 'run["repository"]["full_name"]==REPO and run["path"]==WORKFLOW_PATH',
 '(Path(os.environ["RUNNER_TEMP"])/"original-guard15-ACTIVATE.json").read_bytes()',
 'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard15-"+os.environ["GITHUB_RUN_ID"])'
 ].forEach((v,j)=>add("controller.boundary."+j,ctrl.includes(v)));
 return {schema:"P196_GUARD15_BOUNDED_BOOTSTRAP_PEER_CHECKS_V1",comparison_count:checks.length,findings:checks.filter(c=>!c.ok),checks};
}
