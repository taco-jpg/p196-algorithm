function reviewGuard24Bootstrap(input,H){
const checks=[];const test=(id,condition)=>checks.push({id,pass:Boolean(condition)});
const eq=(id,a,b)=>test(id,H.equal(a,b));const has=(id,s,q)=>test(id,s.includes(q));
const pinOnly=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const block=(raw,name)=>{const m=new RegExp("^(?:def|class) "+name+"\\b","m").exec(raw);if(!m)throw Error("Missing "+name);const t=raw.slice(m.index),n=/\n(?=(?:def|class) |if __name__)/.exec(t);return(n?t.slice(0,n.index+1):t).replace(/\n+$/,"\n");};
const constant=(raw,name)=>{const m=new RegExp("^"+name+"=(.*)$","m").exec(raw);if(!m)throw Error("Missing constant "+name);return JSON.parse(m[1]);};
for(const [name,item] of Object.entries(input.texts))eq("text_identity:"+name,H.textPin(item.raw),item.pin);
const c=input.texts.controller.raw,p=input.texts.parent_controller.raw,w=input.texts.workflow.raw;
const iface=JSON.parse(input.texts.interface.raw),auth=JSON.parse(input.texts.authority.raw),m=JSON.parse(input.texts.manifest.raw);
const pm=JSON.parse(input.texts.parent_manifest.raw),cat=JSON.parse(input.texts.catalogue.raw),pc=JSON.parse(input.texts.parent_catalogue.raw);
const tpl=JSON.parse(input.texts.template.raw),adopt=JSON.parse(input.texts.original_adoption.raw),peer=JSON.parse(input.texts.source_peer.raw);
for(const kind of ["workflow","finalizer"]){
 const inv=JSON.parse(input.texts[kind+"_inverse"].raw);
 eq(kind+":offset_unit",inv.offset_unit,"UTF16_SEQUENTIAL_INTERMEDIATE");
 eq(kind+":old_text_identity",H.textPin(inv.previous.text),pinOnly(inv.previous));
 eq(kind+":new_text_identity",H.textPin(inv.current.text),pinOnly(inv.current));
 eq(kind+":selected_text",inv.current.text,input.texts[kind].raw);
 let f=inv.previous.text;inv.operations.forEach((o,i)=>{eq(kind+":forward_region:"+i,f.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);});
 eq(kind+":whole_forward",f,inv.current.text);
 let r=inv.current.text;[...inv.operations].reverse().forEach((o,i)=>{eq(kind+":reverse_region:"+i,r.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);});
 eq(kind+":whole_reverse",r,inv.previous.text);
 eq(kind+":operation_count",inv.operations.length,kind==="workflow"?12:5);
 if(kind==="workflow")eq(kind+":exact_executed_parent",inv.previous.text,input.texts.parent_workflow.raw);
 else eq(kind+":exact_executed_parent_body",inv.previous.text.replace(/\n+$/,"\n"),block(p,"finalize_prior_cloud_inventory"));
}


for(const name of iface.immutable_functions.literal_names)eq("literal_inherited_block:"+name,block(c,name),block(p,name));
eq("activation_guard_only_current_path",block(c,"activation_guard"),block(p,"activation_guard").replaceAll("guard23","guard24"));
eq("current_finalizer_literal",block(c,"finalize_prior_cloud_inventory"),input.texts.finalizer.raw.replace(/\n+$/,"\n"));
test("current_main_whole_component",c.endsWith(input.texts.main.raw));
const main=input.texts.main.raw,tail=main.slice(main.indexOf('if __name__=="__main__":'));
eq("exception_and_finally_tail_literal",tail,p.slice(p.indexOf('if __name__=="__main__":')));
const loop=s=>s.slice(s.indexOf("    for index,target"),s.indexOf("    dependency_calls="));
eq("fresh_source_type_loop_literal_except_origin",loop(main),loop(block(p,"main")).replaceAll("ORIGINAL_GUARD23_SOURCE_BUILD","ORIGINAL_GUARD24_SOURCE_BUILD"));
eq("disabled_controller_status",constant(c,"PLAN_STATUS"),"DISABLED_AWAITING_ROOT_FREEZE");
eq("disabled_authority_status",auth.status,"DISABLED_AWAITING_ROOT_FREEZE");eq("disabled_authority_execution",auth.execution_authorized,false);
for(const [name,field]of [["AUTHORITY_PIN","authority"],["MANIFEST_PIN","manifest"]])eq("controller_primary:"+field,constant(c,name),iface.primary[field]);
eq("workflow_exact_controller",JSON.parse(w.match(/^\s*CONTROLLER_PIN=(.*)$/m)[1]),iface.primary.controller);
for(const field of ["controller","authority","manifest","selection","workflow"])eq("inert_template:"+field,tpl[field],iface.primary[field]);
eq("inert_template_stage",tpl.stage_commit,null);eq("inert_template_retry",tpl.automatic_retry_allowed,false);eq("activation_file_not_authored",iface.paths.activation_file_authored,false);
eq("authority_manifest",auth.manifest,iface.primary.manifest);eq("authority_selection",auth.selection,iface.primary.selection);
eq("manifest_catalogue",m.saved_carrier_catalog,input.texts.catalogue.pin);eq("catalogue_descriptor",cat.prior_descriptor,m.prior_descriptor);
eq("manifest_interface_counts",m.counts,iface.counts);eq("authority_interface_counts",auth.counts,iface.counts);eq("five_root_freeze_fields",iface.root_freeze_fields.length,5);
for(const q of [
 "    branches: [main]","      - research/checkpoints/494839-original-guard24/ACTIVATE.json",
 "  contents: read\n  actions: read","  cancel-in-progress: false","    if: github.run_attempt == 1","    timeout-minutes: 360",
 'assert os.environ["GITHUB_REPOSITORY"]==REPO','assert os.environ["GITHUB_EVENT_NAME"]=="push"',
 'assert os.environ["GITHUB_REF"]=="refs/heads/main"','assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
 'nxt.remove_header("Authorization")','newurl.startswith("https://")',"assert len(raw)<=maximum",
 'assert identity(raw)==CONTROLLER_PIN','?ref="+os.environ["GITHUB_SHA"]',
 "      - name: Preserve complete original evidence\n        if: always()","        uses: actions/upload-artifact@v4",
 "          if-no-files-found: error","          retention-days: 30",
 "          path: $"+"{{ runner.temp }}/p196-original-guard24-$"+"{{ github.run_id }}/"
])has("bootstrap:"+q,w,q);
eq("one_controller_execution",(w.match(/run: python3 /g)||[]).length,1);
test("no_checkout_or_dispatch",!w.includes("actions/checkout")&&!w.includes("workflow_dispatch"));


eq("catalogue_count",cat.rows.length,38);eq("old_catalogue_count",pc.rows.length,37);
cat.rows.slice(0,37).forEach((r,i)=>eq("literal_saved37_catalogue_row:"+i,r,pc.rows[i]));
eq("unique_omission_paths",new Set(cat.rows.map(r=>r.retained_path)).size,38);
eq("unique_provider_modules",new Set(cat.rows.map(r=>r.module)).size,38);
for(const [i,r]of cat.rows.entries()){
 eq("catalogue_exact_payload_path:"+i,r.retained_path,"prior_object_carriers/"+r.module+(r.route==="BOUNDED_ZLIB_GIT"?".olean.zlib":".olean"));
 if(r.route==="RAW_GIT")eq("raw_payload_is_object:"+i,r.payload,r.object);
}
eq("catalogue_native_count",cat.rows.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,13);
eq("catalogue_external_count",cat.rows.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
eq("catalogue_raw_routes",cat.rows.filter(r=>r.route==="RAW_GIT").length,37);
eq("catalogue_zlib_routes",cat.rows.filter(r=>r.route==="BOUNDED_ZLIB_GIT").length,1);
eq("catalogue_object_bytes",cat.rows.reduce((n,r)=>n+r.object.bytes,0),29677440);
eq("catalogue_payload_bytes",cat.rows.reduce((n,r)=>n+r.payload.bytes,0),20377817);
const norm=cat.rows[37],normOld=adopt.normalize_original_object_now_saved;
eq("normalize_module",norm.module,"P196.CarrySwitchRunNormalize");
eq("normalize_source_original",norm.source.git_blob,normOld.source);eq("normalize_object_original",norm.object.git_blob,normOld.object);
eq("normalize_object_bytes",norm.object.bytes,488872);eq("normalize_saved_raw_route",norm.route,"RAW_GIT");
eq("normalize_no_carrier_descriptor",norm.carrier_descriptor,null);
const restore=block(c,"restore_saved38"),fin=input.texts.finalizer.raw,emit=block(c,"emit_cloud_files");
for(const q of [
 'PRIOR_CARRIER_ALLOWLIST={r["retained_path"]:r["payload"] for r in catalogue["rows"]}',
 'require(len(PRIOR_CARRIER_ALLOWLIST)==38',
 '(carriers/"CARRIER_CATALOG.json").write_bytes(catalogue_raw)',
 'for path,raw,pin in ((dest,obj,row["object"]),(OUT/route["retained_path"],payload,route["payload"])):',
 'path.chmod(0o444);check(path.read_bytes(),pin',
 'route["route"]=="RAW_GIT" and route["payload"]==norm["object"]',
 'save(OUT/"RESTORED_GUARD23_SUBSET.json"'
])has("omission_setup:"+q,restore,q);
test("saved_restorer_no_archive_or_process_calls",!/\b(?:download|subprocess|invoke_original_guard|import_type_audit|install_runtime)\s*[\.(]/.test(restore));
for(const q of [
 'check(raw,pin,"Exact artifact-retained prior carrier "+name)',
 'name not in EMITTED_CLOUD_FILES','OMITTED_PRIOR_CLOUD_FILES[name]=pin',
 'if name in PRIOR_CARRIER_ALLOWLIST:', 'compressed=zlib.compress(raw,9)'
])has("literal_emitter_contract:"+q,emit,q);
for(const q of [
 'name in PRIOR_CARRIER_ALLOWLIST and PRIOR_CARRIER_ALLOWLIST[name]==pin',
 'require(path.is_file(),"Omitted prior payload remains in the artifact")',
 'check(path.read_bytes(),pin,"Final retained prior payload")',
 'require("prior_object_carriers/CARRIER_CATALOG.json" in EMITTED_CLOUD_FILES',
 '"complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing',
 '"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"',
 '"new_source_type_object_payloads_omitted":0',
 '"new_external_archive_acquisitions":0,"first_carrier_objects":0',
 'shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")',
 'emit_cloud_files(evidence)'
])has("final_inventory:"+q,fin,q);
test("finalizer_has_no_copy1_branch",!fin.includes("first_copy")&&!fin.includes("COPY_ONLY_RUN_NORMALIZE"));
test("restoration_before_runtime_and_source_entry",main.indexOf("restore_saved38")<main.indexOf("install_runtime")&&main.indexOf("install_runtime")<main.indexOf("for index,target"));
has("all_evidence_folders_before_final_inventory",tail,'for folder in sorted(OUT.iterdir()):\n                if folder.is_dir(): emit_cloud_files(folder)\n            finalize_prior_cloud_inventory()');
has("failure_tracks_consumed_prefix",tail,'OUT.glob("source_*/SOURCE_CONSUMED.json")');
has("failure_tracks_confirmed_starts",tail,'OUT.glob("source_*/PROCESS_STARTED.json")');
has("failure_unentered_guard",tail,'if not (folder/"SOURCE_CONSUMED.json").exists() and not (folder/"UNINVOKED.json").exists():');


eq("selected_source_count",m.build_order.length,7);
eq("selected_source_bytes",m.build_order.reduce((n,r)=>n+r.source.bytes,0),97730);
eq("selected_source_audits",m.build_order.reduce((n,r)=>n+r.audits.length,0),37);
const types=Object.values(m.public_type_audits_by_module);
eq("selected_driver_count",types.length,7);eq("selected_type_count",types.reduce((n,r)=>n+r.public_type_count,0),88);
eq("selected_driver_bytes",types.reduce((n,r)=>n+r.source.bytes,0),32634);
eq("fresh_repair_source_peer",m.build_order[0].source,peer.subject.source);
eq("fresh_repair_driver_peer",types[0].source,peer.subject.driver);
for(let i=1;i<7;i++){
 for(const k of ["module","source","imports","role","audits"])eq("unchanged_uninvoked_subject:"+i+":"+k,m.build_order[i][k],pm.build_order[i][k]);
 eq("unchanged_uninvoked_driver:"+i,m.public_type_audits_by_module[m.build_order[i].module],pm.public_type_audits_by_module[pm.build_order[i].module]);
}
eq("limits_literal",m.limits,pm.limits);eq("runtime_literal",m.runtime,pm.runtime);
for(const k of ["new_external_archive_acquisitions","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests"])eq("authority_zero:"+k,auth[k],0);
eq("automatic_retry",auth.automatic_retry_allowed,false);eq("attempt",auth.run_attempt,1);eq("workflow_run_number",auth.workflow_run_number,1);
return{schema:"P196_GUARD24_BOUNDED_BOOTSTRAP_STATIC_CHECKS_V1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass),checks,scope:"Workflow/bootstrap, exact omission/failure-tail integration only; Root owns whole controller/restorer and source admission reviews.",subject_execution:0,original_endpoint_requests:0};
}
