function(F,O,Q,H,rawFunctions){
 const checks=[],c=(name,v)=>checks.push({name,pass:Boolean(v)}),eq=(n,a,b)=>c(n,JSON.stringify(a)===JSON.stringify(b)),J=p=>JSON.parse(F[p]),K=p=>JSON.parse(Q[p]),id=t=>H.id(t);
 const plan=J("target_plan.json"),prov=plan.providers[0],contract=J("root_authority/provider333_consumer_contract.json"),cat=J("provider_catalog.json"),selected=K("selected333_pairs.json"),im=J("provider_inputs/original640.json"),mf=J("controls_manifest.json"),M=J("MANIFEST.json"),B=J("BINDING.json");
 eq("provider.single_id",plan.providers.map(p=>p.id),["original640"]);eq("provider.contract_text",F["root_authority/provider333_consumer_contract.json"],Q["consumer_contract.json"]);
 for(const k of ["script","receipt_file","members_file","members_sha256_field","receipt_expected","zero_counters","runtime_archive"])eq("provider.contract."+k,prov[k],contract[k]);
 eq("provider.directory","research/checkpoints/ffba-left-tail-verified52/"+prov.packet_directory,contract.packet_directory);
 eq("provider.script_identity",id(Q[prov.script]),contract.script_identity);eq("provider.script_sha_plan",prov.script_sha256,contract.script_identity.sha256);
 eq("provider.spec_identity",id(Q[contract.specification]),contract.specification_identity);
 eq("provider.input_manifest_literal",F[prov.input_manifest_file],Q["INPUT_MANIFEST.json"]);eq("provider.input_manifest_sha",id(F[prov.input_manifest_file]).sha256,prov.input_manifest_sha256);
 eq("provider.manifest_count",im.files.length,26);eq("provider.manifest_unique",new Set(im.files.map(x=>x.path)).size,26);
 for(const r of im.files)eq("provider.sibling_identity."+r.path,id(Q[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 eq("provider.ast_inputs",im.python_asts,["copy_original640_selected333.py","historical_inventory_downloader.py"]);
 eq("provider.runtime_manifest_reference",mf.provider_input_manifests,[prov.input_manifest_file]);
 eq("catalog.provider_names",Object.keys(cat.providers),["original640"]);eq("catalog.selection_count",cat.selected_pairs,333);eq("catalog.union_count",cat.union_pairs,333);eq("catalog.provider_count",cat.providers.original640.length,333);
 eq("catalog.authority",cat.current_tuple_authority,667);eq("catalog.historical_authority",cat.historical_provider_authorities,{original640:667});eq("catalog.no_superset",cat.excluded_superset_modules,[]);
 for(let i=0;i<selected.length;i++)eq("catalog.exact_selected_row."+i,cat.providers.original640[i],selected[i]);
 eq("catalog.333_unique",new Set(selected.map(x=>x.module)).size,333);
 eq("catalog.proof_total",selected.reduce((n,x)=>n+x.source.bytes+x.object.bytes,0),251339271);
 eq("catalog.plan_pair_total",prov.bytes,251339271);eq("catalog.selected_output_total",prov.bytes+prov.runtime_archive.bytes,811755849);
 eq("catalog.opened_member_count",2*selected.length+1,667);eq("catalog.accepted614_present",selected.some(x=>x.ordinal===614),true);
 eq("runtime.historical_suffix",prov.runtime_archive.archive_suffix,"p196_native640_original639_copy321/runtime/P196_Completion36_Runtime_51818078399.zip");
 eq("runtime.archive_relative",prov.runtime_archive.relative,"runtime/P196_Completion36_Runtime_51818078399.zip");
 eq("runtime.bytes",prov.runtime_archive.bytes,560416578);eq("runtime.zip_hash",prov.runtime_archive.sha256,plan.runtime.zip_sha256);eq("runtime.transport_provider",plan.runtime.transport.provider_id,prov.id);
 eq("runtime.additional_downloads",plan.runtime.transport.additional_downloads,0);eq("runtime.transport_artifact",plan.runtime.transport.transport_artifact_id,17957729184);
 eq("runtime.transport_hash",plan.runtime.transport.transport_zip_sha256,prov.receipt_expected.actual_zip_sha256);
 eq("runtime.unobserved_member",prov.runtime_archive.full_archive_member,null);eq("runtime.unobserved_crc",prov.runtime_archive.crc32,null);eq("runtime.unobserved_archive_mode",prov.runtime_archive.archive_mode,null);
 c("provider.all_unobserved_member_fields",selected.every(x=>["source","object"].every(k=>x[k].full_archive_member===null&&x[k].crc32===null&&x[k].archive_mode===null)));
 eq("provider.nested_hashes",contract.pair_hashes_are_nested,true);eq("provider.no_flat_emitted_hashes",contract.flat_source_object_hashes_in_emitted_pair,false);
 const funcs=rawFunctions(F["run_new_targets.py"]),rfuncs=rawFunctions(F["restore_runtime36.py"]),pre=rawFunctions(F["validate_static.py"]),vp=funcs.verify_providers,rt=rfuncs.restore;
 const snippets={
  "typed_receipt":'type(receipt.get(key)) is type(expected) and receipt[key] == expected',
  "typed_zero":'type(receipt.get(key)) is int and receipt[key] == 0',
  "same_job":'receipt["new_job"] == job',
  "manifest_digest":'receipt[provider["members_sha256_field"]]',
  "nested_member":'for kind in ("source", "object"):',
  "typed_nested_identity":'type(actual.get(key)) is type(pin[key]) and actual[key] == pin[key]',
  "prefix_identity":'member[:-len(suffix)] == receipt["first_observed_archive_prefix"]',
  "crc_status":'actual["crc32_status"] == "FIRST_OBSERVED_IN_EXACT_ZIP"',
  "crc_integer":'type(actual["crc32"]) is int and 0 <= actual["crc32"] < 2**32',
  "exact_inventory":'actual_paths == expected_paths and total == provider["bytes"]',
  "runtime_prefix":'member[:-len(suffix)] == receipt["first_observed_archive_prefix"]',
  "runtime_crc":'type(runtime["crc32"]) is int and 0 <= runtime["crc32"] < 2**32'
 };
 for(const[n,s]of Object.entries(snippets))c("consumer.interface."+n,vp.includes(s));
 for(const[n,s]of Object.entries({"typed_receipt":'type(copy_receipt.get(key)) is type(expected)',"same_job":'copy_receipt["new_job"] == rec["new_job"]',"attempt1":'rec["new_job"]["GITHUB_RUN_ATTEMPT"] == "1"',"zero":'type(copy_receipt.get(key)) is int and copy_receipt[key] == 0',"runtime_crc":'type(observed["crc32"]) is int and 0 <= observed["crc32"] < 2**32',"post_receipt":'sha(copy_receipt_path) == rec["provider_receipt_sha256"]'}))c("runtime.interface."+n,rt.includes(s));
 c("preflight.current_provider",pre.main.includes('The exact original640 selected333 provider is required'));
 c("preflight.full_control_manifest",pre.main.includes('for row in manifest["files"]:'));c("preflight.full_provider_manifest",pre.main.includes('for row in copy_manifest["files"]:'));
 const inv=J("inherited_workflow_inventory.json"),oldInv=JSON.parse(O["inherited_workflow_inventory.json"]),obs=J("root_authority/base_workflow_contents_response.json"),bc=J("root_authority/base_commit_response.json"),ba=J("root_authority/base_metadata_authentication.json");
 eq("base.commit",bc.sha,"44556d6e47bb19d09c5fc9342bb044609b1ead0c");eq("base.tree",bc.tree.sha,"e4aac75f51a0a76e79f105b176f6763295e75ec4");eq("base.inventory_commit",inv.base_commit,bc.sha);eq("base.inventory_tree",inv.base_tree_root_reported,bc.tree.sha);
 eq("base.plan_commit",plan.base_authority.commit,bc.sha);eq("base.plan_tree",plan.base_authority.tree,bc.tree.sha);eq("base.inventory_sha",id(F["inherited_workflow_inventory.json"]).sha256,plan.base_authority.inventory_sha256);
 eq("base.actual71",obs.length,71);eq("base.inventory71",inv.files.length,71);eq("base.observed_count",inv.observed_count,71);eq("base.unique71",new Set(obs.map(x=>x.path)).size,71);
 const cmp=x=>({path:x.path,git_blob:x.git_blob??x.sha,bytes:x.bytes??x.size,type:x.type});
 for(let i=0;i<71;i++){eq("base.observed_inventory."+i,cmp(obs[i]),cmp(inv.files[i]));eq("base.literal_previous."+i,cmp(inv.files[i]),cmp(oldInv.files[i]));c("base.response_ref."+i,obs[i].url.endsWith("?ref="+bc.sha));}
 c("base.no640_workflow",!inv.files.some(x=>/640/.test(x.path)));c("base.no641_workflow",!inv.files.some(x=>/641/.test(x.path)));
 eq("base.proposed72",inv.files.length+1,72);eq("base.plan71",plan.base_authority.inherited_workflow_count,71);eq("base.auth71",ba.inherited_workflows,71);eq("base.auth72",ba.prospective_workflows,72);
 const wf=F["workflow.template.yml.txt"],oldwf=O["workflow.template.yml.txt"],branch="ci/ffba-six-zero-leading-repair641-20261223";
 eq("workflow.plan_branch",plan.activation_branch,branch);eq("workflow.steps",Array.from(wf.matchAll(/^      - name:/gm)).length,6);
 eq("workflow.branch_selector",/^      - (ci\/[^\n]+)$/m.exec(wf)[1],branch);
 c("workflow.repository_and_attempt",wf.includes("github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/"+branch+"' && github.run_attempt == 1"));
 c("workflow.readonly_permissions",wf.includes("permissions:\n  contents: read\n  actions: read\n"));
 c("workflow.no_cancellation",wf.includes("  cancel-in-progress: false"));c("workflow.trigger_commit",wf.includes("ref: \${{ github.sha }}"));c("workflow.no_persisted_credentials",wf.includes("persist-credentials: false"));
 const actions=J("action_pins.json");c("workflow.checkout_pin",wf.includes("uses: actions/checkout@"+actions.checkout.object.sha));c("workflow.upload_pin",wf.includes("uses: actions/upload-artifact@"+actions.upload_artifact.object.sha));
 eq("workflow.all_time_limits_literal",wf.split("\n").filter(x=>/timeout-minutes:/.test(x)),oldwf.split("\n").filter(x=>/timeout-minutes:/.test(x)));
 eq("workflow.four_python_commands",Array.from(wf.matchAll(/python3 -I /g)).length,4);
 eq("workflow.one_provider_command",Array.from(wf.matchAll(/copy_original640_selected333\.py/g)).length,1);
 eq("workflow.one_token_scope",Array.from(wf.matchAll(/P196_GITHUB_TOKEN:/g)).length,1);
 c("workflow.partial_evidence_always",wf.includes("        if: always()"));c("workflow.upload_compression_zero",wf.includes("compression-level: 0"));c("workflow.upload_retention90",wf.includes("retention-days: 90"));
 const ex=wf.split("\n").filter(x=>x.trim().startsWith("!"));eq("workflow.one_upload_exclusion",ex.length,1);
 const expectedEx=plan.paths.provider_work_children.original640+"/"+contract.downloaded_enclosing_zip_relative;
 eq("workflow.exact_upload_exclusion",ex[0].trim(),"!\${{ runner.temp }}/"+expectedEx);eq("workflow.plan_exclusion",plan.upload_only_exclusions,[expectedEx]);eq("workflow.manifest_exclusion",mf.upload_only_exclusions,[expectedEx]);
 for(const [n,child] of Object.entries({preflight:plan.paths.preflight_work_child,provider:plan.paths.provider_work_children.original640,runtime:plan.paths.runtime_work_child,new_targets:plan.paths.new_target_work_child})){c("workflow.command_path."+n,wf.includes('"$RUNNER_TEMP/'+child+'"'));c("workflow.upload_path."+n,wf.includes("\${{ runner.temp }}/"+child));}
 c("workflow.sparse_control_dir",wf.includes("research/checkpoints/ffba-left-tail-verified52/native641-six-zero-leading-runtime-controls-20261223"));c("workflow.sparse_provider_dir",wf.includes(contract.packet_directory));
 eq("whole_manifest.file_count",M.files.length,258);eq("whole_binding.file_count",B.files.length,259);eq("whole_map.file_count",Object.keys(F).length,260);
 eq("whole_manifest.path_set",M.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>!["MANIFEST.json","BINDING.json"].includes(x)).sort());
 eq("whole_binding.path_set",B.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>x!=="BINDING.json").sort());
 const bmap=new Map(B.files.map(x=>[x.path,x]));
 for(const r of M.files)eq("whole_manifest.binding."+r.path,r,bmap.get(r.path));
 eq("whole_manifest.payload_total",M.files.reduce((n,x)=>n+x.bytes,0),M.payload_bytes);eq("whole_binding.payload_total",B.files.reduce((n,x)=>n+x.bytes,0),B.payload_bytes);
 eq("no_automatic_catalog_append",plan.acceptance.automatic_catalog_append,false);eq("no_accepted_build",plan.acceptance.recompile_accepted,false);eq("no_accepted_replay",plan.acceptance.replay_accepted,false);eq("no_old_gate_rerun",plan.acceptance.existing_gate_or_intake_rerun,false);eq("root_intake_required",plan.acceptance.root_original_intake_required,true);
 eq("no_accepted_targets",plan.acceptance.accepted_compile_or_checker_targets,[]);
 return {checks,provider_contract:contract,workflow_steps:6,accepted_pair_bytes:251339271,selected_body_bytes:811755849,actual_inherited_workflows:71,proposed_workflows:72};
}
