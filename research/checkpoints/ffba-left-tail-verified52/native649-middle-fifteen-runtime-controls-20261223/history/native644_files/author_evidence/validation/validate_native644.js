(() => {
 const H=eval(load("H_code")),f=load("native644_files"),old=load("native644_predecessor_files"),p=load("native644_plan"),cache=load("native644_file_pin_cache"),names=load("native644_names"),C=load("copy340_files"),D=load("copy161_files"),oldPins=load("native644_old_file_pins");
 const checks=[],check=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),h=s=>H.id(s);
 const manifest=JSON.parse(f["controls_manifest.json"]),planPin=h(f["target_plan.json"]),workflow=f["workflow.template.yml.txt"];
 function body(s,name){const a=s.indexOf("def "+name+"("),b=s.indexOf("\ndef ",a+1),z=b<0?s.indexOf("\nif __name__",a):b;return s.slice(a,z<0?s.length:z);}
 check("current37 plan exact",planPin.sha256===load("native644_plan_pin").sha256&&p.targets.length===37);
 check("frozen base andtree",p.base_authority.commit==="054102badcca346c9220de3c31e2032803d6fbe7"&&p.base_authority.tree==="ac25aa5b4fa6ced20525b71e65728f3820b76120");
 check("runtime manifest in workflow",workflow.includes("--manifest-sha "+h(f["controls_manifest.json"]).sha256));
 for(const path of ["run_new_targets.py","restore_runtime36.py"])check("exact PLAN_SHA:"+path,f[path].includes('PLAN_SHA = "'+planPin.sha256+'"'));
 check("core SHA binding",f["run_new_targets.py"].includes('CORE_SHA = "'+p.authority.core_sha256+'"'));
 check("strict success verifier literal",body(f["run_new_targets.py"],"verify_success")===body(old["run_new_targets.py"],"verify_success"));
 check("all resources literal",same(p.resources,JSON.parse(old["target_plan.json"]).resources));
 for(const path of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"])check("trusted full helper literal:"+path,f[path]===old[path]);
 const seen=new Set();
 for(const r of manifest.files){
   check("unique runtime path:"+r.path,!seen.has(r.path));seen.add(r.path);
   check("canonical runtime path:"+r.path,!r.path.startsWith("/")&&!r.path.split("/").some(x=>x==="."||x===".."||!x)&&!r.path.includes("\\"));
   const pin=cache[r.path]||h(f[r.path]);check("runtime full-text binding:"+r.path,typeof f[r.path]==="string"&&r.bytes===pin.bytes&&r.sha256===pin.sha256&&r.git_blob===pin.git_blob);
 }
 check("533 exact runtime inputs",manifest.files.length===533);
 check("six future control AST files literal",same(manifest.python_asts,JSON.parse(old["controls_manifest.json"]).python_asts));
 check("two provider manifests",same(manifest.provider_input_manifests,["provider_inputs/original643.json","provider_inputs/original38.json"]));
 for(const provider of p.providers){
   const files=provider.id==="original643"?C:D,im=JSON.parse(f[provider.input_manifest_file]);
   check("provider manifest pin:"+provider.id,h(f[provider.input_manifest_file]).sha256===provider.input_manifest_sha256);
   check("provider unchanged source:"+provider.id,h(files[provider.script]).sha256===provider.script_sha256);
   check("exact future provider ASTs:"+provider.id,same(im.python_asts,[provider.script,"historical_inventory_downloader.py"]));
   const namesSet=new Set();for(const r of im.files){const pin=h(files[r.path]);check("provider unique path:"+provider.id+"/"+r.path,!namesSet.has(r.path));namesSet.add(r.path);check("provider complete input pin:"+provider.id+"/"+r.path,pin.bytes===r.bytes&&pin.sha256===r.sha256&&pin.git_blob===r.git_blob);}
   check("provider sealed input subset:"+provider.id,JSON.parse(files["INPUT_MANIFEST.json"]).files.every(r=>same(im.files.find(x=>x.path===r.path),r)));
   check("provider source/spec/consumer/input manifest bound:"+provider.id,[provider.script,provider.id==="original643"?"copy643_spec.json":"copy161_spec.json","consumer_contract.json","INPUT_MANIFEST.json"].every(k=>namesSet.has(k)));
   check("provider expected row count:"+provider.id,im.files.length===(provider.id==="original643"?41:9));
 }
 const cc=JSON.parse(C["consumer_contract.json"]),dc=JSON.parse(D["consumer_contract.json"]),primary=p.providers[0],isolated=p.providers[1];
 for(const [k,v] of Object.entries(cc.receipt_expected))check("primary complete receipt field:"+k,same(primary.receipt_expected[k],v));
 for(const k of cc.zero_counters)check("primary zero-counter retained:"+k,primary.zero_counters.includes(k));
 for(const [k,v] of Object.entries(dc.success_receipt))if(k!=="filename"&&["string","number","boolean"].includes(typeof v))check("isolated complete receipt field:"+k,same(isolated.receipt_expected[k],v));
 check("primary same runtime contract",same(primary.runtime_archive,cc.runtime_archive));
 check("isolated no runtime",!("runtime_archive" in isolated));
 check("isolated historical673 preserved",isolated.receipt_expected.accepted_catalog_unchanged===673&&isolated.historical_authority===673);
 check("isolated current674 tuple join",p.accepted_catalog_unchanged===674&&isolated.selected_tuple.ordinal===161&&isolated.preexisting_dependency.ordinal===154);
 check("isolated all six raw observation fields",same(isolated.raw_observation_fields,dc.member_manifest.observed_raw_fields));
 const helper=body(f["run_new_targets.py"],"verify_original38_pair");
 for(const token of ['selected["ordinal"] == expected["ordinal"] == 161','dependency["ordinal"] == 154','origins[dep]["provider"] == "original643"','authority[name][key]','actual_paths == paths and len(paths) == 2','total == provider["bytes"] == 170442','archive_external_attr_raw','archive_flag_bits','stat.S_IMODE(path.stat().st_mode) == 0o444','sha(path) == pin["sha256"]'])check("complete isolated consumer guard:"+token,helper.includes(token));
 check("isolated observed schema no invented ordinal",!helper.includes('observed["ordinal"]')&&!helper.includes('observed["provenance"]'));
 const vp=body(f["run_new_targets.py"],"verify_providers");
 check("two-provider ordered exact set",vp.includes('== ["original643", "original38"]')&&vp.includes('set(works) == {"original643", "original38"}'));
 check("isolated dispatch before primary runtime",vp.indexOf('if name == "original38":')>0&&vp.indexOf('if name == "original38":')<vp.indexOf('runtime, runtime_pin ='));
 check("primary340 count plus union341",vp.includes('provider["pairs"] == 340')&&vp.includes('catalog["union_pairs"] == 341'));
 check("same-job receipt literal",vp.includes('receipt["new_job"] == job'));
 check("both provider postbinding calls",f["run_new_targets.py"].split("verify_providers(packet, plan, provider_works, catalog, authority)").length===3);
 check("accepted staged682 andbytes267234216",f["run_new_targets.py"].includes("len(actual_staged) == 682")&&f["run_new_targets.py"].includes('== 267234216'));
 check("pending counts37/224 enforced",f["run_new_targets.py"].includes('len(targets) == 37')&&f["run_new_targets.py"].includes('sum(len(t["expected_audits"]) for t in targets) == 224'));
 check("complete same-object proof stages literal",f["run_new_targets.py"].includes('["compile", "official_kernel_replay"]')&&f["run_new_targets.py"].includes('sorted(n for n, _ in rows) == sorted(expected)'));
 check("exact public names no normalization",!body(f["run_new_targets.py"],"verify_success").includes("split('.')"));
 check("accepted replay lists empty",same(p.acceptance.accepted_compile_or_checker_targets,[])&&p.acceptance.recompile_accepted===false&&p.acceptance.replay_accepted===false);
 check("both CLI provider roots",f["run_new_targets.py"].includes('parser.add_argument("--copy643-work", required=True)')&&f["run_new_targets.py"].includes('parser.add_argument("--copy161-work", required=True)'));
 check("runtime consumes sole primary",f["restore_runtime36.py"].includes('"runtime_archive" not in plan["providers"][1]')&&f["restore_runtime36.py"].includes('rec["transport_artifact_id"] = 17967556636'));
 check("runtime labels agree",f["restore_runtime36.py"].includes("ORIGINAL643_PROVIDER_SAVED_RUNTIME_ZIP")&&f["run_new_targets.py"].includes("ORIGINAL643_PROVIDER_SAVED_RUNTIME_ZIP"));
 const wy=workflow.split("\n");
 check("exact branch twice",workflow.split(names.branch).length===3);
 check("one branch selector",wy.filter(x=>/^      - ci\//.test(x)).length===1);
 check("attempt1 and repository gate",workflow.includes("github.run_attempt == 1")&&workflow.includes("github.repository == 'taco-jpg/p196-algorithm'"));
 check("same action revisions",same(wy.filter(x=>/uses: /.test(x)),old["workflow.template.yml.txt"].split("\n").filter(x=>/uses: /.test(x))));
 check("same job120/native45/runtime25 guards",workflow.includes("    timeout-minutes: 120")&&workflow.includes("        timeout-minutes: 45")&&workflow.includes("        timeout-minutes: 25"));
 check("one new copy161 step",workflow.split('python3 -I "$packet/copy_original38_accepted161.py"').length===2);
 check("one primary340 step",workflow.split('python3 -I "$packet/copy_original643_selected340.py"').length===2);
 check("one runtime restore and new-target dispatch",workflow.split('python3 -I "$packet/restore_runtime36.py"').length===2&&workflow.split('python3 -I "$packet/run_new_targets.py"').length===2);
 check("three exact sparse siblings",workflow.includes("            "+names.controls_directory+"\n            "+names.provider340_directory+"\n            "+names.provider161_directory));
 const exclusions=wy.filter(x=>x.trimStart().startsWith("!")).map(x=>x.trim().replace("!\${{ runner.temp }}/",""));
 check("exact two Root upload exclusions",same(exclusions,p.upload_only_exclusions)&&same(manifest.upload_only_exclusions,p.upload_only_exclusions));
 check("no cleanup or broad exclusion",!/\brm(?:\s|$)|shutil\.rmtree|\*\.zip/.test(workflow));
 check("artifact always retains partials",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("compression-level: 0")&&workflow.includes("retention-days: 90"));
 for(const path of [names.preflight_work_directory,names.provider340_work_directory,names.provider161_work_directory,names.runtime_work_directory,names.work_directory])check("upload retained root:"+path,workflow.includes("\${{ runner.temp }}/"+path+"\n"));
 check("no pending manifest placeholder",!workflow.includes("0".repeat(64)));
 const inv=JSON.parse(f["author_evidence/complete_predecessor_inverse.json"]);for(const r of inv.rows)check("literal inverse member:"+r.path,f[r.retained_as]===old[r.path]);
 for(const [path,d] of Object.entries(load("native644_executable_deltas"))){let t=f[path];for(const e of d.edits.slice().reverse())t=t.slice(0,e.after_offset)+e.old+t.slice(e.after_offset+e.new.length);check("whole executable inverse:"+path,t===old[path]);}
 const w=load("native644_workflow_delta");let wt=workflow;for(const e of w.edits.slice().reverse())wt=wt.slice(0,e.after_offset)+e.old+wt.slice(e.after_offset+e.new.length);check("whole workflow inverse",wt===old["workflow.template.yml.txt"]);
 const oldplan=JSON.parse(load("native644_plan_pre_reset_text")),newplan=JSON.parse(f["target_plan.json"]);
 oldplan.providers.forEach((x,i)=>x.input_manifest_sha256=newplan.providers[i].input_manifest_sha256);oldplan.provider_catalog.sha256=newplan.provider_catalog.sha256;oldplan.provider_catalog.git_blob=newplan.provider_catalog.git_blob;oldplan.base_authority.inventory_sha256=newplan.base_authority.inventory_sha256;
 check("reset successor only five metadata fields",same(oldplan,newplan));
 for(const [path,key] of [["run_new_targets.py","current_harness"],["restore_runtime36.py","current_runtime"]])check("reset saved control only PLAN_SHA:"+path,f[path].replace(planPin.sha256,"620212d9c38a806130a47be653f908d820afb3231a1d85b8439d1fdda372e054")===load(key+"_text"));
 check("preflight saved byte exact",f["validate_static.py"]===load("current_preflight_text"));
 const result={schema:"p196-native644-complete-static-control-validation/v1",status:"PASS",checks,passed:checks.length,failed:[],source_scope_checks:load("native644_scope_derivation").passed,combined_current_author_checks:checks.length+load("native644_scope_derivation").passed,prior_peer_counts_not_recounted:[11596,501,7781,150],complete_functions:30,execution:{python_AST:0,provider:0,native:0,executor:0,original_endpoint:0,ref:0}};
 store("native644_control_validation",result);return{passed:result.passed,scope_checks:result.source_scope_checks,total:result.combined_current_author_checks};
})
