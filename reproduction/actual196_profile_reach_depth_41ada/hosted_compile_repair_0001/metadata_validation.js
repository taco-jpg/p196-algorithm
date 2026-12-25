function verifyDepthRepairHostedSource(files,preserved,phasePins,parents,hash,byteLength){
 const checks=[];const need=(b,n)=>{checks.push({check:n,pass:!!b});if(!b)throw new Error(n)};
 const p=JSON.parse(files["plan.json"]),d=JSON.parse(files["dispatch.unbound.json"]),inv=JSON.parse(files["history/parent_source_inventory.json"]);
 const undo=(source,derivation,parent)=>{let raw=source;for(const e of [...derivation.edits].reverse()){for(const pos of [...e.result_positions].reverse()){need(raw.slice(pos,pos+e.new.length)===e.new,"exact inverse token");raw=raw.slice(0,pos)+e.old+raw.slice(pos+e.new.length);}need(hash(raw)===e.before_sha256,"exact inverse stage");}need(raw===parent,"whole exact source inverse");};
 for(const [path,key,parent]of [
  ["run_first_compile.py","derivations/controller.json",parents.controller],
  ["install_new_source.py","derivations/installer.json",parents.installer],
  ["restore_inputs.py","derivations/restorer.json",parents.restorer],
  ["print_retained_diagnostics.py","derivations/diagnostic_printer.json",parents.printer],
  ["workflow.yml.draft","derivations/workflow.json",parents.workflow]
 ]){const delta=JSON.parse(files[key]);need(hash(files[path])===delta.sha256&&hash(parent)===delta.parent_sha256,"derivation identities "+path);undo(files[path],delta,parent);}
 need(files["requirements.json"]===parents.requirements,"original 819/542 requirements byte-identical");
 need(p.protected_paths===819&&p.distinct_payloads===542&&p.accepted_dependencies===79&&p.target_closure===80,"exact original scope counts");
 need(p.module==="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth"&&p.module_count===1&&p.endpoint_count===8&&p.endpoints.length===8,"one repaired target/eight endpoints only");
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","compile_operations_review_sha256","independent_hosted_review_sha256"])need(p[k]===null,"unbound actual field "+k);
 need(d.expected_parent===null&&d.independent_review_sha256===null&&d.source_manifest_sha256===null&&d.mode==="FIRST_REPAIRED_SOURCE_COMPILE_ONLY","inert dispatch refuses activation");
 need(files["install_new_source.py"].includes("REVIEW_SHA = None\n"),"installer fails unbound independent review before reads/mutations");
 need(files["run_first_compile.py"].includes("PLAN_SHA = '"+hash(files["plan.json"])+"'"),"coordinator binds exact inert plan");
 for(const [key,path]of [["workflow_sha256","workflow.yml.draft"],["restorer_sha256","restore_inputs.py"],["installer_sha256","install_new_source.py"],["requirements_sha256","requirements.json"]])need(p[key]===hash(files[path]),"plan source binding "+key);
 need(p.stdout_diagnostic.sha256===hash(files["print_retained_diagnostics.py"])&&p.stdout_diagnostic.fixed_paths===23,"exact 23-file printer binding");
 need(p.first_timeout_seconds===60&&p.per_attempt_maximum_seconds===1200&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1&&p.stack_kib===262144,"same compiler caps");
 need(p.hosted_target_compile_limit===1&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.official_replays===0,"one new helper, no accepted proof work");
 need(inv.files.length===107&&new Set(inv.files.map(x=>x.path)).size===107&&p.parent_source_files===107,"all 107 repaired-source/history files");
 for(const r of inv.files){const old=phasePins[r.path];need(old&&old.sha===r.git_blob&&old.sha256===r.sha256&&old.bytes===r.bytes,"exact prepared source "+r.path);}
 need(Object.keys(preserved).filter(x=>x.startsWith("history/original_hosted_first_compile/")).length===82,"entire original hosted source retained");
 need(Object.keys(preserved).filter(x=>x.startsWith("helpers/")).length===2,"unchanged runtime and downloader helpers");
 for(const [path,row]of Object.entries(preserved))need(/^[a-f0-9]{40}$/.test(row.sha)&&/^[a-f0-9]{64}$/.test(row.sha256)&&Number.isInteger(row.bytes)&&!path.startsWith("/")&&!path.split("/").includes(".."),"retained source identity "+path);
 const functionBody=(s,name)=>{const start=s.indexOf("def "+name+"(");need(start>=0,"function present "+name);const rest=s.slice(start);const offset=rest.slice(1).search(/\n(?:def |class |if __name__)/);return offset<0?rest:rest.slice(0,offset+1);};
 const unchanged=[];
 for(const name of ["digest","checked","dump","load_json","safe_relative","api","imported","old_snapshot","installed_closure","sanitized_environment","child"]){const a=functionBody(parents.controller,name),b=functionBody(files["run_first_compile.py"],name);need(a===b,"unchanged coordinator helper "+name);unchanged.push({name,sha256:hash(b)});}
 for(const name of ["emit","exact_regular_bytes"])need(functionBody(parents.printer,name)===functionBody(files["print_retained_diagnostics.py"],name),"unchanged diagnostic byte helper "+name);
 const printer=files["print_retained_diagnostics.py"],workflow=files["workflow.yml.draft"],controller=files["run_first_compile.py"];
 need(printer.includes("MAX_FILE_BYTES = 2 * 1024 * 1024")&&printer.includes("MAX_TOTAL_BYTES = 8 * 1024 * 1024")&&printer.includes("CHUNK_BYTES = 3072"),"unchanged stdout byte bounds");
 need(printer.split("\n").filter(l=>l.startsWith("        ('")).length===23,"exact fixed owned-path selection count");
 for(const role of ["compiler_stage_object","compiler_stage_source_snapshot","compiled_only_report"])need(printer.includes("('"+role+"',"),"new original-success evidence selector "+role);
 need(workflow.includes("branches: ["+p.branch+"]")&&workflow.includes("PACKAGE: "+p.package)&&workflow.includes(p.workflow_path),"exact separate branch/package/workflow");
 need(workflow.includes("permissions:\n  contents: read\n  actions: read")&&!workflow.includes("contents: write"),"read-only hosted permissions");
 need(workflow.includes("if: always()\n        shell: bash")&&workflow.includes('python3 -B -E "$PACKAGE/print_retained_diagnostics.py" --package "$PACKAGE"')&&workflow.includes("uses: actions/upload-artifact@v4"),"same-job bounded diagnostics followed by complete always-upload");
 need(controller.indexOf("previous_failure = original_failure_boundary")<controller.indexOf("child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py')"),"original failed custody checked before restoration");
 need(controller.includes("need(original_failure_boundary(package, plan, inputs) == previous_failure,"),"same original custody checked after new compile");
 need(controller.split("child(plan['compiler_command']").length-1===1,"one reviewed compiler-helper call site");
 need(controller.includes("class OwnedValidationFailure(RuntimeError):")&&controller.includes("'owned_validation_message': safe_owned_need_message(error)"),"reviewed bounded owned-error label formatter");
 const failure=JSON.parse(files["history/original_failure_boundary.json"]),cr=JSON.parse(files["history/original_failure/receipt.json"]);
 need(cr.status==="COMPILER_ERROR"&&cr.returncode===1&&!Object.hasOwn(cr,"object_sha256"),"actual prior result preserved as failed/no-object");
 need(hash(files["history/original_failure/receipt.json"])===failure.original_receipt_sha256&&hash(files["history/original_failure/compiler.log"])===failure.original_log_sha256&&hash(files["history/original_failure/source.lean.txt"])===failure.original_source_sha256,"exact original failed raw bytes");
 need(hash(files["history/original_failure/custody_readback.json"])===failure.original_custody_readback_sha256,"exact original custody readback");
 return {schema:"p196-depth-repair-hosted-source-metadata-checks-v1",status:"PASS_INERT_HOSTED_SOURCE_METADATA_ONLY",checks,total_checks:checks.length,unchanged_coordinator_helpers:unchanged,old_protected_paths:819,dependencies:79,closure:80,compiler_calls:0,checker_calls:0,AST_calls:0,restoration_calls:0,printer_calls:0,workflow_activations:0,original_archive_reads:0};
}
