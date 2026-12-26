function validateExactOfficialHelperAliasRepair(input, H) {
 const checks=[], check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
 const before=input.before, after=input.after, rows=new Map(input.current_rows.map(x=>[x.path,x]));
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const row of input.baseline_rows){
  const current=rows.get(row.path);
  check("retained-path-"+row.path,!!current);
  const same=current.git_blob===row.git_blob&&current.sha256===row.sha256&&current.bytes===row.bytes;
  check("bounded-path-delta-"+row.path,same||input.allowed_changed_paths.includes(row.path));
  if(!same){const prior=rows.get(input.history+row.path);check("preserved-original-"+row.path,!!prior&&prior.git_blob===row.git_blob&&prior.sha256===row.sha256&&prior.bytes===row.bytes);}
 }
 for(const helper of input.helper_rows){
  const old=rows.get(helper.original_path),now=rows.get(helper.path);
  check("same-helper-"+helper.path,!!old&&!!now&&old.git_blob===now.git_blob&&old.sha256===now.sha256&&old.bytes===now.bytes&&now.git_blob===helper.git_blob&&now.sha256===helper.sha256&&now.bytes===helper.bytes);
  check("previously-absent-"+helper.path,!input.baseline_rows.some(x=>x.path===helper.path));
 }
 for(const path of input.unchanged_critical_files)check("unchanged-critical-"+path,before[path]===after[path]);
 const plan=JSON.parse(after["plan.json"]),prior=JSON.parse(before["plan.json"]);
 check("only-restorer-plan-binding",equal({...prior,restorer_sha256:H(after["restore_inputs.py"]).sha256},plan));
 check("coordinator-only-plan-literal",after["run_first_official.py"]===before["run_first_official.py"].replace(H(before["plan.json"]).sha256,H(after["plan.json"]).sha256));
 for(const [file,record]of [["restore_inputs.py",input.restorer_delta],["run_first_official.py",input.coordinator_delta]]){
  let text=before[file];
  for(const op of record.operations){check("forward-count-"+file,text.split(op.before).length-1===op.occurrences);text=text.split(op.before).join(op.after);}
  check("forward-source-"+file,text===after[file]);
  for(const op of [...record.operations].reverse()){check("inverse-count-"+file,text.split(op.after).length-1===op.occurrences);text=text.split(op.after).join(op.before);}
  check("inverse-source-"+file,text===before[file]);
 }
 const oldClass=before["restore_inputs.py"].slice(before["restore_inputs.py"].indexOf("class Restorer:"),before["restore_inputs.py"].indexOf("\ndef main():"));
 const newClass=after["restore_inputs.py"].slice(after["restore_inputs.py"].indexOf("class Restorer:"),after["restore_inputs.py"].indexOf("\ndef main():"));
 check("all-restorer-methods-unchanged",oldClass===newClass);
 const need=s=>s.slice(s.indexOf("def need("),s.indexOf("\ndef digest("));
 check("all-original-need-gates-unchanged",need(before["restore_inputs.py"])===need(after["restore_inputs.py"]));
 const body=input.bounded_helper;
 check("exact-bounded-helper",after["restore_inputs.py"].split(body).length===2);
 check("hard-trace-limits",body.includes("traversed < 32 and len(frames) < 8")&&body.includes("0 < line <= 1000000")&&body.includes("{0,95}"));
 check("fixed-allowed-source-files",body.includes("str(package / 'restore_inputs.py')")&&body.includes("str(package / 'helpers/download_bootstrap_artifacts.py')")&&body.includes("str(package / 'helpers/restore_runtime_portable.py')"));
 check("fixed-frame-record",body.includes("frames.append({'file': label, 'function': function, 'line': line})"));
 for(const forbidden of ["f_locals","f_globals","os.environ","error.args","str(error)","repr(",".read(",".read_bytes(",".open(","urllib","subprocess","print("])check("no-diagnostic-"+forbidden,!body.includes(forbidden));
 check("original-failure-raise-preserved",after["restore_inputs.py"].includes("raise RuntimeError('Restoration incomplete; retained receipts identify the completed boundary') from None"));
 const codes=["BIND_CHECKOUT_INPUTS","DOWNLOAD_DECLARED_ARTIFACTS","RESTORE_PINNED_RUNTIME","RESTORE_FROZEN_INPUTS"];
 check("four-explicit-stage-labels",codes.every(x=>after["restore_inputs.py"].split("restoration_stage = '"+x+"'").length===2));
 check("original-line-remains-unknown",input.original_first_failing_line==="UNKNOWN_NOT_EXPORTED");
 check("no-producer-or-contract-change",before["print_retained_diagnostics.py"]===after["print_retained_diagnostics.py"]&&before["stdout_export_contract.json"]===after["stdout_export_contract.json"]);
 return {schema:"p196-exact-official-helper-alias-and-bounded-frame-source-checks-v1",status:"PASS_SOURCE_METADATA_ONLY",checks,check_count:checks.length,helper_aliases:2,restorer_delta_operations:input.restorer_delta.operation_count,restorer_delta_substitutions:input.restorer_delta.substitutions,coordinator_delta_operations:input.coordinator_delta.operation_count,coordinator_delta_substitutions:input.coordinator_delta.substitutions,original_first_failing_line:"UNKNOWN_NOT_EXPORTED",subject_calls:0,original_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0};
}
