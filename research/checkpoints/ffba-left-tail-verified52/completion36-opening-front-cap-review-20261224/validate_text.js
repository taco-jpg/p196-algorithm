function validate(files,input,H){
 const checks=[],add=(name,ok)=>checks.push({name,passed:Boolean(ok)});
 const before=files[input.before_file],after=files[input.after_file];
 const b=H.inspectLeanSource(before),a=H.inspectLeanSource(after),r=JSON.parse(files["history/receipt.json"]);
 add("exact_original_source",H.sha256(before)===input.before_sha256);
 add("exact_successor_source",H.sha256(after)===input.after_sha256);
 add("exact_original_receipt",H.sha256(files["history/receipt.json"])==="41e5d8bb4ddacf1bff02780307d275c3a32c1a97d54baf64bb1f0414f55e31a8");
 add("actual_failure",r.passed===false&&r.source_unchanged===true&&r.steps[0].exit_code===1);
 add("receipt_binds_source",r.source_sha256===H.sha256(before));
 add("receipt_binds_complete_log",r.steps[0].log_sha256===H.sha256(files["history/compile.log"]));
 add("complete_log_exact",H.sha256(files["history/compile.log"])==="1c449d84ca80eea9891d2977c812d98a5a0a676e598953ff721105b85704ae9c");
 add("actual_error_site",files["history/compile.log"].includes(".lean:119:8: error:"));
 add("single_actual_error",(files["history/compile.log"].match(/: error:/g)||[]).length===1);
 add("residual_empty_length_diagnostic",files["history/compile.log"].includes("b := ↑[].length"));
 add("single_old_site",before.split(input.old_site).length===2);
 add("single_new_site",after.split(input.new_site).length===2);
 add("exact_forward_delta",before.replace(input.old_site,input.new_site)===after);
 add("exact_inverse_delta",after.replace(input.new_site,input.old_site)===before);
 add("same_imports",JSON.stringify(a.imports)===JSON.stringify(b.imports));
 add("same_options",JSON.stringify(after.match(/^set_option.*$/gm))===JSON.stringify(before.match(/^set_option.*$/gm)));
 add("same_audits",JSON.stringify(a.audits)===JSON.stringify(b.audits)&&a.audits.length===3);
 add("same_header_keys",JSON.stringify(Object.keys(a.declarations))===JSON.stringify(Object.keys(b.declarations)));
 add("five_headers",Object.keys(a.declarations).length===5);
 for(const name of Object.keys(b.declarations))add("header:"+name,b.declarations[name].header===a.declarations[name].header);

 add("actual_full_terminal",after.includes("phase6Residual K n=F++[4]"));
 add("same_proved_length",after.includes("(phase6Residual K n).length=K.length+1"));
 add("same_nonempty_K_nil_arm",after.includes("| nil => exact hKne rfl"));
 add("explicit_nat_length_contradiction",after.includes("have hlen' : L.length+1+1=1"));
 add("new_length_nil_normalizer",input.new_site.includes("List.length_nil"));
 add("same_final_omega",after.includes(input.new_site+"\n        omega"));
 add("same_public_suffix",after.slice(after.indexOf("private theorem aligned_head_with_ports"))===before.slice(before.indexOf("private theorem aligned_head_with_ports")));
 add("no_admitted_proof",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bpartial\b/.test(after));
 const manifest=JSON.parse(files["manifest.json"]);
 for(const m of manifest.files_excluding_this_manifest){
  const row=input.author_file_rows.find(x=>x.path===m.path);
  add("manifest:"+m.path,Boolean(row)&&row.sha256===m.sha256&&row.utf8_bytes===m.utf8_bytes&&(files[m.path]===undefined||H.sha256(files[m.path])===m.sha256));
 }
 add("twelve_author_files",input.author_file_rows.length===12);
 add("same_original_job",input.original_extraction.job_sha256==="c92a2fedc9f749a353778432f5d3dbeaeb101bd3f7bdbd92b2f1645f66ea0189");
 add("accepted506_context",input.accepted_context.sha256==="cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57"&&input.accepted_context.row_count===506);
 add("both_imports_bound",a.imports.every(m=>input.accepted_context.matching.some(r=>r.module===m)));
 return{schema:"p196-independent-text-validation/v1",status:checks.every(x=>x.passed)?"PASS_TEXT_ONLY":"FAIL_TEXT_ONLY",check_count:checks.length,checks,proof_executions:0};
}
