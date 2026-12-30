function source265RepairPeer(d,H){
 const checks=[],add=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const k of ["original","current","audit","delta","prior_peer","failure","receipt","log"])add("exact_pin_"+k,same(H.fingerprint(d[k].raw),d[k].pin));
 const delta=JSON.parse(d.delta.raw),failure=JSON.parse(d.failure.raw),receipt=JSON.parse(d.receipt.raw);
 add("delta_original_pin",same(delta.original,d.original.pin));add("delta_current_pin",same(delta.repaired,d.current.pin));add("delta_audit_pin",same(delta.unchanged_audit,d.audit.pin));add("only_two_groups",delta.edits.length===2);
 let f=d.original.raw;for(const [i,e]of delta.edits.entries()){add("forward_unique_"+i,f.split(e.before).length-1===1);f=f.replace(e.before,e.after);}add("whole_forward",f===d.current.raw);
 let r=d.current.raw;for(const [i,e]of [...delta.edits].reverse().entries()){add("inverse_unique_"+i,r.split(e.after).length-1===1);r=r.replace(e.after,e.before);}add("whole_inverse",r===d.original.raw);
 const decls=s=>{const ms=Array.from(s.matchAll(/^(private )?(theorem|def|lemma|abbrev)\s+([A-Za-z0-9_]+)/gm));return Object.fromEntries(ms.map((m,i)=>[m[3],{private:!!m[1],text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length).trimEnd()}]));};
 const old=decls(d.original.raw),cur=decls(d.current.raw),names=Object.keys(old),changed=names.filter(k=>old[k].text!==cur[k]?.text),wanted=["nine_q_filter","ten_q_filter"];
 add("same_declaration_names",same(names,Object.keys(cur)));add("only_two_private_proofs_changed",same(changed,wanted)&&wanted.every(k=>cur[k].private));
 const declarations=names.map(k=>({name:k,kind:wanted.includes(k)?"exact_complete_statement":"exact_whole_declaration",pass:wanted.includes(k)?old[k].text.split(":= by")[0]===cur[k].text.split(":= by")[0]:old[k].text===cur[k].text}));
 add("all_existing_statements_unchanged",declarations.every(x=>x.pass),declarations);
 add("eleven_filter_unchanged",old.eleven_q_filter.text===cur.eleven_q_filter.text);
 const lines=(s,re)=>s.split("\n").filter(x=>re.test(x));
 for(const [label,re]of [["imports",/^import /],["opens",/^open /],["namespaces",/^namespace /],["options",/^set_option /],["source_queries",/^#(?:check|print axioms) /]])add(label+"_unchanged",same(lines(d.original.raw,re),lines(d.current.raw,re)));
 add("source4_fullaudit4",lines(d.current.raw,/^#(?:check|print axioms) /).length===4&&lines(d.audit.raw,/^#(?:check|print axioms) /).length===4);
 add("no_new_forbidden_source",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(d.current.raw));
 const cells=[];
 for(const [name,lo,hi,allowed]of [["nine_q_filter",0,3,[0,1]],["ten_q_filter",4,11,[4,5,6,9,10]]]){
  const text=cur[name].text,caseLine=text.split("\n").find(x=>x.includes("have qCases")),nums=Array.from(caseLine.matchAll(/\bq=(\d+)/g),m=>Number(m[1]));
  add(name+"_range_exact",same(nums,Array.from({length:hi-lo+1},(_,i)=>lo+i)));
  add(name+"_rfl_branches_exact",text.split("\n").find(x=>x.includes("rcases qCases")).match(/\brfl\b/g).length===hi-lo+1&&text.endsWith("<;> omega"));
  for(let q=lo;q<=hi;q++)for(let bit=0;bit<=1;bit++){const b=(q+1)%10+4+Math.floor((q+bit)/10),residue=b%5,premise=[0,1,4].includes(residue),conclusion=allowed.includes(q);cells.push({lemma:name,q,d:bit,b,residue,premise,conclusion,implication:!premise||conclusion});}
 }
 add("twenty_four_current_scalar_cells",cells.length===24&&cells.every(x=>x.implication));
 add("original_failed_source_pin",same(failure.source,d.original.pin));add("original_full_audit_pin",same(failure.audit,d.audit.pin));add("complete_original_receipt_pin",same(failure.receipt,d.receipt.pin));add("complete_raw_log_pin",same(failure.failed_source_log,d.log.pin));
 const leaves=receipt.stages.filter(x=>x.role==="leaf");
 add("one_failed_source_compile",leaves.length===1&&leaves[0].kind==="compile"&&leaves[0].returncode===1);
 add("actual_source_log_hash",leaves[0].log.bytes===d.log.pin.bytes&&leaves[0].log.sha256===d.log.pin.sha256);
 add("actual_run_head",receipt.github.GITHUB_RUN_ID===String(failure.run)&&receipt.github.GITHUB_SHA===failure.head);
 const errors=lines(d.log.raw,/\.lean:\d+:\d+: error:/);
 add("six_errors_exact_two_locations",errors.length===6&&errors.every(x=>/\.lean:(191|198):44: error: omega/.test(x))&&new Set(errors.map(x=>x.split(": error:")[0])).size===2);
 add("original_zero_admission",receipt.accepted_modules.length===0&&receipt.canonical_pool_admission===false);
 add("original_no_provider_execution",receipt.accepted_provider_replays_started===0&&receipt.accepted_provider_stage_reruns_started===0&&receipt.accepted_source_recompilations_started===0);
 add("final_input_integrity",receipt.runtime_inputs_unchanged===true&&receipt.final_input_integrity_errors.length===0);
 add("complete_whole_charge",failure.whole_runner_charge_seconds==="55.588066925"&&receipt.current_runner_charge_seconds===failure.whole_runner_charge_seconds);
 add("sorryAx_rejected_history",d.log.raw.includes("sorryAx")&&failure.failed_axiom_output.includes("rejected"));
 return{schema:"p196-source265-repair01-genuine-focused-evidence-v1",count:checks.length,failed:checks.filter(x=>!x.pass),checks,declaration_count:names.length,unchanged_other_declarations:names.length-2,changed_declarations:changed,current_scalar_cells:cells,arithmetic_qualification:"Current private lemma implications only; no complete trajectories or native acceptance.",original_error_headers:errors,source_suite:0,author_suite:0,native:0,provider:0,ref_write:0};
}
