#!/usr/bin/env node
"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||__dirname;
const read=rel=>fs.readFileSync(path.join(root,rel),"utf8");
const sha=s=>crypto.createHash("sha256").update(s,"utf8").digest("hex");
const checks=[];
function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
const before=read("history/source.lean"),after=read("RootEightOpeningThirteenTwelvePhaseFour.lean");
const receipt=JSON.parse(read("history/receipt.json")),log=read("history/compile.log");
const deltas=JSON.parse(read("deltas.json")),headers=JSON.parse(read("headers.json")),repair=JSON.parse(read("repair.json"));
check("original_source_d755",sha(before)==="d75586542a0f937f2d24b7e0f3ecf7cb31f055ad11d943550eb53f625b657387");
check("new_source_bound",sha(after)===repair.source_after.sha256);
check("new_source_bytes",Buffer.byteLength(after)===repair.source_after.utf8_bytes);
check("actual_receipt_source",receipt.source_sha256===sha(before));
check("actual_receipt_failed",receipt.passed===false&&receipt.source_unchanged===true);
check("one_actual_compile_step",receipt.steps.length===1&&receipt.steps[0].name==="compile"&&receipt.steps[0].exit_code===1);
check("complete_original_log_receipt_match",sha(log)===receipt.steps[0].log_sha256);
check("original_log_bytes",Buffer.byteLength(log)===1836);
check("original_receipt_hash",sha(read("history/receipt.json"))===repair.actual_failure.receipt_sha256);
for(const p of [[319,31],[331,35],[334,31]])check("actual_diagnostic_"+p.join("_"),log.includes(":"+p[0]+":"+p[1]+": error: omega could not prove the goal:"));
check("exact_three_deltas",deltas.length===3);
let forward=before;
for(let i=0;i<deltas.length;i++){const d=deltas[i];check("unique_forward_"+i,forward.split(d.before).length===2);forward=forward.replace(d.before,d.after);}
check("forward_exact",forward===after);
let inverse=after;
for(let i=deltas.length-1;i>=0;i--){const d=deltas[i];check("unique_inverse_"+i,inverse.split(d.after).length===2);inverse=inverse.replace(d.after,d.before);}
check("inverse_exact",inverse===before);
const theoremName="theorem phase2_opening_next_cell";
const nextName="private theorem four_rows_of_following_bounds";
check("all_prior_source_bytes_exact",before.slice(0,before.indexOf(theoremName))===after.slice(0,after.indexOf(theoremName)));
check("all_following_source_bytes_exact",before.slice(before.indexOf(nextName))===after.slice(after.indexOf(nextName)));
const controls=(s,re)=>s.split("\n").filter(l=>re.test(l));
for(const [name,re]of [["imports",/^import /],["options",/^set_option /],["audits",/^#print axioms /]])
  check(name+"_exact",JSON.stringify(controls(before,re))===JSON.stringify(controls(after,re)));
check("eleven_old_headers",headers.length===11);
for(const h of headers){check("header_equal_"+h.name,h.equal&&h.old===h.current);check("header_present_"+h.name,before.includes(h.old)&&after.includes(h.current));}
check("four_audits",controls(after,/^#print axioms /).length===4);
check("no_new_proof_escape",!/\b(?:sorry|admit|axiom)\b/.test(after));
check("no_new_automation_or_resource_directive",controls(before,/^set_option /).join("\n")===controls(after,/^set_option /).join("\n"));
check("bounded_remainder_normalization_added",after.split("Nat.mod_eq_sub_mod hsge").length===before.split("Nat.mod_eq_sub_mod hsge").length+2);
check("existing_resource_limits_exact",after.includes("set_option maxHeartbeats 4000000")&&after.includes("set_option maxRecDepth 10000"));
const result={schema:"p196-completion37-phase4-repair-author-validation/v1",status:"PASS_DATA_HASH_HEADER_AND_INVERSE_ONLY",execution_context:"LOCAL_NATIVE_NODE_TEXT_HASH_ONLY",node_version:process.version,checks_passed:checks.length,checks,source_sha256:sha(after),compiler_calls:0,checker_calls:0,adapter_imports:0,intake_calls:0,archive_reads:0,numeric_queries:0,accepted_replays:0,own_native_proof_status:"PENDING"};
fs.writeFileSync(path.join(root,"validation.json"),JSON.stringify(result,null,2)+"\n");
process.stdout.write(JSON.stringify({status:result.status,checks_passed:checks.length,source_sha256:result.source_sha256})+"\n");
