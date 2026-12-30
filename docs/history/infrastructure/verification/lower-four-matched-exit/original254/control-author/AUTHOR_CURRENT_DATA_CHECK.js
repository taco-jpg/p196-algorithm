
const rows=[],add=(name,pass,kind="current")=>rows.push({name,pass:!!pass,kind}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
const i=JSON.parse(inputs.current["INPUT_BINDINGS.json"]),old=JSON.parse(inputs.old_input),t=JSON.parse(inputs.current["ACTIVATION.TEMPLATE.json"]),m=JSON.parse(inputs.current["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),r=inputs.current["HOSTED_RUNNER.py"],w=inputs.current["HOSTED_WORKFLOW.yml.txt"];
for(const[k,p]of Object.entries(i.pin_paths)){const raw=inputs.current[p];if(raw!==undefined)add("exact current pin "+k,same(H.fingerprint(raw),i.pins[k]));else add("unchanged inherited pin "+k,!!old.pins[k]&&same(old.pins[k],i.pins[k]),"prior whole-read binding reused");}
const selected=JSON.parse(r.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length)),targets=JSON.parse(r.split("\n").find(x=>x.startsWith("TARGETS = ")).slice("TARGETS = ".length));
add("one exact target across runner/spec/input",targets.length===1&&eq(targets,i.ordered_targets)&&eq(targets[0],JSON.parse(inputs.current["TARGET_SPECIFICATION.json"])));
add("unchanged accepted manifest schema",m.schema==="p196-closed-accepted-object-carriers-v1"&&m.complete===true&&m.unresolved.length===0);
add("same selected39 order across all current bindings",selected.length===39&&eq(selected,i.provider_selection.selected39)&&eq(selected,m.objects.map(x=>x.module)));
add("exact55/39 six count joins",eq(i.count_joins,{historical:55,selected:39,carriers:39,restored:39,finalized:39,authority:39}));
add("exact99 parts and decoded byte count",m.objects.reduce((n,x)=>n+x.parts.length,0)===99&&m.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===91934472);
add("manifest binds unchanged physical55",m.physical_custody_sha256===old.pins.identity55.sha256&&t.physical_custody_sha256===old.pins.identity55.sha256);
add("all required fresh authority fields null",["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"].every(k=>i.authority[k]===null)&&t.enabled===false&&t.task===null&&t.current_control_review_pin===null&&t.activation_id===null&&t.approved_preparation_commit===null);
add("Root is independent current control reviewer",i.authority.expected_current_control_reviewer==="/root"&&t.expected_current_control_reviewer==="/root");
add("unchanged memory/time/CPU/stack resources",eq(i.resources,old.resources)&&eq(t.limits,JSON.parse(inputs.old_template).limits)&&t.runner_budget_seconds===750);
add("isolated main packet and full current-review alias",r.includes('BRANCH = "main"')&&w.includes('GITHUB_REF_NAME"]=="main"')&&i.authority.required_peer_alias===i.proposed_root+"/CURRENT_CONTROL_REVIEW.json"&&t.operative_peer_alias===i.authority.required_peer_alias);
add("source/genuine peer actual publication fixed",targets[0].source_review_publication==="1da0e97257a685a2923a57cf5beacd89b40be99b"&&targets[0].source_review_blob==="0109b020dd9a175d275d62242b7cfbc8220e0307");
let back=r;for(const e of inputs.runner_edits.slice().reverse())back=back.replace(e.after,e.before);add("runner whole inverse only listed11 groups",back===inputs.runner_preimage&&inputs.runner_edits.length===11);
const ls=w.split("\n");for(const e of inputs.workflow_edits){if(ls[e.line_index]!==e.after)throw Error("workflow span");ls[e.line_index]=e.before;}add("workflow whole inverse only listed11 lines",ls.join("\n")===inputs.workflow_preimage&&inputs.workflow_edits.length===11);
add("preserved interrupted accounting with no exact total",i.accounting.exact_total_seconds===null&&i.accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&i.accounting.unknown_historical_remainder==="UNQUANTIFIED"&&i.accounting.fresh_operative_ledger===null);
return{schema:"p196-native254-current-author-data-v1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),source_proof_rerun:false,old_control_suite_rerun:false,native:0,provider:0};

