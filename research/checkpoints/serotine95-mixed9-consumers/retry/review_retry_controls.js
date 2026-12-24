/* Read-only static/metadata review. No Python, Lean, or workflow execution.
Inputs are source files and original immutable JSON records named in RETRY_CONTROL_REVIEW.json. */
function reviewRetry(d) {
  const checks=[];
  function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
  const stable=x=>JSON.stringify(x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))])):Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):x);
  const same=(x,y)=>stable(x)===stable(y);
  function fn(s,n){const m=new RegExp("^def "+n+"\\(","m").exec(s);if(!m)throw Error(n);const r=s.slice(m.index),e=/\n(?=def |if __name__)/.exec(r);return(e?r.slice(0,e.index):r).trimEnd();}
  for(const n of ["load_lock","bound_archive","restore_witness7","companion_paths","native_limits","checker_identity","run","official_checker","load_scope","preflight","strict_build_log","obtain","base","collect"])
    ck("unchanged "+n,fn(d.old,n)===fn(d.new,n));
  ck("capture byte-identical",d.capture===d.currentCapture);
  ck("fetched original record SHA256 bindings",d.hashes.every(x=>x.match));
  const r=fn(d.new,"recover_temporal"),p=fn(d.new,"post"),ready=fn(d.new,"require_native_ready");
  ck("Temporal recovery launches no native stage",!/\b(?:run|subprocess\.[A-Za-z_]+|official_checker)\s*\(/.test(r));
  ck("old Temporal receipt is copied rather than rewritten",r.includes('(EVIDENCE/name).write_bytes(bodies[name])')&&r.includes('receipt["source_commit"]==RETRY_HEAD'));
  ck("all original four identities compared",r.includes('assert original[field]==original_four[field]'));
  ck("only authentic original ledger write remains",(d.new.match(/ledger\.write_bytes\(/g)||[]).length===1&&!r.includes("ledger.write")&&fn(d.new,"restore").includes("ledger.write_bytes(ledger_bytes)"));
  ck("readiness authenticates original ledger, partial pins, and runtime",ready.includes('read_bytes()==(EVIDENCE/"restored-original-ledger.json").read_bytes()')&&ready.includes("check_compiled_only_targets()")&&ready.includes("check_reused_checker()"));
  ck("fresh repaired target must have no companion",ready.includes("companion_paths(FRESH_MODULE)"));
  ck("archive full-manifest hash retained",d.new.includes('bound_archive(raw,85,RETRY_HEAD)')&&d.new.includes('sha(bodies["artifact-bindings.json"])==RETRY_MANIFEST_SHA'));
  ck("exact two-module partial whitelist",d.new.includes("set(MODULES)=={FRESH_MODULE,*COMPILED_ONLY}"));
  for(const s of [
    'replay["requested_replay_count"]==len(MODULES) and replay["accepted_unchanged_count"]==0',
    'replay["incomplete_count"]==0 and replay["errors"]==[]',
    'set(replay["accepted_module_keys"])==set(MODULES)',
    'actual["phases"]["axioms"]["endpoint_entries_checked"]==len(ENDPOINTS)',
    'set(final_ledger)==set(previous)|set(MODULES)',
    'all(final_ledger[key]==value for key,value in previous.items())',
    'audit_binding["source_sha256"]==target["audit_sha256"]',
    'audit_binding["observed_axioms"]=={name:ax["observed_axioms"][name] for name in target["endpoints"]}'
  ])ck("retained post "+s,p.includes(s));
  ck("post rehashes partial files and prohibits their recompile",p.includes("partial=check_compiled_only_targets()")&&p.includes("strict_build_log(build_output,[*IMPORT_KEYS,WITNESS,TEMPORAL,*COMPILED_ONLY])"));
  ck("ten endpoints and three modules unchanged",d.scope.targets.length===3&&d.scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===10);
  ck("two unchanged partial source/audit specifications",same(d.scope.targets.slice(1),d.oldScope.targets.slice(1)));
  for(const f of ["module","source_path","audit_path","audit_sha256","endpoints","imports"])ck("fresh source retains "+f,same(d.scope.targets[0][f],d.oldScope.targets[0][f]));
  ck("reviewed EarlierWitness source repair pinned",d.scope.targets[0].source_sha256==="75d7214dcf9c493e4facb7b0da86f37c592e54b52c566b89270e5a96346d5e3a"&&d.scope.targets[0].source_origin==="7c460c07a37a89999d6ed3edff13b7eab92ae913");
  ck("original cache key and fail-closed miss",d.workflow.includes("-c6efd9326e06fa8deb3a9142b9ded727c92b08fb-51678466009-1")&&d.workflow.includes("fail-on-cache-miss: true"));
  ck("all native resource caps retained",(d.workflow.match(/ulimit -v 8388608/g)||[]).length===3&&(d.workflow.match(/ulimit -t 1200/g)||[]).length===3&&(d.workflow.match(/taskset -c/g)||[]).length===3);
  ck("original cache-save step succeeded",d.jobs.jobs.some(j=>j.steps.some(s=>s.name==="Run actions/cache/save@v4"&&s.conclusion==="success")));
  ck("85 preserved identities match complete original manifest",d.review.preserved_members.length===85&&Object.keys(d.manifest.files).length===84&&d.review.preserved_members.every(x=>x.name==="artifact-bindings.json"?x.sha256==="345e9303c9e5e6b0216f97ad4e64535dd8e554f63132aeadaf93f34fd8d7548e":x.sha256===d.manifest.files[x.name]));
  ck("original target cohort has no replay or axiom acceptance",d.report.status==="failed"&&!d.report.phases.kernel_replay&&!d.report.phases.axioms);
  ck("original accepted file identities expand by exactly Temporal",same(d.expanded.files,{...d.four.files,...d.temporal.files})&&same(d.expanded.accepted_keys,{...d.four.accepted_keys,[d.temporal.module]:d.temporal.actual_replay_key}));
  ck("original ledger excludes every target and Temporal",Object.keys(d.ledger).length===2&&d.scope.targets.every(t=>!(t.module in d.ledger))&&!(d.temporal.module in d.ledger));
  const targets=d.review.compiled_only_targets;
  ck("two compiled-only targets each bind seven companions",targets.length===2&&targets.every(t=>t.status==="COMPILED_ONLY_NOT_ACCEPTED"&&t.companions.length===7&&!t.official_target_replay&&!t.expanded_imported_audit&&t.companions.every(f=>d.manifest.files[f.name]===f.sha256)));
  const eligible=x=>same(x,targets);
  ck("positive exact partial metadata",eligible(targets));
  for(const kind of ["changed_companion","missing_companion","fresh_target_substitution","premature_acceptance"]){
    const x=JSON.parse(JSON.stringify(targets));
    if(kind==="changed_companion")x[0].companions[0].sha256="0".repeat(64);
    if(kind==="missing_companion")x[0].companions.pop();
    if(kind==="fresh_target_substitution")x[0].module=d.scope.targets[0].module;
    if(kind==="premature_acceptance")x[0].status="ACCEPTED";
    ck("reject "+kind,!eligible(x));
  }
  const fresh=d.scope.targets[0].module,esc=x=>x.replace(/\./g,"\\.");
  function validBuild(text){
    text=text.replace(/\x1b\[[0-?]*[ -/]*[@-~]/g,"");
    return targets.every(t=>!new RegExp("\\b(?:Built|Building)\\s+"+esc(t.module)+"(?:\\s|$)").test(text))&&
      (text.match(new RegExp("\\bBuilt\\s+"+esc(fresh)+"(?:\\s|$)","g"))||[]).length===1;
  }
  const good="Built "+fresh+"\n"+targets.map(t=>"Replayed "+t.module).join("\n");
  ck("positive fresh-only build transcript",validBuild(good));
  ck("reject partial recompile",!validBuild(good+"\nBuilt "+targets[0].module));
  ck("reject partial building",!validBuild(good+"\nBuilding "+targets[1].module));
  ck("reject absent fresh build",!validBuild("Replayed "+fresh));
  ck("reject duplicate fresh build",!validBuild(good+"\nBuilt "+fresh));
  return {status:"STATIC_SOURCE_AND_METADATA_PROBES_PASS",checks,python_execution:false,python_ast_parse:false,lean_native_execution:false,original_archive_binary_rehashed_here:false,original_archive_runtime_rehash_required:true,original_workflow_job_log_fetched:false};
}
