
function retryClone(x) { return JSON.parse(JSON.stringify(x)); }
function retryJson(x) { return JSON.stringify(x, null, 2) + "\n"; }
function retryDiff(a, b, path) {
  path = path || [];
  if (JSON.stringify(a) === JSON.stringify(b)) return [];
  if (a && b && typeof a === "object" && typeof b === "object" && !Array.isArray(a) && !Array.isArray(b)) {
    return [...new Set([...Object.keys(a), ...Object.keys(b)])].flatMap(k => {
      const ap = Object.prototype.hasOwnProperty.call(a, k), bp = Object.prototype.hasOwnProperty.call(b, k);
      if (!ap || !bp) return [{path:path.concat(k), before_present:ap, after_present:bp, before:ap?a[k]:null, after:bp?b[k]:null}];
      return retryDiff(a[k], b[k], path.concat(k));
    });
  }
  return [{path, before_present:true, after_present:true, before:a, after:b}];
}
function retryApply(value, patches, inverse) {
  let out = retryClone(value);
  for (const p of inverse ? [...patches].reverse() : patches) {
    const present = inverse ? p.before_present : p.after_present, next = inverse ? p.before : p.after;
    if (!p.path.length) { out = retryClone(next); continue; }
    let target = out;
    for (const k of p.path.slice(0,-1)) target = target[k];
    const last = p.path[p.path.length-1];
    if (present) target[last] = retryClone(next); else delete target[last];
  }
  return out;
}
function buildOuterR1(cfg, base, records, H, historicalMetadata, previous) {
  let b = buildPreparation(cfg, base, records, H);
  const inheritedChecks = verifyPreparation(cfg, base, b, records, H);
  b = completeDocuments(cfg, base, b, records, H, inheritedChecks, historicalMetadata);
  const checks = [], check = (id, pass, detail) => { checks.push({id,status:pass?"PASS":"FAIL",detail}); if(!pass) throw Error(id); };
  const oldController = previous.controller, current = b.files[cfg.controller];
  const oldDescriptor = previous.descriptor;
  const before = 'TARGET_DESCRIPTOR_SHA="' + oldDescriptor + '"', after = 'TARGET_DESCRIPTOR_SHA="' + b.descriptor + '"';
  check("controller.single_descriptor_occurrence",oldController.split(before).length===2,"The exact prior target descriptor literal has one occurrence.");
  const inventoryPattern = / "FULL_TYPE_INVENTORY\.json": \{\n  "bytes": \d+,\n  "sha256": "[0-9a-f]{64}"\n \}/;
  const inventoryBefore = oldController.match(inventoryPattern)?.[0], inventoryAfter = current.match(inventoryPattern)?.[0];
  check("controller.inventory_pin",typeof inventoryBefore==="string" && typeof inventoryAfter==="string","The repaired existential binder changes the full-type inventory bytes and hash.");
  check("controller.forward",oldController.replace(before,after).replace(inventoryBefore,inventoryAfter)===current,"Whole retry controller equals the descriptor and full-type inventory binding replacements.");
  check("controller.inverse",current.replace(inventoryAfter,inventoryBefore).replace(after,before)===oldController,"The complete retired controller is recovered.");
  check("workflow.exact",b.files[cfg.workflow]===previous.workflow,"The same inactive template and future branch are preserved.");
  const oldRegions=pythonRegions(oldController), newRegions=pythonRegions(current), regionNames=Object.keys(oldRegions);
  check("regions.inventory",JSON.stringify(regionNames)===JSON.stringify(Object.keys(newRegions)),"No callable is introduced or removed.");
  const regions=regionNames.map(name=>{
    check("region."+name,oldRegions[name]===newRegions[name],"Whole executable region preserved byte-for-byte.");
    return {name,unchanged:true,before:H.pin(oldRegions[name]),after:H.pin(newRegions[name])};
  });
  check("counts.exact",b.scope.new_module_count===2&&b.scope.new_endpoint_count===6&&b.scope.new_native_stages===6&&b.scope.old_module_count===1,"Two still-unaccepted modules, six complete APIs, six stages, one accepted Foundation.");
  check("approvals.reset",b.scope.status==="UNFROZEN"&&b.scope.root_control_review===null&&b.scope.independent_control_review===null&&b.scope.activation_base===null,"Prior controls are provenance only; new approval remains unset.");
  check("global.bytes.exact",records[1].source.content===previous.globalSource&&records[1].audit.content===previous.globalAudit,"Global proof and audit bytes were unattempted and remain unchanged.");
  check("prior.partition",previous.acceptedModules===0&&previous.globalStatus==="UNATTEMPTED","The failed first compile accepted neither module.");
  check("no.old.reexecution",b.scope.old_builds===0&&b.scope.old_replays===0,"Only original Foundation objects are restored.");
  const beforeScope=JSON.parse(previous.scope), patches=retryDiff(beforeScope,b.scope);
  check("scope.forward",retryJson(retryApply(beforeScope,patches,false))===b.files["scope.json"],"Exact retired scope to inactive retry scope.");
  check("scope.inverse",retryJson(retryApply(b.scope,patches,true))===previous.scope,"Complete retired frozen scope is recoverable.");
  const role = (path,text) => ({path,...H.pin(text)});
  b.files["R1_CONTROL_DELTA.json"]=retryJson({
    schema:"p196-r126-outer-one-r1-control-delta-v1",
    baseline_commit:previous.commit,baseline_reviewed_commit:previous.reviewedCommit,
    prior_genuine_control_review:previous.peer,
    controller:{path:cfg.prefix+"/"+cfg.controller,before:H.pin(oldController),after:H.pin(current),
      patches:[{label:"Exact repaired source/audit/review descriptor",before,after},{label:"Exact complete repaired full-type inventory binding",before:inventoryBefore,after:inventoryAfter}],forward_exact:true,inverse_exact:true},
    workflow:{path:cfg.prefix+"/"+cfg.workflow,before:H.pin(previous.workflow),after:H.pin(b.files[cfg.workflow]),patches:[],unchanged:true},
    whole_callable_regions:regions, unchanged_region_count:regions.length,
    original_foundation_restoration_changed:false,native_limits_changed:false,native_engine_changed:false,
    full_type_reader_changed:false,counts:{new_modules:2,full_endpoints:6,new_native_stages:6,old_modules:1}
  });
  b.files["R1_SCOPE_DELTA.json"]=retryJson({
    schema:"p196-r126-outer-one-r1-scope-delta-v1",baseline_commit:previous.commit,
    before:H.pin(previous.scope),after:H.pin(b.files["scope.json"]),before_value:beforeScope,after_value:b.scope,patches,
    forward_exact:true,inverse_exact:true
  });
  b.files["R1_BASELINE_BINDINGS.json"]=retryJson({
    schema:"p196-r126-outer-one-r1-baseline-bindings-v1",
    retired_snapshot:previous.commit,retired_tree:previous.tree,
    previous_executable_snapshot:previous.reviewedCommit,
    controller:role(cfg.prefix+"/"+cfg.controller,oldController),workflow:role(cfg.prefix+"/"+cfg.workflow,previous.workflow),
    scope:role(cfg.prefix+"/scope.json",previous.scope),genuine_control_review:previous.peer,
    failure:previous.failure,accepted_modules:0,global_status:"UNATTEMPTED",
    original_failure_bodies_fetched:false,source_math_review_repeated:false,
    preparation_branch:cfg.prep_branch,activation_branch:cfg.activation_branch
  });
  b.files["R1_SOURCE_LINEAGE.json"]=retryJson({
    schema:"p196-r126-outer-one-r1-source-lineage-v1",
    prior_pair:"11b45a39ac476ffb78569d2365d3e82d25ac0bd6",
    current_pairs:records.map(r=>({module:r.module,pair:r.pair,source_origin:r.sourceOriginPath,audit_origin:r.auditOriginPath,
      source:H.pin(r.source.content),audit:H.pin(r.audit.content),review:{commit:r.reviewCommit,path:r.reviewPath,...H.pin(r.review.content)}})),
    outer_one_changes:"Author-owned first-compile repairs; exact paired source and full audit are bound by the genuine reviewer.",
    global_source_audit_unchanged:true,source_native_status:"PENDING",new_native_attempts:0,
    no_accepted_source_reexecution:true,reader_unchanged:true
  });
  b.files["R1_AUTHOR_CHECKS.json"]=retryJson({
    schema:"p196-r126-outer-one-r1-author-checks-v1",checks_passed:checks.length,checks_failed:0,checks,
    separately_reexecuted_generic_checks:inheritedChecks.checks_passed,
    native_calls:0,original_log_or_artifact_calls:0,validator_calls:0
  });
  b.retryChecks={checks_passed:checks.length,checks_failed:0,checks};
  return b;
}
