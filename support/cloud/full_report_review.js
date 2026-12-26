return function validateOriginalFullReport(report, expected) {
  const checks = [];
  const add = (name, ok, observed) => checks.push({name, pass:ok === true, ...(observed === undefined ? {} : {observed})});
  const canonical = value => {
    if (value === null || typeof value !== "object") return JSON.stringify(value);
    if (Array.isArray(value)) return "[" + value.map(canonical).join(",") + "]";
    return "{" + Object.keys(value).sort().map(k=>JSON.stringify(k)+":"+canonical(value[k])).join(",") + "}";
  };
  const same = (a,b) => canonical(a) === canonical(b);
  const exactSet = (a,b) => Array.isArray(a) && a.length === b.length && new Set(a).size === a.length && same([...a].sort(),[...b].sort());
  add("object report", !!report && typeof report === "object" && !Array.isArray(report));
  if (!checks[0].pass) return {scope:"REPORT_ONLY_NOT_NATIVE_ACCEPTANCE",checks,pass:false};
  add("completed full report", report.schema === 1 && report.mode === "full" && report.base === null && report.status === "passed" && same(report.errors, []));
  add("unchanged original source commit", report.source_commit === expected.source_commit);
  for (const key of ["source_modules_sha256","registry_sha256","toolchain","source_tree_sha256","verification_script_sha256","verification_support_sha256","allowed_axioms"])
    add("exact original "+key, same(report[key], expected[key]));
  const mods = Object.keys(expected.source_modules_sha256).sort();
  add("7202 original modules", mods.length === 7202 && Object.keys(report.source_modules_sha256 || {}).length === 7202);
  add("647 projects and 13105 endpoint entries", report.registered_projects === 647 && report.registered_endpoint_entries === 13105);
  add("complete requested build set", exactSet(report.requested_build_modules, mods));
  add("complete four phases", !!report.phases && exactSet(Object.keys(report.phases), ["rules","build","kernel_replay","axioms"]));
  const phases = report.phases || {};
  add("source rules passed", phases.rules?.status === "passed" && same(phases.rules.errors, []));
  add("original build passed", phases.build?.status === "passed" && phases.build.returncode === 0 && phases.build.selected_module_count === 7202);
  const replay = phases.kernel_replay || {};
  add("official replay coverage complete", replay.status === "passed" && replay.module_count === 7202 && replay.batch_size === 1 && report.kernel_replay_batch_size === 1 && replay.incomplete_count === 0 && same(replay.errors, []));
  add("replay work partition", Number.isInteger(replay.accepted_unchanged_count) && replay.accepted_unchanged_count >= 0 && Number.isInteger(replay.requested_replay_count) && replay.requested_replay_count >= 0 && replay.accepted_unchanged_count + replay.requested_replay_count === 7202);
  const keys = replay.accepted_module_keys || {};
  add("every current module has an accepted identity", exactSet(Object.keys(keys), mods) && Object.values(keys).every(k=>typeof k === "string" && /^[0-9a-f]{64}$/.test(k)));
  add("axiom phase complete", phases.axioms?.status === "passed" && phases.axioms.endpoint_entries_checked === 13105 && same(phases.axioms.errors, []));
  const audits = report.endpoint_audits || {};
  const projectNames = report.requested_audit_projects;
  add("647 requested projects and audit observations confined to that scope", Array.isArray(projectNames) && projectNames.length === 647 && new Set(projectNames).size === 647 && projectNames.every(n=>typeof n === "string") && Object.keys(audits).length <= 647 && Object.keys(audits).every(n=>projectNames.includes(n)));
  let requested = 0, validAudit = true;
  const allowed = new Set(["Classical.choice","Quot.sound","propext"]);
  for (const value of Object.values(audits)) {
    const req = value?.requested, observed = value?.observed_axioms;
    if (!Array.isArray(req) || req.length === 0 || !observed || typeof observed !== "object" || Array.isArray(observed)) {validAudit=false; continue;}
    requested += req.length;
    for (const ep of req) if (typeof ep !== "string" || !Array.isArray(observed[ep]) || !observed[ep].every(ax=>allowed.has(ax))) validAudit=false;
    for (const axioms of Object.values(observed)) if (!Array.isArray(axioms) || !axioms.every(ax=>typeof ax === "string" && ax.length > 0)) validAudit=false;
  }
  add("all13105 requested endpoint observations use allowed axioms", validAudit && requested === 13105, {requested_entries:requested,projects:Object.keys(audits).length});
  return {scope:"REPORT_ONLY_NOT_NATIVE_ACCEPTANCE",pass:checks.every(c=>c.pass),checks,still_required:["original provider success and exact controller/attempt","complete original artifact and log custody","actual phase returncode and cleanup","source and runtime before/after guard","exact registry-to-endpoint correspondence","independent source-bound cache provenance for reused replay keys"]};
};