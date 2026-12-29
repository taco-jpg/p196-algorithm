const x = load("FifteenActualRepairInputsDraft");
const checks = [];
const ck = (name, pass) => checks.push({check:name, pass:!!pass});
let replay = x.original.body;
for (const p of x.patches) { ck("unique_"+p.id, replay.split(p.before).length===2); replay=replay.replace(p.before,p.after); }
ck("exact_two_patch_reconstruction", x.patches.length===2 && replay===x.selected.body);
const header = s => { const a=s.indexOf("theorem actual196000_terminal100_fifteen_fifth"); const b=s.indexOf(" := by",a); if(a<0||b<0)throw Error("header boundary"); return s.slice(0,b); };
ck("entire_imports_options_public_full22_type_literal", header(x.original.body)===header(x.selected.body));
ck("unchanged_complete_audit_identity",x.audit.identity.git_blob==="c7da6bcb142b3cde64ce9dbc78e8dba23b9a101c");
ck("selected_goal_explicitly_before_intro",x.selected.body.indexOf(x.patches[0].after) >= 0);
ck("alias_normalization_only_existing_names",x.patches[1].after === x.patches[1].before.replace("[iterPairs","[rawG, r, v, u, iterPairs"));
ck("unchanged_axiom_print_and_namespace_tail",x.original.body.slice(x.original.body.indexOf("#print axioms"))===x.selected.body.slice(x.selected.body.indexOf("#print axioms")));
ck("no_added_admit_sorry_axiom_native_decide",!x.patches.some(p=>/\b(?:sorry|admit|axiom|native_decide)\b/.test(p.after)));
ck("actual_failure_binds_wrong_intro_and_width_alias",x.failure.body.includes("Nat → Nat : Type") && x.failure.body.includes("rawG 4 = columnSum g W 4"));
const result={schema:"p196.fifteen-actual-focused-proof-repair-first.v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,passed:checks.filter(c=>c.pass).length,total:checks.length,inputs:load("FifteenActualRepairInputsRecord"),selected_source:x.selected.identity,unchanged_audit:x.audit.identity,original_failure:x.failure.identity,qualification:"First static text comparison only. Source remains pending independent review and native compile/replay/full audit.",native:0,Lean_parser:0,accepted_repeats:0};
store("FifteenActualRepairFirstDraft",result);
