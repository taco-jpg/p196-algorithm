function buildExistingGit4(I,H) {
 let text=I.baseline,frames=[];
 const one=(before,after,label)=>{if(before===after||text.split(before).length!==2)throw Error("Unique git4 frame "+label);const prior=text;text=text.replace(before,after);if(text.replace(after,before)!==prior)throw Error("Inverse git4 "+label);frames.push({label,before,after});};
 const json=x=>JSON.stringify(x),mods=I.plan.module_order;
 if(mods.length!==4)throw Error("Four existing modules");
 one('"""Prepared data-only restore for two already accepted, immutable Git members.','"""Prepared data-only restore for four already accepted, immutable Git members.',"fixed four description");
 const oldModules=text.match(/MODULES = \([\s\S]*?\n\)/)[0];one(oldModules,"MODULES = (\n"+mods.map(m=>"    "+json(m)+",").join("\n")+"\n)","fixed module tuple");
 one("MAX_OBJECT_BYTES = 2097152","MAX_OBJECT_BYTES = 4194304","exact accepted4MiB object transport cap");
 one(text.match(/^PLAN_PIN = .+$/m)[0],"PLAN_PIN = "+json(H(I.plan_text)),"actual existing4 plan pin");
 one(text.match(/^UNION_PIN = .+$/m)[0],"UNION_PIN = "+json(H(I.union_text)),"actual intermediate98 union pin");
 one('plan = read_pinned(here / "EXTRA_PROVIDER_RESTORATION_PLAN.json", PLAN_PIN)','plan = read_pinned(here / "EXTRA_EXISTING_GIT4_PLAN.json", PLAN_PIN)',"current plan filename");
 one('union = read_pinned(here / "PROVIDER_UNION93.json", UNION_PIN)','union = read_pinned(here / "PROVIDER_UNION98.json", UNION_PIN)',"intermediate union filename");
 one('require(plan["schema"] == "p196-eight-existing-git2-restoration-plan-v1", "Plan schema")',
  'require(plan["schema"] == "p196-five104-existing-git4-restoration-plan-v1" and\n        plan["status"] == "VERIFIED_EXISTING_GIT_MEMBERS", "Ready existing4 plan")\n    require(plan["module_order"] == list(MODULES) and plan["complete_union_pin"] == UNION_PIN, "Exact module/union binding")\n    require(plan["limits"] == {"max_object_bytes": MAX_OBJECT_BYTES,\n        "max_metadata_bytes": MAX_METADATA_BYTES, "max_total_bytes": MAX_TOTAL_BYTES}, "Exact transport caps")',"current ready schema");
 one('require(plan["provider_count_before"] == 91 and plan["provider_count_after"] == 93, "Provider counts")',
  'require(plan["provider_count_before"] == 94 and plan["provider_count_after"] == 98 and\n        plan["source_object_files_before"] == 188 and plan["source_object_files_added"] == 8 and\n        plan["source_object_files_after"] == 196, "Exact94 plus4 boundary")',"94 to98 counts");
 one('require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] == 0, "No request or replay")',
  'require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] == plan["native_processes"] ==\n        plan["canonical_keys_created"] == plan["trace_files_created"] == plan["ref_mutations"] == 0, "Data-only plan")',"explicit no process authority");
 one('require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 91, "Base91 not restored")',
  'require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 94 and\n        base_result["source_object_files"] == 188 and base_result["ref_mutations"] == 0, "Base94 not restored")',"exact actual94 readiness");
 one('    base = base_result["providers"]\n',
  '    base = base_result["providers"]\n    original94 = read_pinned(here / "PROVIDER_UNION94.json", plan["base_union_pin"])\n    require(original94["provider_count"] == 94 and original94["source_object_files"] == 188, "Complete original94 union")\n    require(union["base_union_pin"] == plan["base_union_pin"] and\n        union["providers"][:94] == original94["providers"] and union["order"][:94] == original94["order"], "Literal94 union prefix")\n',"complete original94 rows and pin");
 one('require(len(rows) == len(by) == union["provider_count"] == 93, "Union size")','require(len(rows) == len(by) == union["provider_count"] == 98 and union["source_object_files"] == 196, "Union98 size")',"union98 complete size");
 one('require(len(base) == 91 and set(base) == set(union["order"][:91]), "Exact base91 membership")','require(len(base) == 94 and set(base) == set(union["order"][:94]), "Exact base94 membership")',"literal94 membership");
 one('require(union["order"][91:] == list(MODULES), "Exact extra order")','require(union["order"][94:] == list(MODULES), "Exact four extra order")',"four extra order");
 one('        require(module in by, "Missing base provider")','        require(module in by and old["imports"] == by[module]["imports"], "Exact base94 imports")',"base import invariance");
 one('"Base91 substitution"','"Base94 substitution"',"base pin diagnostic");
 one('by[module]["restoration"] == "existing_git_original"','by[module]["restoration"] == "existing_git4"',"current restoration identity");
 one('        require(record["explicit_imported_types"] == len(record["endpoints"]) == 2, "Two original full endpoints")',
  '        require(record["endpoints"] == p["endpoints"] == p["full_type"]["endpoints"] and\n            record["explicit_imported_types"] == len(record["endpoints"]), "All original endpoints")\n        require(set(p["full_type"]["full_public_types"]) == set(record["endpoints"]) and\n            p["full_type"]["full_public_types"] == p["full_type"]["full_expanded_types"], "Complete original full-type equality")',"actual per-module endpoint vectors");
 one('            stage = parse(raw)\n','            stage = parse(raw)\n            saved = [row for row in p["saved_stage_records"] if row["kind"] == kind]\n            require(len(saved) == 1, "Unique saved original stage")\n            expected_stage = dict(saved[0])\n            if "name" in expected_stage:\n                require(expected_stage.pop("name") == receipt["name"], "Saved receipt name metadata")\n            require(stage == expected_stage, "Complete original stage equality")\n',"whole saved stages");
 one('        installed["imports"] = imports\n','        installed["imports"] = imports\n        installed["restoration"] = "existing_git4"\n        installed["accepted_key"] = None\n        installed["acceptance_kind"] = "ORIGINAL_STANDALONE_ACCEPTANCE_EXISTING_GIT"\n',"preserved standalone result authority");
 one('result = {"status": "VERIFIED_EXISTING_GIT2_DATA_ONLY", "providers": output, "base_provider_count": 91,\n        "extra_provider_count": 2, "provider_count": 93, "source_object_files": 4,',
  'result = {"status": "VERIFIED_EXISTING_GIT4_DATA_ONLY", "providers": output, "base_provider_count": 94,\n        "extra_provider_count": 4, "provider_count": 98, "source_object_files": 8,',"current data-only result");
 one('evidence / "EXTRA_EXISTING_GIT2_RESULT.json"','evidence / "EXTRA_EXISTING_GIT4_RESULT.json"',"current result file");
 let inverse=text;for(const f of [...frames].reverse()){if(inverse.split(f.after).length!==2)throw Error("Complete inverse "+f.label);inverse=inverse.replace(f.after,f.before);}
 if(inverse!==I.baseline)throw Error("Whole git4 inverse");
 return {source:text,frames,baseline_pin:H(I.baseline),source_pin:H(text)};
}
