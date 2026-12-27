"use strict";
function verifyN4CompactCompanionFocusedPeer(I,U) {
 const checks=[],check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
 const ident=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const D=I.directory,F=Object.fromEntries(I.inverse.files.map(f=>[f.path,f]));
 const selector=F[D+"/compact_companion.py"],workflow=F[D+"/workflow.inactive.yml"],activation=F[D+"/run-activation.json"];
 for(const [k,row] of Object.entries(I.unchanged))check("frozen-runtime-"+k,eq(ident(row.body),row.record));
 let stages=0;
 for(const f of I.inverse.files){
  let text=f.before===null?"":f.before.body;
  if(f.before!==null)check("before-identity-"+f.path,eq(ident(text),f.before.record));
  for(const s of f.stages){check("position-"+(++stages),text.slice(s.position_utf16,s.position_utf16+s.before.length)===s.before);text=text.slice(0,s.position_utf16)+s.after+text.slice(s.position_utf16+s.before.length);}
  check("forward-"+f.path,text===f.after.body&&eq(ident(text),f.after.record));
  for(const s of [...f.stages].reverse()){if(text.slice(s.position_utf16,s.position_utf16+s.after.length)!==s.after)throw Error("reverse position");text=text.slice(0,s.position_utf16)+s.before+text.slice(s.position_utf16+s.after.length);}
  check("reverse-"+f.path,text===(f.before===null?"":f.before.body));
 }
 const s=selector.after.body,w=workflow.after.body,a=JSON.parse(activation.after.body),oldA=JSON.parse(activation.before.body);
 const host=I.unchanged.host.body,spec=JSON.parse(I.unchanged.spec.body),component=I.unchanged.component.body;
 check("three-pairs-thirteen-stages",I.inverse.files.length===3&&stages===13);
 check("baseline-frozen-host-component",I.unchanged.host.record.computed_git_blob==="f510460da9e85db9a31a61a0c7183eae51700035"&&I.unchanged.component.record.computed_git_blob==="a28b31b54072046def6b68ccf7a9bbf61a966e19");
 check("bootstrap-finding-closed",!/\bTRANSPORT\b/.test(s)&&!/^h = verified_module/m.test(s)&&s.includes("h = host.h"));
 const vf=t=>t.slice(t.indexOf("def verified_module("),t.indexOf("    return module\n",t.indexOf("def verified_module("))+18);
 check("literal-verified-loader",vf(s)===vf(host));
 check("verified-host-before-use",s.includes('host = verified_module(HERE / "n4_spatial_host.py", HOST,')&&s.indexOf("spec, spec_raw = host.load_spec()")>s.indexOf("host = verified_module"));
 check("successful-primary-first",s.includes('PRIMARY_UPLOAD_OUTCOME") == "success"')&&s.includes('PRIMARY_ARTIFACT_ID')&&s.includes('PRIMARY_ARTIFACT_DIGEST')&&w.indexOf("Select bounded companion")>w.indexOf("id: primary"));
 check("fixed-output-and-manifest-roots",s.includes('COMPANION_DIRECTORY = "p196-n4-spatial-retained329-companion"')&&spec.paths.output_directory==="p196-n4-spatial-retained329-evidence"&&s.includes('root_prefix = out.name + "/"'));
 check("whole-prefix-selection",s.includes('PREFIXES = ("source/", "metadata/", "receipts/", "child/context/", "child/evidence/")')&&s.includes('name == spec["paths"]["compact_archive"] or name.startswith(PREFIXES)'));
 check("no-recursive-carrier",s.includes('spec["paths"]["archive"] not in selected_names and spec["paths"]["partial"] not in selected_names')&&spec.paths.archive==="original/current329.zip");
 check("binding-all-three-byte-fields",s.includes('set(record) == {"bytes", "sha256", "computed_git_blob"}')&&s.includes('len(files) == binding["copied_files"]'));
 check("every-selected-member-rehashed",s.includes('host.file_record(path, files[name]["bytes"], tick=remaining)')&&s.includes('host.expected_record(record, files[name], "companion original member " + name)'));
 check("complete-primary-binding-retained",s.includes('selected[root_prefix + spec["paths"]["binding"]] = binding_record')&&s.includes('"complete_primary_member_table_is_included": True'));
 check("binding-still-unchanged",s.includes('host.expected_record(final_binding, binding_record, "unchanged original complete primary binding")'));
 check("literal-safe-upload-names",s.includes('re.fullmatch("[A-Za-z0-9_.@/-]+", name)')&&s.includes("host.safe_relative(name)")&&!s.includes('physical.append(str(out))'));
 check("complete-byte-and-file-caps",s.includes("MAX_SELECTED_BYTES = 1610612736")&&s.includes("MAX_FILES = 1024")&&s.includes("len(selected_names) + 2 <= MAX_FILES")&&s.includes("total + len(raw) <= MAX_SELECTED_BYTES"));
 check("bounded-json-time-and-no-truncation",s.includes("MAX_JSON_BYTES = 8388608")&&s.includes("MAX_WALL_SECONDS = 240")&&s.includes('"no_truncation": True')&&s.includes('"COMPANION_OMITTED"'));
 const bindingFields=["status","source_commit","run_id","attempt","request_counts_known","request_counts","custody_errors","unverified_diagnostic_files","fallback_upload_paths","parent_current329_artifact","whole_current329_member","whole_current329_verified","retained_compact320_member","retained_compact320_verified","historical_compact320_artifact","native_acceptance_claimed_by_collector","collector_provider_requests","collector_native_processes","selected_scope","files","copied_files","retained_compact320_record","observed_attempt","observed_fresh2_acceptance"];
 const collect=host.slice(host.indexOf("def collect("),host.indexOf("\ndef main(",host.indexOf("def collect(")));
 check("all-binding-fields-have-producer",bindingFields.every(k=>collect.includes('"'+k+'":')));
 check("exact-complete-current329-producer",s.includes('"p196-n4-spatial-retained329-complete-custody-v1"')&&s.includes('"COMPLETE_OUTPUT_INVENTORY"')&&s.includes('binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}'));
 check("single-original-request-counts",s.includes('"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1,')&&s.includes('"parent_storage_transfers": 1'));
 check("source-and-execution-joins",s.includes('all(result[k] == source[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))')&&s.includes('result["job_id"] == job["job_id"]'));
 check("original-current329-authentication",s.includes('validation["authenticated_regular_files"] == 440')&&s.includes('validation["current329_native_outputs_installed"] == 0')&&host.includes('"current329_native_outputs_installed": 0'));
 check("compact-all-three-record-joins",s.includes('validation["retained_compact_record"]')&&s.includes('host.expected_record(host.projected(record), compact_record, "original compact byte correspondence")')&&host.includes('"retained_compact_record":'));
 check("all-source-snapshots-retained",s.includes('for path, expected in source["source_records"].items():')&&s.includes('host.expected_record(files[name], expected, "original source snapshot " + path)'));
 check("optional-receipts-exact-original-pointers",s.includes('expected = binding[observed_field]')&&s.includes('need(name in selected_names and expected == files[name]')&&s.includes('need(name not in files,'));
 check("attempt-and-acceptance-producer-schemas",component.includes('"p196-compact25-two-fresh-attempt-v1"')&&component.includes('"p196-compact25-two-fresh-scoped-acceptance-v1"')&&s.includes('"p196-compact25-two-fresh-attempt-v1"')&&s.includes('"p196-compact25-two-fresh-scoped-acceptance-v1"'));
 check("success-remains-reported-pending-review",s.includes('"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW"')&&s.includes('"native_acceptance_claimed_by_selector": False'));
 check("failed-outcome-retained",s.includes('"FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"')&&s.includes('"HOST_FAILED; retained original receipts do not override that outcome"')&&s.includes('result["failure"] is not None'));
 check("exact-full16-scope-preserved",spec.counts.explicit_arguments===16&&spec.counts.native_stages===6&&s.includes('"native_scope": spec["component"]["unchanged_scope"]'));
 check("no-native-network-or-copy-route",!/\b(?:subprocess|requests|urllib|urlopen|shutil)\b|os\.(?:system|link|rename|replace|unlink)\(/.test(s)&&s.includes('"copies": 0, "hardlinks": 0'));
 check("manifest-only-new-file",s.includes('manifest_record = host.new_bytes(manifest_path, raw, companion, readonly=True)')&&s.includes('need(not companion.exists() and not companion.is_symlink()'));
 check("exact-multiline-upload-paths",s.includes('"paths": "\\n".join(physical)')&&s.includes('key + "<<" + delimiter + "\\n" + value + "\\n" + delimiter')&&w.includes('path: \u0024{{ steps.compact.outputs.paths }}'));
 check("only-safe-step-output-append",s.includes('os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW')&&s.includes('need((before.st_dev, before.st_ino) == (opened.st_dev, opened.st_ino)'));
 check("two-optional-five-minute-steps",(w.match(/continue-on-error: true/g)||[]).length===2&&(w.match(/timeout-minutes: 5\n/g)||[]).length===2);
 check("secondary-upload-guarded",w.includes("steps.primary.outcome == 'success' && steps.compact.outputs.selected == 'true'")&&w.includes("name: n4-spatial-compact329-"));
 check("primary-full-paths-unchanged",w.includes("p196-n4-spatial-retained329-evidence\n")&&w.includes("p196-original18-standalone\n")&&w.includes("p196-fresh2-compact25-input\n"));
 check("workflow-pins-selected-selector-twice",(w.match(new RegExp(selector.after.record.computed_git_blob,"g"))||[]).length===2);
 const changed=Object.keys(a).filter(k=>!eq(a[k],oldA[k]));
 check("activation-only-workflow-propagation",eq(changed,["workflow_git_blob"])&&a.workflow_git_blob===workflow.after.record.computed_git_blob);
 check("activation-remains-unbound",["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"].every(k=>a[k]===null)&&a.state==="INACTIVE_SOURCE_ONLY");
 check("existing-job-metadata-hash-joined",s.includes('host.expected_record(jobs_record, files[jobs_name], "original job metadata for optional deadline")')&&s.includes('jobs["total_count"] == 1 and len(jobs["jobs"]) == 1'));
 check("existing-job-start-identity",s.includes('job_meta["head_sha"] == current["source_commit"] and job_meta["run_id"] == current["run_id"]')&&s.includes('job_meta["name"] == spec["workflow"]["job_name"]'));
 check("optional-steps-share-unchanged-sixty-minute-job",s.includes('job_started = datetime.fromisoformat(job_meta["started_at"].replace("Z", "+00:00")).timestamp()')&&s.includes('0 <= job_elapsed and 3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60')&&w.includes('timeout-minutes: 60\n'));
 check("no-previous-suite-or-execution",I.old_suite_reproductions===0&&I.native_actions===0&&I.provider_requests===0);
 return {schema:"p196-n4-spatial-retained329-companion-focused-peer-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,
 selected:{selector:selector.after.record,workflow:workflow.after.record,activation:activation.after.record},
 baseline_peer:"5d88593dd06d44776b189c35588a64429992b3c0",
 resolved_finding:"Deleted only the unused module-level bootstrap that referenced undefined TRANSPORT. Literal verified_module remains.",
 limits:{bytes:1610612736,files:1024,selector_cooperative_seconds:240,each_optional_step_minutes:5},
 qualification:"Source/inverse/producer-interface review only. No Python, selector, host, native, archive or provider execution. Actual compact output and its future consumer admission remain unobserved."};
}
