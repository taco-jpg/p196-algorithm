function buildQuietGapController(base,donor,input,assignment){
let s=base;const operations=[];
function replace(label,before,after){const at=s.indexOf(before);if(at<0||s.indexOf(before,at+1)>=0)throw Error("Unique replacement failed: "+label);operations.push({label,offset_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);}
function setGlobal(n,statement){replace("global:"+n,assignment(s,n).statement,statement);}
function defs(t){const a=t.split("\n"),d={};for(let i=0;i<a.length;i++){const z=a[i].match(/^def ([A-Za-z_]\w*)\(/);if(!z)continue;let j=i+1;for(;j<a.length;j++)if(a[j]&&!/^\s|^#/.test(a[j]))break;d[z[1]]=a.slice(i,j).join("\n");}return d;}
const old=defs(base),dd=defs(donor),c=input.config;
const jsonGlobal=(n,v)=>n+" = json.loads("+JSON.stringify(JSON.stringify(v))+")";
replace("module description",base.slice(base.indexOf('"""'),base.indexOf('"""',base.indexOf('"""')+3)+3),'"""One fresh QuietGapParentObstruction source over eighteen exact accepted copies.\nRoot alone reviews, freezes, activates and creates the original binding.\nThe complete source-author driver retains five full types and five ordered axiom reports.\nAll accepted qualification records, runtime limits and native entry guards remain fixed.\nFinite entry cutoff applies; no completion or all-time P196 conclusion is asserted.\n"""');
setGlobal("PREFIX","PREFIX = "+JSON.stringify(c.prefix));
setGlobal("ROOT",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(c.stem+"-")+' + RUN)');
setGlobal("CLAIM_MARKER","CLAIM_MARKER = "+JSON.stringify(c.marker));
setGlobal("TARGET_SOURCES","TARGET_SOURCES = ("+JSON.stringify(input.specs[0].source.git_blob)+",)");
setGlobal("ROOT_ADMISSION_BEGIN","ROOT_ADMISSION_BEGIN = "+JSON.stringify("<!-- "+c.admission+" -->"));
setGlobal("ROOT_ADMISSION_END","ROOT_ADMISSION_END = "+JSON.stringify("<!-- /"+c.admission+" -->"));
setGlobal("EXCLUDED_PRIOR_SOURCES","EXCLUDED_PRIOR_SOURCES = ("+input.excluded.map(JSON.stringify).join(", ")+")");
for(const n of ["TARGET_SPECS","TYPED_DRIVER_SPECS","SOURCE_REVIEW"])setGlobal(n,jsonGlobal(n,n==="TARGET_SPECS"?input.specs:n==="TYPED_DRIVER_SPECS"?input.drivers:input.source_review));
for(const n of ["PROVIDER_SPECS","COPY_AUTHORITIES","COPY_RUNTIME"])setGlobal(n,assignment(donor,n).statement);
const removeGlobals=input.remove_globals.concat(["MOD11_COPY_VALIDATED","HISTORY_COPY_VALIDATED","D434_COPY_VALIDATED","PART01_COPY_VALIDATED","PART02_COPY_VALIDATED","SAFE_COPY_VALIDATED","H10_UTF8_CACHE"]);
for(const n of removeGlobals)replace("remove-unselected-global:"+n,"\n"+assignment(s,n).statement+"\n","\n");
const donorGlobals=["WEIGHTED_PROVIDER_SPECS","WEIGHTED_NATIVE_EVIDENCE_PINS","WEIGHTED_TRANSPORT_EVIDENCE_PINS","WEIGHTED_TRANSPORT_EXPECTATIONS","FACTOR_PROVIDER","FACTOR_EVIDENCE_PINS","FACTOR_TRANSPORT_CONTROLLER","COLLISION_PROVIDER_SPECS","COLLISION_COPIED_PROVIDERS","CURRENT17_COPIED_PROVIDERS","CURRENT17_EVIDENCE_PINS","CURRENT17_NATIVE_EXPECTATIONS","CURRENT17_EXPECTED_RUNTIME","CURRENT17_BASE_PROVIDER_IDENTITY","CURRENT17_CONSUMED_TIMEOUT_SPEC","COLLISION_EVIDENCE_PINS","COLLISION_TRANSPORT_EVIDENCE_PINS","COLLISION_TRANSPORT_EXPECTATIONS"];
setGlobal("COMPILED_PROVIDER_SPECS",donorGlobals.map(n=>assignment(donor,n).statement).join("\n")+'\nCOMPILED_PROVIDER_SPECS = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS[:1] + CURRENT17_COPIED_PROVIDERS[1:]');
const removeFunctions=["validate_mod11_original_pass","validate_history_original_pass","validate_d434_original_pass","validate_h10_original_evidence","validate_part01_original_pass","validate_h10_current14_original_records","validate_h10_current14_physical_copy","validate_part02_original_pass","validate_safe_ancestry_original_pass"];
for(const n of removeFunctions)replace("remove-unselected-validator:"+n,old[n],"");
const donorFunctions=["validate_accepted_weighted_originals","validate_accepted_weighted_transports","validate_accepted_factor","validate_accepted_collision_originals","validate_accepted_collision_transports","validate_accepted_current17_copies"];
const historyStart='    for provider, validator in ((MOD11_PROVIDER_SPEC, validate_mod11_original_pass),';
let legacy=dd.validate_legacy_copy_catalog;
const hs=legacy.indexOf(historyStart),he=legacy.indexOf("    proof_edges = ",hs);if(hs<0||he<0)throw Error("Donor legacy history span");
legacy=legacy.slice(0,hs)+legacy.slice(he);
legacy=legacy.replace("P196_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_EXACT_COPY_CONTEXT_V1","P196_QUIET_GAP_PARENT_OBSTRUCTION_CURRENT18_EXACT_COPY_CONTEXT_V1").replace('PROVIDERS["count"] != 24','PROVIDERS["count"] != 18').replace('PROVIDERS["required_union"] != 24','PROVIDERS["required_union"] != 18').replace("exact current twelve plus twelve qualified copied pairs","exact current twelve plus six qualified copied pairs").replace("len(available) != 24 or len(proof_edges) != 15","len(available) != 18 or len(proof_edges) != 8").replace("Exact twenty-four-provider source/object closure differs","Exact eighteen-provider source/object closure differs");
replace("canonical12+selected6-qualification",old.validate_legacy_copy_catalog,donorFunctions.map(n=>dd[n]).join("\n")+legacy);
let hydrate=dd.hydrate_providers;const bh=hydrate.indexOf(historyStart),eh=hydrate.indexOf("    if len(PROVIDER_PINS)",bh);if(bh<0||eh<0)throw Error("Donor hydration history span");
hydrate=hydrate.slice(0,bh)+hydrate.slice(eh);
hydrate=hydrate.replace("len(PROVIDER_PINS) != 24 or len(INITIAL_PROVIDER_MODULES) != 24","len(PROVIDER_PINS) != 18 or len(INITIAL_PROVIDER_MODULES) != 18").replace("Exact canonical twelve plus twelve accepted proof copies","Exact canonical twelve plus six accepted proof copies").replace("ORIGINAL196_GAP_BAD_ATTACHMENT_KEYED_CURRENT24_PROVIDER_CONTEXT_V1","ORIGINAL196_QUIET_GAP_PARENT_OBSTRUCTION_CURRENT18_PROVIDER_CONTEXT_V1").replace('"owned_actual_PASS": 12','"owned_actual_PASS": 6').replace('        "safe_original_and_physical_evidence": SAFE_EVIDENCE_PINS,\n',"");
replace("hydrate-exact18",old.hydrate_providers,hydrate);
let pre=old.preflight;const ps=pre.indexOf(historyStart),pe=pre.indexOf("    all_providers = ",ps);if(ps<0||pe<0)throw Error("Preflight qualifier span");
pre=pre.slice(0,ps)+'    if len(available) != 18:\n        raise RuntimeError("All eighteen exact accepted prerequisites are required")\n'+pre.slice(pe);
const changes=[
["TWO_FRESH_PADDING_AND_QUIET_GAP_EXACT_CURRENT16_NO_REPLAY","ONE_FRESH_QUIET_GAP_PARENT_OBSTRUCTION_CURRENT18_NO_REPLAY"],
["Exact two-source closed padding review differs","Exact closed QuietGapParentObstruction source review differs"],
["Exact two reviewed padding source catalog","Exact one reviewed QuietGapParentObstruction source catalog"],
["Exact sixteen original accepted copied-provider catalog","Exact eighteen original accepted copied-provider catalog"],
["len(TARGETS) != 2 or len(TARGET_SPECS) != 2","len(TARGETS) != 1 or len(TARGET_SPECS) != 1"],
["Exactly two independent padding sources are selected","Exactly one fresh QuietGapParentObstruction source is selected"],
['CATALOG["audit_vector"] != [5, 5]','CATALOG["audit_vector"] != [5]'],
['CATALOG["imported_full_type_vector"] != [5, 5]','CATALOG["imported_full_type_vector"] != [5]'],
["Exact independent padding policy or audit vector differs","Exact fresh-source dependency policy or audit vector differs"],
['"source_commit": HEAD, "targets": 2, "inline_audits": 10, "imported_audits": 10','"source_commit": HEAD, "targets": 1, "inline_audits": 5, "imported_audits": 5'],
['"imported_full_type_assertions": 10','"imported_full_type_assertions": 5'],
['"accepted": 10, "owned_PASS": 6','"accepted": 12, "owned_PASS": 6']
];
for(const [a,b]of changes){if(!pre.includes(a))throw Error("Preflight missing "+a);pre=pre.replace(a,b);}
replace("one-source-preflight",old.preflight,pre);
replace("one-source-admission",old.root_file_creation_authority,old.root_file_creation_authority.replace("FFBA_ROOT_FIRST89_PADDING_QUIET_GAP_TWO16_FIRST_ENTRY_ADMISSIONS_V1",c.admission).replace("len(ids) > 2","len(ids) > 1"));
replace("copied18-wait",old.await_root_bindings,old.await_root_bindings.replace("len(INITIAL_PROVIDER_MODULES) != 16","len(INITIAL_PROVIDER_MODULES) != 18"));
replace("active18-context-report",old.preserve_initial_context,old.preserve_initial_context.replace("EXACT_PADDING_SIXTEEN_COPY_REFERENCE","EXACT_QUIET_GAP_PARENT_EIGHTEEN_COPY_REFERENCE").replace('"accepted_providers": 6, "original_FULL_PASS_providers": 5','"accepted_providers": 12, "original_FULL_PASS_providers": 6'));
replace("artifact-namespace",old.upload_package,old.upload_package.replace(input.prior_stem,c.stem).replace("Finite twenty-three controller artifacts exhausted","Finite fifteen controller artifacts exhausted"));
replace("main-stage-labels",old.main,old.main.replace("EXACT_SIXTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_EIGHTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION").replace("ORIGINAL_TWO_FRESH_PADDING_AND_QUIET_GAP_CHECK","ORIGINAL_ONE_FRESH_QUIET_GAP_PARENT_OBSTRUCTION_CHECK"));
for(const [n,donorBody] of [["assert_provider_integrity",old.assert_provider_integrity],["validate_accepted_current17_copies",dd.validate_accepted_current17_copies]]){const current=defs(s)[n];if(current!==donorBody){if(current.trimEnd()!==donorBody.trimEnd())throw Error("Unexpected body change "+n);replace("literal-function-separator:"+n,current,donorBody);}}
let forward=base;for(const op of operations){if(forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)!==op.before)throw Error("Forward inverse "+op.label);forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);}if(forward!==s)throw Error("Forward mismatch");
let reverse=s;for(const op of [...operations].reverse()){if(reverse.slice(op.offset_utf16,op.offset_utf16+op.after.length)!==op.after)throw Error("Inverse "+op.label);reverse=reverse.slice(0,op.offset_utf16)+op.before+reverse.slice(op.offset_utf16+op.after.length);}if(reverse!==base)throw Error("Inverse mismatch");
return{controller:s,operations,functions:defs(s),donor_globals:donorGlobals,donor_functions:donorFunctions,removed_functions:removeFunctions};
}
