function makeDriver(){
 const ids=load(N+"ids"),b=load(N+"baseline_globals"),base=load(N+"baseline_driver");
 let s=base;const groups=[];
 function replace(label,old,now,count=1){
  if(old===now)return;
  const positions=[];let at=0;while((at=s.indexOf(old,at))>=0){positions.push(at);at+=old.length;}
  if(positions.length!==count)throw Error(label+": expected "+count+" observed "+positions.length);
  groups.push({label,old_text:old,new_text:now,count,old_offsets_utf16:positions});
  s=s.split(old).join(now);
 }
 function py(v,level=0){
  if(v===null)return "None";if(v===true)return"True";if(v===false)return"False";
  if(typeof v==="number")return String(v);if(typeof v==="string")return JSON.stringify(v);
  const pad="    ".repeat(level),inpad=pad+"    ";
  if(Array.isArray(v))return v.length?"[\n"+v.map(x=>inpad+py(x,level+1)).join(",\n")+"\n"+pad+"]":"[]";
  const es=Object.entries(v);return es.length?"{\n"+es.map(([k,x])=>inpad+JSON.stringify(k)+": "+py(x,level+1)).join(",\n")+"\n"+pad+"}":"{}";
 }
 const globals={BRANCH:ids.branch,WORKFLOW:ids.workflow,SCHEMA:ids.plan_schema,C11:ids.CI,
  STATIC_INPUTS:{path:ids.CI+"/STATIC_FILES.json",sha256:load(N+"new_static_pin").sha256,bytes:load(N+"new_static_pin").bytes},
  INPUT_CHECKPOINT:ids.CP,STAGING:load(N+"new_staging"),BUNDLE_BINDINGS:load(N+"new_bundle_bindings"),
  NEW_PLAN:ids.new_plan,EVIDENCE_PREFIX:ids.evidence_prefix,LOCAL_BRANCH:ids.local_branch,COHORT_ID:ids.cohort,
  TARGET_ORDER:[ids.module],TARGET_BINDINGS:{[ids.module]:load(N+"target_binding")},EXPECTED_COUNTS:load(N+"new_target_counts"),EXPECTED_SCOPE:load(N+"new_scope")};
 for(const[k,v]of Object.entries(globals)){
  const r=load(N+"baseline_global_regions").find(x=>x.name===k);
  if(!r)throw Error("global "+k);
  replace("fixed global "+k,base.slice(r.start,r.end),k+" = "+py(v)+"\n");
 }
 replace("module description","Bound source-only preparation for Sixth03 over admitted distinct Carry-on-Tail624.","Bound source-only preparation for the phase-nine fifth predecessor bound over admitted distinct Carry-on-Tail624.");
 replace("fixed nested checkout",'"e8-sixth03-carry624-checkout"',JSON.stringify(ids.checkout));
 replace("static schema",'"e8-sixth03-carry624-hosted-static-input-files-v1"',JSON.stringify(ids.static_schema));
 replace("new staging key",'"sixth03_carry624_staging"',JSON.stringify(ids.staging_key),2);
 replace("new target diagnostic","Only the fixed Sixth03 source plan is allowed","Only the fixed fifth-predecessor source plan is allowed");
 replace("stage endpoint count",'stage["endpoint_counts"] == [1]','stage["endpoint_counts"] == [2]');
 replace("stage target diagnostic","Exact accepted104 and sole Sixth03 binding differs","Exact accepted104 and sole fifth-predecessor binding differs");
 replace("descriptor schema",'"e8-sixth03-carry624-closed-source-descriptor-v1"',JSON.stringify(ids.descriptor_schema));
 replace("descriptor endpoint count",'"target_count": 1, "endpoint_count": 1, "endpoint_counts": [1]', '"target_count": 1, "endpoint_count": 2, "endpoint_counts": [2]');
 replace("descriptor diagnostic","Closed Sixth03 descriptor differs","Closed fifth-predecessor descriptor differs");
 const oldBegin=s.indexOf('    need(peer["schema"] == "e8-sixth-profile03-independent-source-review-v1"');
 const oldEnd=s.indexOf('    admission, carry_proof, tail_proof, bindings =',oldBegin);
 if(oldBegin<0||oldEnd<0)throw Error("source review block");
 const adapter=`    need(set(packet["source"]) == {"path", "git_blob", "sha256", "bytes"} and
         packet["source"]["path"] == TARGET_BINDINGS[TARGET_ORDER[0]]["path"] and
         peer["schema"] == "p196.e8.phase-nine-fifth-predecessor-bound.genuine-root-source-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED" and
         peer["reviewer"] == "ROOT" and peer["compiled"] is False and
         peer["source"] == {key: packet["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")} and
         peer["source_packet"] == specification["source_packet"] == text_pin("source_packet") and
         peer["source_api"] == specification["source_api"] == text_pin("source_api") and
         peer["source_corrections"] == peer["metadata_corrections"] == [] and
         peer["own_declarations"] == 8 and peer["private_helpers"] == 6 and
         peer["public_endpoints"] == 2 and peer["accepted_dependencies"] == 104 and
         peer["pending_providers"] == peer["new_accepted_modules"] == peer["new_accepted_endpoints"] == 0 and
         all(type(value) is int and value == 0 for value in peer["actions"].values()),
         "Genuine fifth-predecessor source review differs")
    need(checks["schema"] == "p196.e8.phase-nine-fifth-predecessor-bound.root-independent-checks.v1" and
         checks["status"] == "PASS_SOURCE_AND_EXACT_INTERFACE_ONLY_UNCOMPILED" and
         checks["check_count"] == len(checks["checks"]) == peer["check_counts"]["independent"] == 836 and
         all(item["pass"] is True for item in checks["checks"]) and
         checks["source"] == peer["source"] and checks["compiled"] is False and
         peer["checks"] == specification["current_source_checks"] == text_pin("source_checks") and
         specification["current_source_review"] == text_pin("source_review") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"],
         "Complete genuine source checks differ")
    custody = bound("source_custody")
    need(custody["schema"] == "p196.e8.phase-nine-fifth-predecessor-bound.root-peer-custody.v1" and
         custody["status"] == "CLOSED_GENUINE_SOURCE_REVIEW_UNCOMPILED" and
         custody["candidate"] == peer["candidate"] and custody["source"] == peer["source"] and
         custody["report"] == text_pin("source_review") and
         custody["all_payloads_fully_read_back"] is True and custody["compiled"] is False and
         custody["payload_count"] == 7 and custody["author_payloads"]["count"] == 40 and
         custody["ref_actions"] == custody["original_actions"] == 0,
         "Complete genuine source custody differs")
    need(inverse["schema"] == "p196.e8.phase-nine-fifth-predecessor-bound-draft-inverse.v1" and
         inverse["current"] == peer["source"] and len(inverse["regions"]) == 6 and
         inverse["baseline"] == {key: packet["historical_draft"][key]
                                 for key in ("git_blob", "sha256", "bytes")} and
         inverse["forward_exact"] is True and inverse["reverse_exact"] is True and
         inverse["baseline_compiled"] is False and inverse["current_compiled"] is False and
         specification["source_inverse"] == text_pin("source_inverse") and
         source_api["schema"] == "p196.e8.phase-nine-fifth-predecessor-bound-source-api.v1" and
         source_api["status"] == "SOURCE_ONLY_UNCOMPILED" and source_api["source"] == peer["source"] and
         source_api["public_types"] == peer["public_types"] == packet["public_types"] and
         source_api["own_declaration_count"] == len(source_api["own_declarations"]) == 8 and
         source_api["public_endpoint_count"] == len(source_api["public_types"]) == 2 and
         source_api["inherited_private_alias_count"] == peer["inherited_private_alias_count"] == 14 and
         source_api["new_private_alias_count"] == peer["new_private_alias_count"] == 0 and
         packet["schema"] == "p196.e8.phase-nine-fifth-predecessor-bound-source-packet.v1" and
         packet["status"] == "AUTHOR_SOURCE_ONLY_UNCOMPILED" and
         packet["own_declaration_count"] == 8 and packet["private_helper_count"] == 6 and
         packet["public_endpoint_count"] == 2 and
         packet["counts"]["accepted_dependencies"] == 104 and packet["counts"]["pending_providers"] == 0 and
         packet["limits"] == source_api["limits"] == peer["limits"] ==
         {"maxHeartbeats": 4000000, "maxRecDepth": 1000, "autoImplicit": False, "Elab_async": False},
         "Exact fifth-predecessor derivation or public statement differs")
`;
 replace("exact current fifth source review and API adapter",s.slice(oldBegin,oldEnd),adapter);
 replace("historical failed Sixth exclusion",'admission["excluded"] == TARGET_ORDER[0]','admission["excluded"] ==\n         "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"');
 replace("review public type API",'[item["header"] for item in peer["public_endpoints"]]','[item["header"] for item in peer["public_types"]]');
 replace("own declaration API",'all(text.count(item["header"]) == 1 for item in source_api["current_declarations"])',
  'all(text.count(item["header"]) == text.count(item["text"]) == 1\n                 for item in source_api["own_declarations"])');
 replace("complete accepted supplier API",'for item in source_api["source_files"]:','for item in source_api["complete_supplier_source_files"]:');
 replace("complete supplier declaration text",'supplier_texts[item["module"]].count(item["body"])','supplier_texts[item["module"]].count(item["text"])');
 const a=s.indexOf('    carry_text = supplier_texts[carry_module]');
 const z=s.indexOf('    seen = set()',a);
 const aliasBlock=`    carry_text = supplier_texts[carry_module]
    aliases = [item for item in source_api["complete_consumed_supplier_spans"] if item["kind"] == "macro"]
    need(all(carry_text.count(item["statement"]) == 1 for item in carry_proof["public_statements"]) and
         len(supplier_texts) == peer["complete_supplier_sources"] == 13 and
         len(source_api["complete_consumed_supplier_spans"]) == peer["complete_supplier_spans"] == 53 and
         len(aliases) == source_api["inherited_private_alias_count"] == 14 and
         source_api["new_private_alias_count"] == 0,
         "Accepted Carry public or inherited private interface differs")
    for item in aliases:
        names = re.findall(r"\`([A-Za-z0-9_.]+)", item["text"])
        need(len(names) == 2 and names[0] in supplier_texts and
             re.search(r"(?m)^private (?:theorem|def) " + re.escape(names[1].split(".")[-1]) + r"\\b",
                       supplier_texts[names[0]]),
             "An inherited private-name supplier differs")
`;
 replace("exact inherited accepted alias API",s.slice(a,z),aliasBlock);
 replace("no pending supplier diagnostic","Sixth03 has no pending same-cohort supplier","Fifth predecessor has no pending same-cohort supplier");
 replace("staging receipt schema",'"e8-sixth03-carry624-source-staging-review-v1"','"e8-phase-nine-fifth-carry624-source-staging-review-v1"',2);
 replace("staging endpoint metadata",'"selected_target_count": 1, "selected_endpoint_count": 1','"selected_target_count": 1, "selected_endpoint_count": 2');
 replace("staged status",'"SIXTH03_CARRY624_STAGED_SOURCE_ONLY_NOT_COMPILED"','"PHASE_NINE_FIFTH_CARRY624_STAGED_SOURCE_ONLY_NOT_COMPILED"',2);
 replace("staging printed endpoint count",'"target_count": 1, "printed_endpoints": 1','"target_count": 1, "printed_endpoints": 2',2);
 replace("staging verified diagnostic","Source staging has not produced the fixed Sixth03-only scope","Source staging has not produced the fixed fifth-predecessor-only scope");
 replace("staging recheck endpoint count",'record["selected_endpoint_count"] == 1','record["selected_endpoint_count"] == 2');
 replace("freeze plan name",'"sixth03_carry624_source_pins.json"',JSON.stringify(ids.freeze_stem+"_pins.json"));
 replace("freeze local message","Freeze reviewed Sixth03 over admitted Carry-on-Tail624","Freeze reviewed phase-nine fifth predecessor bound over admitted Carry-on-Tail624");
 replace("freeze bundle name",'"sixth03_carry624_source.bundle"',JSON.stringify(ids.freeze_stem+".bundle"),2);
 replace("freeze receipt schema",'"e8-sixth03-carry624-source-freeze-receipt-v1"','"e8-phase-nine-fifth-carry624-source-freeze-receipt-v1"');
 replace("freeze receipt status",'"SIXTH03_CARRY624_FROZEN_NOT_COMPILED"','"PHASE_NINE_FIFTH_CARRY624_FROZEN_NOT_COMPILED"');
 return {text:s,groups,globals};
}
