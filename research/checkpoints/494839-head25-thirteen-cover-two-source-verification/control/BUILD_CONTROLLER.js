
function buildHead13Controller(baseline,donor,contract,restoration,forwardApi,forwardApiPin,historyPin){
 let raw=baseline;const operations=[],helperOperations=[];
 function edit(label,before,after,count=1){const found=raw.split(before).length-1;if(found!==count)throw Error(label+" count "+found);raw=raw.split(before).join(after);operations.push({label,before,after,count});}
 function py(x,depth=0){if(x===null)return"None";if(typeof x==="boolean")return x?"True":"False";if(typeof x!=="object")return JSON.stringify(x);const pad="    ".repeat(depth),child="    ".repeat(depth+1);if(Array.isArray(x))return x.length?"[\n"+x.map(y=>child+py(y,depth+1)).join(",\n")+"\n"+pad+"]":"[]";const es=Object.entries(x);return es.length?"{\n"+es.map(([k,v])=>child+JSON.stringify(k)+": "+py(v,depth+1)).join(",\n")+"\n"+pad+"}":"{}";}
 function replaceWithin(source,label,before,after,count=1){const found=source.split(before).length-1;if(found!==count)throw Error(label+" count "+found);return source.split(before).join(after);}
 function assignment(name){const re=new RegExp("^"+name+" = ","m"),match=re.exec(raw);if(!match)throw Error("Missing assignment "+name);const start=match.index,tail=raw.slice(start+match[0].length),endMatch=/\n(?=[A-Z][A-Z0-9_]* = |def |class )/.exec(tail);if(!endMatch)throw Error("Missing next assignment "+name);return raw.slice(start,start+match[0].length+endMatch.index);}
 function setAssignment(name,value){edit("constant "+name,assignment(name),name+" = "+value);}
 const originalBlocks=[...baseline.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];
 function block(name){const i=originalBlocks.findIndex(x=>x[1]===name);if(i<0)throw Error("Missing block "+name);return baseline.slice(originalBlocks[i].index,i+1<originalBlocks.length?originalBlocks[i+1].index:baseline.length);}
 setAssignment("BRANCH",py(contract.branch));setAssignment("WORKFLOW",py(contract.workflow));setAssignment("GATE",py(contract.owned_prefix));
 edit("module purpose",'"""Verify one code-one head obstruction using55 immutable qualified originals."""','"""Verify two Head25 thirteen-cover sources using57 immutable qualified originals."""');
 setAssignment("SUBJECTS","(\n"+contract.subjects.map(x=>"    ("+py(x.module)+", "+py(x.source.git_blob)+"),").join("\n")+"\n)");
 setAssignment("PREVIOUS_SOURCE_PINS",py(Object.fromEntries(contract.subjects.map(x=>[x.module,x.source.git_blob]))));
 setAssignment("SUBJECT_PRIOR_STATUS",py(Object.fromEntries(contract.subjects.map(x=>[x.module,"NOT_INVOKED"]))));
 setAssignment("SUBJECT_VERIFICATION_KIND",py(Object.fromEntries(contract.subjects.map(x=>[x.module,"CURRENT_SOURCE_FIRST_INVOCATION"]))));
 setAssignment("SUBJECT_PREPARATION_KIND",py(Object.fromEntries(contract.subjects.map(x=>[x.module,"REVIEWED_NEW_SOURCE_FIRST_NATIVE_VERIFICATION"]))));
 setAssignment("SUBJECT_HISTORY_PIN",py(historyPin));
 const constants={FORWARD_OFFICIAL_API_PIN:forwardApiPin,FORWARD_OFFICIAL_METADATA_BINDINGS:forwardApi.metadata_bindings,SELECTED_FORWARD_OFFICIAL_MODULES:forwardApi.selected_modules,FORWARD_OFFICIAL_BATCH_CONTRACT:forwardApi.batch_contracts,FORWARD_PROVENANCE_BINDING:forwardApi.provenance_binding,FORWARD_PROVENANCE_REVIEW:forwardApi.provenance_review,HISTORICAL_FORWARD_ROW:forwardApi.historical_original_row};
 const constantText=Object.entries(constants).map(([k,v])=>k+" = "+py(v)+"\n").join("\n")+"\n";
 edit("separate official Forward constants","ALLOWED_AXIOMS = ",constantText+"ALLOWED_AXIOMS = ");
 let scope=block("validate_scope");
 scope=replaceWithin(scope,"scope schema","p196-code1-head-core-restoration-v1",contract.restoration_schema);
 scope=replaceWithin(scope,"scope status","COMPLETE_ORIGINAL_RESTORATION_1_SUBJECT_PENDING",contract.restoration_status);
 scope=replaceWithin(scope,"scope subjects","exact one code-one head source identity","exact two Head25 cover source identities");
 scope=replaceWithin(scope,"scope print count",'== 3, "exact three source axiom commands"','== 6, "exact six source axiom commands"');
 scope=replaceWithin(scope,"scope object partition","len(originals) == 5 and len(foundation) == 50","len(originals) == 7 and len(foundation) == 50");
 scope=replaceWithin(scope,"scope original count","len(set(restored)) == 55","len(set(restored)) == 57");
 scope=replaceWithin(scope,"scope total count","len(reached) == 56","len(reached) == 59");
 const begin=scope.indexOf("    expected_scope = {"),end=scope.indexOf('    require(manifest["scope"] == expected_scope',begin);
 if(begin<0||end<0)throw Error("Scope literal bounds");
 scope=scope.slice(0,begin)+"    expected_scope = "+py(contract.scope,1)+"\n"+scope.slice(end);
 const orderCheck='    order = manifest["dependency_order"]\n    require(len(order) == len(set(order)) == 59 and set(order) == reached,\n            "complete unique dependency installation order")\n    positions = {module: index for index, module in enumerate(order)}\n    require(all(dependency in manifest["external"] or positions[dependency] < positions[module]\n                for module in order for dependency in manifest["imports"][module]),\n            "topological dependency installation order")\n    require(manifest["original_order"] == [module for module in order if module in set(restored)],\n            "exact original-only dependency order")\n';
 scope=replaceWithin(scope,"scope order","    expected_scope = ",orderCheck+"    expected_scope = ");
 edit("complete validate_scope successor",block("validate_scope"),scope);
 let history=block("authenticate_subject_history");
 for(const [oldText,newText,count] of [
 ["p196-code1-head-core-subject-history-v1",contract.subject_history_schema,1],
 ["EXPLICIT_ONE_FIRST_INVOCATION_NO_OBSERVED_FAILURE_CLAIM","EXPLICIT_TWO_FIRST_INVOCATIONS_NO_OBSERVED_FAILURE_CLAIM",1],
 ['"current_source_first_invocations": 1','"current_source_first_invocations": 2',1],
 ["one new source and no original proof replay","two new sources and no original proof replay",1],
 ['len(history["subjects"]) == 1','len(history["subjects"]) == 2',1],
 ["exact ordered single subject","exact ordered two subjects",1],
 ["all55 imports","all57 imports",1],
 ["EXACT_RELOCATION_FIRST_NATIVE_VERIFICATION","REVIEWED_NEW_SOURCE_FIRST_NATIVE_VERIFICATION",1],
 ["exact first-invocation relocation category","exact first-invocation source category",1],
 ["p196-code1-head-core-subject-history-authentication-v1","p196-head25-thirteen-cover-two-subject-history-authentication-v1",1],
 ["EXACT_ONE_FIRST_INVOCATION_HISTORY_PRESERVED","EXACT_TWO_FIRST_INVOCATIONS_HISTORY_PRESERVED",1],
 ['"planned_current_source_first_invocations": 1','"planned_current_source_first_invocations": 2',1]
 ])history=replaceWithin(history,"history "+oldText,oldText,newText,count);
 edit("complete subject history successor",block("authenticate_subject_history"),history);
 let emitter=block("emit_retained_text");emitter=replaceWithin(emitter,"retention schema","p196-code1-head-core-retained-text-parts-v1",contract.retention_schema);emitter=replaceWithin(emitter,"retention prefix","P196_CODE1_HEAD_CORE",contract.protocol_prefix,emitter.split("P196_CODE1_HEAD_CORE").length-1);
 edit("complete emitter successor",block("emit_retained_text"),emitter);

 let helper=donor;
 function helperEdit(label,before,after,count=1){const found=helper.split(before).length-1;if(found!==count)throw Error("helper "+label+" count "+found);helper=helper.split(before).join(after);helperOperations.push({label,before,after,count});}
 for(const [before,after]of [
 ["def authenticate_recent_originals(","def authenticate_forward_official_originals("],
 ["RECENT_ORIGINALS_API","FORWARD_OFFICIAL_API_PIN"],
 ["RECENT_METADATA_BINDINGS","FORWARD_OFFICIAL_METADATA_BINDINGS"],
 ["SELECTED_RECENT_MODULES","SELECTED_FORWARD_OFFICIAL_MODULES"],
 ["RECENT_BATCH_CONTRACT","FORWARD_OFFICIAL_BATCH_CONTRACT"],
 ['"recent_originals_api"','"forward_official_originals_api"'],
 ['"recent_metadata_bindings"','"forward_official_metadata_bindings"'],
 ['"selected_recent_modules"','"selected_forward_official_modules"'],
 ["p196-fresh18-eleven-five-recent-originals-api-v1",forwardApi.schema],
 ["EXACT_FIVE_PUBLISHED_ORIGINAL_METADATA_ROWS_RAW_VERIFICATION_PENDING",forwardApi.status],
 ['"recent-original-metadata"','"forward-official-original-metadata"'],
 ["p196-fresh18-eleven-recent-originals-authentication-v1","p196-head25-thirteen-cover-forward-official-authentication-v1"],
 ["EXACT_FIVE_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING","EXACT_ONE_OFFICIAL_FORWARD_METADATA_ROW_AUTHENTICATED_RAW_VERIFICATION_PENDING"],
 ["exact five selected recent originals","exact one selected official Forward original"],
 ['"historical_batch_subjects": 10, "selected_originals": 5','"historical_batch_subjects": 1, "selected_originals": 1'],
 ["RECENT_ORIGINAL_AUTHENTICATION.json","FORWARD_OFFICIAL_ORIGINAL_AUTHENTICATION.json"]
 ])helperEdit(before,before,after,helper.split(before).length-1);
 helperEdit("correct API filename","FORWARD_OFFICIAL_API_PIN.json","FORWARD_OFFICIAL_ORIGINALS_API.json",2);
 const countStart=helper.indexOf('api["counts"] == {'),countEnd=helper.indexOf(' and\n            api["raw_verification_completed"]',countStart);
 if(countStart<0||countEnd<0)throw Error("Helper counts bounds");
 helperEdit("one historical original count map",helper.slice(countStart,countEnd),'api["counts"] == '+py(forwardApi.counts,3));
 const headerAnchor='            "exact recent batch selection and staged files")\n';
 const headerExtra='    require(api["batch_contracts"] == FORWARD_OFFICIAL_BATCH_CONTRACT and\n            manifest["forward_official_originals"] == api["original_objects"] and\n            manifest["prior_forward_official_verifications"] == api["batches"] and\n            manifest["forward_provenance_binding"] == api["provenance_binding"] == FORWARD_PROVENANCE_BINDING and\n            manifest["forward_provenance_review"] == api["provenance_review"] == FORWARD_PROVENANCE_REVIEW and\n            api["historical_original_row"] == HISTORICAL_FORWARD_ROW and\n            api["historical_qualified_forward_original"] == manifest["qualified_forward_original"],\n            "separate official Forward full metadata and historical descriptors")\n';
 helperEdit("separate full metadata bindings",headerAnchor,headerAnchor+headerExtra);
 edit("new separate official Forward authenticator","def main():\n",helper+"def main():\n");
 let main=block("main");
 const mainOps=[];
 function mainEdit(label,before,after,count=1){main=replaceWithin(main,"main "+label,before,after,count);mainOps.push({label,before,after,count});}
 mainEdit("current route/schema family","p196-code1-head-core","p196-head25-thirteen-cover-two",main.split("p196-code1-head-core").length-1);
 mainEdit("current protocol family","P196_CODE1_HEAD_CORE",contract.protocol_prefix,main.split("P196_CODE1_HEAD_CORE").length-1);
 mainEdit("source checkpoint","c07b1e33ed6fcb543f3af6f0a4ea6f75c2ebbcbb",contract.source_checkpoint);
 mainEdit("subject count",'"official_subjects": 1','"official_subjects": 2');
 mainEdit("first invocation count",'"planned_current_source_first_invocations": 1','"planned_current_source_first_invocations": 2');
 mainEdit("current verification status","VERIFYING_ONE_CODE1_HEAD_CORE_SOURCE","VERIFYING_TWO_HEAD25_THIRTEEN_COVER_SOURCES");
 mainEdit("final status","CODE1_HEAD_CORE_OFFICIAL_VERIFICATION_PASS","HEAD25_THIRTEEN_COVER_TWO_OFFICIAL_VERIFICATION_PASS");
 mainEdit("successful final count","len(passed) == 1","len(passed) == 2",2);
 const authAnchor='        atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json",\n                    result["authenticated_recent_originals"])\n';
 const authExtra='        require(cfg["forward_official_originals_api"] == FORWARD_OFFICIAL_API_PIN,\n                "official Forward API configuration binding")\n        result["authenticated_forward_official_originals"] = authenticate_forward_official_originals(manifest, gate, output)\n        result["historical_forward_original_row"] = HISTORICAL_FORWARD_ROW\n';
 mainEdit("official Forward metadata before restoration",authAnchor,authAnchor+authExtra);
 mainEdit("original restoration dependency order",'        for row in manifest["original_objects"]:\n','        original_rows = {row["module"]: row for row in manifest["original_objects"]}\n        for original_module in manifest["original_order"]:\n            if original_module not in original_rows:\n                continue\n            row = original_rows[original_module]\n');
 mainEdit("select official Forward authenticated row",'            if row["module"] == "P196.W20ScalarT240.ActualPrefixForward":\n                result["qualified_forward_original"] = authenticate_qualified_forward(manifest, row, data, output, token)\n','            if row["module"] == "P196.W20ScalarT240.ActualPrefixForward":\n                verified_forward = result["authenticated_forward_official_originals"]["objects"][0]\n                require(verified_forward["module"] == row["module"] and\n                        verified_forward["source"] == row["source"] and\n                        verified_forward["object"] == row["object"] and\n                        verified_forward["transport"] == row["transport"],\n                        "official Forward metadata precedes raw decode and installation")\n');
 mainEdit("official Forward raw result after copy",'            if row["module"] == "P196.W20ScalarT240.ActualPrefixForward":\n                result["qualified_forward_original"]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"\n                atomic_json(output / "FORWARD_ORIGINAL_AUTHENTICATION.json", result["qualified_forward_original"])\n','            if row["module"] == "P196.W20ScalarT240.ActualPrefixForward":\n                verified_forward["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"\n                result["authenticated_forward_official_originals"]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"\n                result["authenticated_forward_official_originals"]["status"] = "OFFICIAL_FORWARD_ORIGINAL_RAW_IDENTITY_VERIFIED_BEFORE_INSTALL"\n                atomic_json(output / "FORWARD_OFFICIAL_ORIGINAL_AUTHENTICATION.json", result["authenticated_forward_official_originals"])\n');
 mainEdit("exact restored paths","exact55 restored import files","exact57 restored import files");
 mainEdit("restoration receipt count","EXACT_5_ORIGINALS_RESTORED","EXACT_7_ORIGINALS_RESTORED");
 mainEdit("restored original count",'result["restored_original_count"] = 55','result["restored_original_count"] = 57');
 const rawGateAnchor='        result["restored_prior_official_success_count"] = 0\n';
 const rawGateExtra='        require(result["authenticated_forward_official_originals"]["objects"][0]["raw_decode_and_identity_verification"] ==\n                result["authenticated_forward_official_originals"]["raw_decode_and_identity_verification"] == "EXACT_BEFORE_INSTALL",\n                "selected official Forward raw identity mandatory before any subject invocation")\n        result["restored_forward_official_count"] = 1\n';
 mainEdit("mandatory official raw gate",rawGateAnchor,rawGateAnchor+rawGateExtra);
 edit("complete main successor",block("main"),main);
 return {source:raw,operations,helper_source:helper,helper_operations:helperOperations,main_operations:mainOps,constant_names:Object.keys(constants)};
}
