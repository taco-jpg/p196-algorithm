def reuse_original33(plan,authority):
    need(authority["original33_reuse"]==ORIGINAL33_REUSE_PIN,"Changed original33 reuse authority")
    descriptor_raw=blob(ORIGINAL33_REUSE_PIN);descriptor=json.loads(descriptor_raw)
    need(descriptor["schema"]=="P196_ROOT972_COPY125_PREPARE2_ORIGINAL33_REUSE_V1" and
         descriptor["input_plan"]==PLAN_PIN and descriptor["fixture_worker"]==WORKER_PIN and
         descriptor["counts"]=={"tests_previously_passed":33,"suites":2,"fixture_processes_in_prepare2":0,
             "new_fixture_tests":0,"raw_evidence_members":17},"Wrong exact original33 reuse")
    inventory_raw=blob(descriptor["inventory"]);inventory=json.loads(inventory_raw)
    review_raw=blob(descriptor["root_review"]);review=json.loads(review_raw)
    need(inventory["schema"]=="P196_ROOT494839_COPY125_ORIGINAL_CUSTODY_V1" and
         inventory["raw_files"]==len(inventory["files"])==20 and inventory["raw_bytes"]==163201 and
         inventory["all_raw_blobs_published"] is True and inventory["all_raw_identity_checks_passed"] is True,
         "Original fixture custody differs")
    need(review["status"]=="THIRTY_THREE_TESTS_PASS_RESTORATION_REJECTED" and
         review["inventory"]==descriptor["inventory"] and review["failure"]==descriptor["original_failure"] and
         review["ready"] is False and review["target_entries"]==[] and
         review["source_compiler_calls"]==review["provider_compiler_calls"]==review["checker_calls"]==0,
         "Original failed preparation was reclassified")
    for record in (descriptor,inventory,review):
        need(record["run"]==52952967906 and record["job"]==163946887642 and
             record["head"]=="c95ade4627f92dced936824c48e82e0cfc148fb9","Wrong original fixture run")
    indexed={row["path"]:core_pin(row) for row in inventory["files"]}
    need(len(indexed)==20 and len(descriptor["members"])==17,"Repeated original fixture member")
    original={};root=OUT/"prepare1_original"
    for row in descriptor["members"]:
        path=row["path"]
        need(path not in original and indexed.get(path)==row["pin"],"Unbound original fixture member")
        raw=blob(row["pin"]);destination=safe(root,path)
        destination.parent.mkdir(parents=True,exist_ok=True)
        with destination.open("xb") as stream:stream.write(raw)
        original[path]=raw
    (root/"ROOT_INVENTORY.json").write_bytes(inventory_raw)
    (root/"ROOT_REVIEW.json").write_bytes(review_raw)
    checked(original["INPUT_PLAN.json"],PLAN_PIN);checked(original["FIXTURE_WORKER.py"],WORKER_PIN)
    checked(original["AUTHORITY.json"],descriptor["authority"])
    checked(original["COPY_PLAN.json"],descriptor["original_copy_plan"])
    checked(original["CONTROLLER_FAILURE.json"],descriptor["original_failure"])
    oldplan=json.loads(original["INPUT_PLAN.json"])
    need(oldplan==plan and oldplan["tests"]==authority["tests"],"Original fixture inputs changed")
    oldact=json.loads(original["ACTIVATE.json"]);custody=json.loads(original["ACTIVATION_CUSTODY.json"])
    need(oldact["controller"]==descriptor["controller"] and oldact["authority"]==descriptor["authority"] and
         oldact["workflow"]==descriptor["workflow"] and oldact["fixture_plan"]==PLAN_PIN and
         oldact["fixture_worker"]==WORKER_PIN and oldact["copy_plan"]==descriptor["original_copy_plan"] and
         oldact["stage_commit"]==descriptor["stage"] and oldact["target_execution_authorized"] is False,
         "Original activation joins differ")
    need(custody["run"]["id"]==descriptor["run"] and custody["run"]["head_sha"]==descriptor["head"] and
         custody["commit"]["sha"]==descriptor["head"] and
         [p["sha"] for p in custody["commit"]["parents"]]==[descriptor["stage"]],
         "Original activation custody differs")
    failure=json.loads(original["CONTROLLER_FAILURE.json"])
    need(failure["status"]=="FAILED_COPY_ONLY_PREPARATION_JOB" and
         failure["error"]=="Original JSON file-carrier schema differs" and failure["error_type"]=="VerificationError" and
         failure["ready"] is False and failure["targets_entered"]==[] and
         failure["source_compiler_calls"]==failure["provider_compiler_calls"]==failure["checker_calls"]==0,
         "Original restoration failure was changed")
    results=[]
    need([s["id"] for s in descriptor["suites"]]==[s["id"] for s in plan["tests"]],"Original suite order differs")
    for suite,expected in zip(plan["tests"],descriptor["suites"]):
        prefix=suite["id"]+"/";receipt=json.loads(original[prefix+"RECEIPT.json"])
        result=json.loads(original[prefix+"RESULT.json"])
        started=json.loads(original[prefix+"PYTHON_FIXTURE_PROCESS_STARTED.json"])
        need(expected["expected_tests"]==suite["expected_tests"] and expected["test_source"]==suite["pin"] and
             receipt["suite"]==result["suite"]==suite["id"] and
             receipt["test_source"]==result["test_source"]==started["test_source"]==suite["pin"],
             "Original test source or suite differs")
        need(receipt["status"]==result["status"]=="PASS_FIXTURES_ONLY" and receipt["python_exit_code"]==0 and
             receipt["timed_out"] is False and result["schema"]=="P196_ROOT972_FIXTURE_SUITE_RECEIPT_V1" and
             result["tests_run"]==result["expected_tests"]==suite["expected_tests"] and
             result["tests"]==expected["expected_test_names"] and len(result["tests"])==suite["expected_tests"],
             "Original tests did not all pass")
        need(all(result[k]==[] for k in ("boundary_rejections","errors","failures","input_integrity_errors","skipped")) and
             result["expected_failures"]==result["unexpected_successes"]==0 and
             result["ready_created"] is False and result["real_consumption_exists"] is False and
             result["real_fresh_restore_exists"] is False and result["canonical_pool_admission"] is False,
             "Original test boundary is not clean")
        for record in (receipt,result):
            need(record["source_compiler_calls"]==record["provider_compiler_calls"]==record["checker_calls"]==0,
                 "Original fixture claimed a native action")
        for key,filename in (("result","RESULT.json"),("stdout","STDOUT.txt"),("stderr","STDERR.txt")):
            checked(original[prefix+filename],receipt[key])
        need(original[prefix+"STDERR.txt"]==b"" and started["scope"]=="PYTHON_FIXTURES_ONLY" and
             started["argv"][5:7]==["--suite",suite["id"]] and
             started["argv"][2].endswith("/p196-root972-copy125-prepare1-52952967906/FIXTURE_WORKER.py"),
             "Original process or stderr differs")
        original_review=next((r for r in review["fixture_receipts"] if r["suite"]==suite["id"]),None)
        need(original_review is not None and original_review["status"]=="PASS_FIXTURES_ONLY" and
             original_review["receipt"]==identity(original[prefix+"RECEIPT.json"]) and
             original_review["result"]==identity(original[prefix+"RESULT.json"]),"Root fixture qualification differs")
        results.append({"suite":suite["id"],"status":"REUSED_ORIGINAL_PASS_FIXTURES_ONLY",
            "original_run":descriptor["run"],"receipt":identity(original[prefix+"RECEIPT.json"]),
            "result":identity(original[prefix+"RESULT.json"]),"tests_previously_passed":suite["expected_tests"],
            "new_fixture_processes":0})
    saved(OUT/"ORIGINAL33_REUSE.json",{"schema":"P196_ROOT972_ORIGINAL33_REUSE_RECEIPT_V1",
        "descriptor":ORIGINAL33_REUSE_PIN,"results":results,"new_fixture_processes":0,"new_fixture_tests":0,
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"target_entries":[],
        "qualification":descriptor["original_synthetic_probes"]})
    return results

def prepare2_raw_routes(plan,providers):
    need(plan["raw_route_override"]==RAW_ROUTES_PIN,"Changed exact two-row override")
    descriptor_raw=blob(RAW_ROUTES_PIN);descriptor=json.loads(descriptor_raw)
    need(descriptor["schema"]=="P196_ROOT972_COPY125_PREPARE2_TWO_EXACT_RAW_ROUTES_V1" and
         descriptor["original_transport"]==plan["transport"] and descriptor["original_donor"]==plan["donor_restorer"] and
         descriptor["counts"]=={"intercepted_object_rows":2,"unchanged_source_routes":124,
            "unchanged_original_object_routes":122,"extra_f894_provider":1},"Wrong exact raw-route scope")
    matrix_raw=blob(descriptor["schema_matrix"]);matrix=json.loads(matrix_raw)
    decoded_raw=blob(descriptor["decoded_original_receipt"]);decoded=json.loads(decoded_raw)
    need(len(matrix)==10 and len(decoded)==len(descriptor["rows"])==2,"Wrong measured original schema set")
    routes={}
    for route in descriptor["rows"]:
        module=route["module"];row=route["original_row"]
        need(module not in routes and providers.get(module)==row and row["module"]==module and
             core_pin(row["raw_object"])==route["raw_object"] and
             row["object_transport"]["kind"]=="historical_encoded_object" and
             row["object_transport"]["codec"]=="json-zlib-base64-file",
             "Changed complete original row or exact raw identity")
        original=next((r for r in decoded if r["module"]==module),None)
        observed=next((r for r in matrix if r["module"]==module),None)
        need(original==route["decoded_record"] and observed is not None and
             original["schema"]==observed["schema"]==route["original_schema"] and
             original["member"]==observed["member"]==row["object_transport"]["member"] and
             core_pin(original["carrier"])==core_pin(observed["carrier"])==core_pin(row["object_transport"]["physical"][0]) and
             core_pin(original["object"])==core_pin(observed["raw"])==route["raw_object"] and
             original["source_compiler_calls"]==original["checker_calls"]==0,
             "Decoded original object does not match its retained carrier route")
        routes[module]=route
    need(set(routes)=={
        "P196.Actual196BSecondNongrowingRootOneGrowingRestriction",
        "P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness"},"Unexpected raw-route module")
    saved(OUT/"RAW_ROUTE_AUTHORITY.json",descriptor)
    (OUT/"ORIGINAL_SCHEMA_MATRIX.json").write_bytes(matrix_raw)
    (OUT/"ORIGINAL_RAW_DECODE_RECEIPT.json").write_bytes(decoded_raw)
    return routes
