return function check(X,H){
 const rows=[],equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(label,ok)=>rows.push({label,passed:!!ok});
 const old=X.original,a=X.selected_activation,base=X.original_activation,s=X.selected;
 const marker="UNTRUSTED_ERROR_VALUE_3F260AC2_MUST_NOT_ESCAPE",test=s["test_original_blob_transport.py"];
 check("Original test contains exactly two quoted short markers",old["test_original_blob_transport.py"].split('"OMIT"').length===3);
 check("Whole exact test forward",old["test_original_blob_transport.py"].replaceAll('"OMIT"','"'+marker+'"')===test);
 check("Whole exact test inverse",test.replaceAll('"'+marker+'"','"OMIT"')===old["test_original_blob_transport.py"]);
 check("Old sentinel collides with fixed safe status","ABSENT_OR_UNRECOGNIZED_VALUE_OMITTED".includes("OMIT"));
 check("Selected sentinel does not collide with fixed safe status",!"ABSENT_OR_UNRECOGNIZED_VALUE_OMITTED".includes(marker));
 check("All nine test methods retained",(test.match(/^    def test_/gm)||[]).length===9);
 for(const assertion of ['self.assertEqual(len(result["errors"]), 8)','self.assertEqual(result["error_items_omitted"], 12)','self.assertNotIn("'+marker+'", json.dumps(result))'])check("Retained cap/omission condition "+assertion,test.includes(assertion));
 check("Entry only current-parent literal",s["stage_original_blob.py"]===old["stage_original_blob.py"].replace('BASE = "ef68abcc95f731c37f18798947f42eac46222388"','BASE = "9ab4ecbc53a3f0e954a1f43498aa4373720f1c7f"'));
 check("Nine-test gate before authorization remains",s["stage_original_blob.py"].includes('require(result.wasSuccessful() and result.testsRun == 9\n            and not result.skipped')&&s["stage_original_blob.py"].indexOf('        run_transport_tests(')<s["stage_original_blob.py"].indexOf('        authorization = {'));
 const op=JSON.parse(old["ORIGINAL_LARGE_BLOB_POLICY.json"]),np=JSON.parse(s["ORIGINAL_LARGE_BLOB_POLICY.json"]),inverse=JSON.parse(JSON.stringify(np));
 inverse.activation_base=op.activation_base;inverse.pure_tests.test=op.pure_tests.test;
 check("Policy only lease/test pin changed",equal(inverse,op));
 check("Exact selected test pin",equal(np.pure_tests.test,H.pin(test)));
 check("Identical helper pin and whole body",equal(H.pin(X.unchanged_helper.content),X.unchanged_helper.pin)&&equal(np.helper,op.helper)&&equal(np.helper,X.unchanged_helper.pin));
 check("Identical measured UTF8 request/encoding",equal(np.post_request_identity,op.post_request_identity)&&np.post_encoding===op.post_encoding);
 check("Identical diagnostics and resource limits",equal(np.diagnostics,op.diagnostics)&&equal(np.limits,op.limits));
 check("Identical fixtures",equal(np.pure_tests.fixtures,op.pure_tests.fixtures)&&equal(H.pin(X.unchanged_fixtures.content),X.unchanged_fixtures.pin));
 let inv=s["workflow.yml"];
 for(const h of X.exact_delta.workflow_only_changes){check("Required checksum count "+h.name,inv.split(h.new).length-1===h.count);inv=inv.split(h.new).join(h.old);}
 check("Whole workflow inverse",inv===old["workflow.yml"]);
 const bootstrap=[...s["workflow.yml"].matchAll(/"([^"\n]+(?:\.py|\.json))":"([0-9a-f]{64})"/g)];
 check("All eleven bootstrap checks retained",bootstrap.length===11);
 for(const m of bootstrap){const path=a.packet+"/"+m[1];check("Exact bootstrap "+m[1]+" "+m.index,a.reviewed_files[path]?.sha256===m[2]);}
 for(const[n,b]of Object.entries(s))check("Selected full body pin "+n,equal(H.pin(b),X.selected_pins[n]));
 check("Selected full manifest pin",equal(H.pin(X.selected_activation_raw),X.selected_manifest));
 const parent="9ab4ecbc53a3f0e954a1f43498aa4373720f1c7f";
 check("Exact soleparent/base/event.before",a.base_commit===parent&&a.event_before===parent&&equal(a.parents,[parent]));
 check("Maintenance only and pending narrow review",a.mode==="maintenance_only"&&a.independent_control_review.status==="PENDING");
 check("Actual commit and tree",X.commit.sha==="263ae9484b7e80c4dd5538a6a56356a4ae157684"&&X.commit.tree.sha==="beeb79851bf82f85e37da95bd673bb0137902793");
 check("Actual sole parent",equal(X.commit.parents.map(x=>x.sha),[parent]));
 check("Actual detached manifest trailer",X.commit.message.endsWith("Terminal-CI-Manifest: "+X.selected_manifest.git_blob));
 check("Actual single successor",X.compare.ahead_by===1&&X.compare.behind_by===0);
 check("Actual four-path compare",equal(X.compare.files.map(x=>x.filename).sort(),a.delta.map(x=>x.path).sort())&&a.delta.length===4);
 for(const row of a.delta){const oldPin=base.reviewed_files[row.path],newPin=a.reviewed_files[row.path],leaf=X.tree_leaves.find(x=>x.path===row.path);
 check("Old exact delta "+row.path,equal(row.old,{mode:oldPin.mode,git_blob:oldPin.git_blob}));
 check("New exact delta "+row.path,equal(row.new,{mode:newPin.mode,git_blob:newPin.git_blob}));
 check("Actual leaf "+row.path,leaf?.mode==="100644"&&leaf.type==="blob"&&leaf.sha===newPin.git_blob);
 check("Actual compare blob "+row.path,X.compare.files.find(x=>x.filename===row.path)?.sha===newPin.git_blob);}
 let retained=0;
 for(const[path,pin]of Object.entries(base.reviewed_files)){if(a.delta.some(x=>x.path===path))continue;retained++;check("Unchanged execution row "+path,equal(pin,a.reviewed_files[path]));}
 check("Exact65 unchanged/69 total",retained===65&&Object.keys(a.reviewed_files).length===69);
 for(const k of ["mode","repository","ref","packet","workflow","unknown_prior_runs_untouched","unchanged_policy_files","reviewed_maintenance_files","reviewed_generated_outputs","prospective_utf8_request"])check("Literal inherited field "+k,equal(a[k],base[k]));
 check("Original complete control peer remains",a.preserved_control_peer.map==="773e5a63558d52f4b249328fb5acf9f1c12cb4af"&&X.baseline_peer.checks.passed===333&&X.baseline_peer.checks.failed===0);
 check("All original actual attempts literal",equal(a.preserved_prior_attempts.slice(0,-1),base.preserved_prior_attempts));
 const last=a.preserved_prior_attempts.at(-1),t=X.actual_failure.tests.value,e=X.actual_failure.entry.value,c=X.actual_failure.collection.value;
 check("Original run8 actual9/1/0/0",t.tests_run===9&&t.failures===1&&t.errors===0&&t.skipped===0);
 check("Actual helper/POST not entered",e.helper_calls===0&&c.workspace_count===0&&c.helper_receipt===null);
 check("Exact failing test name preserved",equal(t.unsuccessful_cases,["test_original_blob_transport.ExactRequestTests.test_error_array_has_fixed_eight_item_cap"]));
 check("Original failure packet bound",last.evidence_packet===X.actual_failure.packet.git_blob&&last.evidence_packet==="b03f1f74a95a9c06e4f00a1059a15ebd97915dd7");
 check("No new Python or transport result claimed",X.execution.Python==="NOT_RUN_OFFLINE"&&X.execution.POST===0&&X.execution.native===0&&X.execution.ref===0);
 return {schema:"p196.original-blob.sentinel-correction.author-checks.v1",status:rows.every(x=>x.passed)?"PASS_SOURCE_DELTA_EXECUTION_PENDING":"FINDINGS",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,checks:rows,Python:"NOT_RUN",POST:0,native:0,ref:0};
};