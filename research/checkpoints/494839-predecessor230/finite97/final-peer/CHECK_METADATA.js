function checkMetadata(B,H,T) {
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=B.stageInputs.value,c=B.finalInputs.value,r=B.readyInputs.value,inv=B.inputsInverse,h=B.handoff;
 add("input-inverse-exact-five-fields",inv.operations.length===5&&eq(inv.operations.map(o=>o.field).sort(),["source_stage_commit","source_stage_tree","author_validation","fixture_review","fixture_comparison"].sort()));
 const reverse=JSON.parse(JSON.stringify(c)),forward=JSON.parse(JSON.stringify(s));
 for(const o of inv.operations){add("before-field:"+o.field,Object.hasOwn(s,o.field)===o.before_present&&eq(s[o.field],o.before));add("after-field:"+o.field,Object.hasOwn(c,o.field)===o.after_present&&eq(c[o.field],o.after));if(o.before_present)reverse[o.field]=o.before;else delete reverse[o.field];if(o.after_present)forward[o.field]=o.after;else delete forward[o.field];}
 add("whole-input-inverse",JSON.stringify(reverse,null,2)+"\n"===B.stageInputs.text);add("whole-input-forward",JSON.stringify(forward,null,2)+"\n"===B.finalInputs.text);add("input-key-order",eq(Object.keys(s),inv.baseline_key_order)&&eq(Object.keys(c),inv.baseline_key_order));
 const onlyReady=JSON.parse(JSON.stringify(c));onlyReady.ready=true;add("ready-one-boolean",c.ready===false&&r.ready===true&&JSON.stringify(onlyReady,null,2)+"\n"===B.readyInputs.text);
 function inverseText(before,after,ops,label){let f=before,z=after;for(const o of ops){add(label+":unique-before",f.split(o.before).length-1===o.count);f=f.replace(o.before,o.after);}for(const o of [...ops].reverse()){add(label+":unique-after",z.split(o.after).length-1===o.count);z=z.replace(o.after,o.before);}add(label+":whole-forward",f===after);add(label+":whole-reverse",z===before);}
 inverseText(B.stageWorkflow.text,B.finalWorkflow.text,B.workflowInverse.operations,"workflow");
 add("only-input-digest",B.workflowInverse.operations.length===1&&B.workflowInverse.operations[0].before===B.stageInputs.pin.sha256&&B.workflowInverse.operations[0].after===B.finalInputs.pin.sha256);
 add("ready-workflow-one-digest",B.finalWorkflow.text.split(B.finalInputs.pin.sha256).length===2&&B.finalWorkflow.text.replace(B.finalInputs.pin.sha256,B.readyInputs.pin.sha256)===B.readyWorkflow.text);
 inverseText(B.parserBaseline.text,B.parserCurrent.text,B.parserInverse.operations,"parser");
 add("parser125-only",B.parserCurrent.pin.bytes-B.parserBaseline.pin.bytes===125&&B.parserInverse.operations.length===1);
 add("parser-exact-new-protocol",B.parserCurrent.text.includes('remaining97_finite36: {prefix: "P196_REMAINING97_FINITE36", schema: "p196-remaining97-finite36-retained-text-parts-v1"},'));
 for(const [n,w] of Object.entries(B.texts))add("whole-text:"+n,eq(H.pin(w.text),w.pin));
 const rest=B.restoration.value;
 add("scope-inputs-restoration",eq(c.scope,h.scope)&&eq(rest.scope,h.scope));
 add("exact36-48-84-176",h.scope.subjects===36&&h.scope.original_dependencies===48&&h.scope.total_modules===84&&h.scope.new_source_axiom_commands===176&&rest.subjects.length===36&&rest.original_order.length===48&&Object.keys(rest.imports).length===84);
 add("current48-36-layout",c.import_layout_verification.retained_read_only_original_links===48&&c.import_layout_verification.new_output_links===36);
 add("historical45-2-47-is-not-operative",eq(rest.stage_needs.single_shared_import_root,{originals:45,new_destinations:2,total:47})&&rest.stage_needs.all_48_raw_identities_required_before_install===true);
 add("all48-raw-before-install",rest.qualification.all_48_raw_identities_required_before_install===true&&rest.qualification.raw_identity_before_install==="MANDATORY_FOR_ALL_48_ORIGINALS");
 add("fixed39",c.required_synthetic_tests===39&&rest.required_synthetic_cases===39&&h.required_synthetic_cases===39);
 add("workflow-limits-preserved",eq(c.limits,h.limits)&&eq(c.limits,s.limits));
 add("shared-native-limits-preserved",["per_subject_wall_seconds","per_subject_address_space_bytes","per_subject_file_bytes","per_subject_log_bytes"].every(k=>rest.limits[k]===c.limits[k]));
 add("core138-exact",B.coreReview.checks===138&&B.coreReview.failures===0&&eq(c.controller,B.coreReview.controller)&&eq(c.restoration,B.coreReview.restoration));
 add("fixture200-exact",B.fixtureReview.checks===200&&B.fixtureReview.failures===0&&eq(c.tests,B.fixtureReview.fixture)&&eq(c.fixture_review,B.fixtureReviewPin)&&eq(c.fixture_comparison,B.fixtureReview.comparison));
 add("closed-core-reference",eq(c.controller_review,B.coreReviewPin));
 add("stage-commit-and-tree",c.source_stage_commit===h.stage_commit&&c.source_stage_tree===h.stage_tree);
 add("routes",c.repository===h.repository&&c.branch===h.branch&&c.workflow===h.workflow);
 add("no-adoption-replay",c.scope.canonical_acceptance===false&&c.scope.ledger_adoption===false&&c.scope.old_source_compiles===0&&c.scope.old_proof_replays===0);
 add("mandatory-hosted-ast39",c.author_validation.mandatory_hosted_AST===true&&c.author_validation.mandatory_hosted_cases===39);
 const wf=B.finalWorkflow.text;
 for(const [name,text] of [["checkout-depth","fetch-depth: 3"],["first-attempt",'os.environ["GITHUB_RUN_ATTEMPT"] != "1"'],["ready-gate",'cfg["ready"] is not True'],["ast","ast.parse(data.decode"],["case-count",'cfg["required_synthetic_tests"] != 39'],["read-permission","contents: read"],["retain-all","if: always()"],["no-overwrite","overwrite: false"],["fixture-time","120s python3"],["controller-time","90m python3 -u"]])add("workflow:"+name,wf.includes(text));
 add("ast-before-fixture-controller",wf.indexOf("ast.parse(")<wf.indexOf("120s python3")&&wf.indexOf("120s python3")<wf.indexOf("90m python3 -u"));
 const gates=[["INPUTS.json",B.finalInputs.pin],["controller.py",c.controller],["tests.py",c.tests],["RESTORATION.json",c.restoration],["OFFICIAL_AUTHENTICATION_BASIS.json",c.official_success_authentication_basis],["RECENT_ORIGINALS_API.json",c.recent_originals_api],["CORE97_ADDITIONAL_ORIGINALS_API.json",c.additional_originals_api],["FINITE97_CURRENT_ORIGINALS_API.json",c.finite97_current_originals_api],["FORWARD_PROVENANCE_BINDING.json",c.forward_official_provenance_binding],["FORWARD_PROVENANCE_REVIEW.json",c.forward_official_provenance_review]];
 for(const field of ["late_metadata_bindings","recent_metadata_bindings","additional_metadata_bindings","finite97_current_metadata_bindings"])for(const x of Object.entries(c[field]))gates.push(x);
 const expected=gates.map(([f,p])=>({path:h.owned_prefix+"/gate/"+f,pin:p})).concat(rest.subjects.map(s=>({path:h.owned_prefix+"/"+s.stored_source,pin:s.source})),[{path:h.workflow,pin:B.finalWorkflow.pin}]);
 add("operative91-counts",gates.length===54&&expected.length===91&&new Set(expected.map(x=>x.path)).size===91&&B.operative.rows.length===91);
 for(const x of expected){const got=B.operative.rows.find(z=>z.path===x.path),e=T.lookup(B.evidence.trees,h.candidate_tree,x.path);add("operative-record:"+x.path,!!got&&eq(got.pin,x.pin)&&got.mode==="100644");add("operative-actual:"+x.path,e?.sha===x.pin.git_blob&&e.size===x.pin.bytes&&e.mode==="100644");}
 for(const row of rest.subjects){const x=c.source_packet.current_sources.find(s=>s.module===row.module);add("source-row:"+row.module,!!x&&eq(x.source,row.source)&&x.stored_source===row.stored_source&&eq(x.axiom_commands,row.axiom_commands));}
 return checks;
}
