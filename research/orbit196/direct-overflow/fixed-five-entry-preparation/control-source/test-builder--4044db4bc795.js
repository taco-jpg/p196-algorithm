return function build(I,H,edit){
const old=I.tests.body,changes=[];
const replace=(label,before,after,count=1)=>changes.push({label,before,after,count});
replace("queue4-regression-header","Eighteen pure fixed-queue regressions.","Eighteen pure fourth fixed-queue regressions.");
replace("fixture-provider89",'"initial_provider_count":88','"initial_provider_count":89');
replace("fixture-required-trace",'"trace_scope":"CONSUMPTION_ONLY_NOT_A_PROVIDER"','"trace_scope":"QUALIFIED_COPY_ONLY_PROVIDER_REQUIRED_BY_SELECTED_CAPS"');
replace("actual-five-cap-events",'[[1,0,2,1],[1,0,2,1],[3,0,6,3],[3,0,6,3],[3,0,6,3]]','[[5,0,10,5],[6,0,12,6],[1,0,2,1],[1,0,2,1],[2,0,4,2]]');
replace("actual15publicqueries",'sum(r["events"][0] for r in REAL["targets"]),11','sum(r["events"][0] for r in REAL["targets"]),15');
replace("seven-original-peer-encodings","# Exercise all six exact historical peer encodings, including the hash-only completion.","# Exercise all seven exact historical peer encodings, including nested and top-level Git-ID records.");
replace("nested-peer-form-fixture",'"SELECTED_FAILURES_PACKET","TOP_LEVEL_PINS_FAILURES_PACKET","SELECTED_GIT_IDS_FAILED_PACKET")','"SELECTED_FAILURES_PACKET","TOP_LEVEL_PINS_FAILURES_PACKET","SELECTED_GIT_IDS_FAILED_PACKET",\n               "NESTED_SELECTED_GIT_IDS_FAILED_PACKET")');
replace("construct-nested-original-peer",'            else:peer.update(failed=0,**{"selected_"+k:PIN["git_blob"] for k in selected})','            elif form=="NESTED_SELECTED_GIT_IDS_FAILED_PACKET":\n                peer.update(failed=0,selected={k:PIN["git_blob"] for k in selected})\n            else:peer.update(failed=0,**{"selected_"+k:PIN["git_blob"] for k in selected})');
replace("reject-changed-nested-peer",'            elif form=="SELECTED_GIT_IDS_FAILED_PACKET":bad["selected_source"]="c"*40','            elif form=="NESTED_SELECTED_GIT_IDS_FAILED_PACKET":bad["selected"]["source"]="c"*40\n            elif form=="SELECTED_GIT_IDS_FAILED_PACKET":bad["selected_source"]="c"*40');
replace("reject-real-dependency-removal",'lambda p:p["targets"][2].update(queue_dependencies=[P.FIXED[1][0]]),','lambda p:p["targets"][3].update(queue_dependencies=[]),');
const start=old.indexOf("def queued_original_fixture("),end=old.indexOf("\nclass FixedQueueRegressions",start);
replace("six-singleton-original-file-fixture",old.slice(start,end),[
"def singleton_original_fixture(module):",
"    root=Path(args.selection).parent.parent",
'    config=json.loads((root/"CONFIG.local.json").read_text())',
'    plan=json.loads((root/config["provider_plan"]["path"]).read_text())',
'    descriptor=config["local_verified_providers"][module]',
'    ready=json.loads((root/descriptor["files"]["ready"]["path"]).read_text())',
'    base={"runtime_records":ready["runtime_records"]}',
"    tree=ast.parse(Path(args.runner).read_text())",
'    bind=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=="bind_support")',
'    rule=next(n for n in bind.body if isinstance(n,ast.Assign) and',
'        any(isinstance(t,ast.Name) and t.id=="rules" for t in n.targets))',
'    rules=json.loads(ast.literal_eval(rule.value.args[0]))',
"    return config,plan,base,root,rules",
""].join("\n"));
function method(name,next){const s=old.indexOf("    def "+name+"("),e=old.indexOf("    def "+next+"(",s+1);if(s<0||e<0)throw Error(name);return old.slice(s,e);}
replace("actual-independent-leaf-continuation",method("test_07_failure_of_first_leaf_does_not_block_independent_leaves","test_08_original_dependency_skip_regression_retained"),[
"    def test_07_failure_of_first_leaf_does_not_block_independent_leaves(self):",
"        states=P.initial_state(fixture());s=P.FIXED[0][0]",
"        P.record_entered(states,s,PIN);P.record_terminal(states,s,PIN,False,1)",
"        for index in (1,2,4):",
'            self.assertEqual(P.decide(P.FIXED[index][0],states,3000),("ENTER_ONCE",[]))',
'        self.assertEqual(P.decide(P.FIXED[3][0],states,3000),',
'                         ("SKIPPED_DEPENDENCY",[P.FIXED[2][0]]))',
"",
""].join("\n"));
replace("actual-first-last-failure-skips-unentered",method("test_08_original_dependency_skip_regression_retained","test_09_original_dependency_success_and_real_zero_dependencies"),[
"    def test_08_real_first_g47_failure_skips_last_without_consumption(self):",
"        dep=P.FIXED[2][0];last=P.FIXED[3][0]",
"        states=P.initial_state(fixture())",
"        P.record_entered(states,dep,PIN);P.record_terminal(states,dep,PIN,False,2)",
"        status,blocked=P.decide(last,states,2000)",
'        self.assertEqual((status,blocked),("SKIPPED_DEPENDENCY",[dep]))',
"        P.record_skip(states,last,status,blocked)",
'        self.assertIsNone(states[last]["consumption"])',
'        self.assertIsNone(states[last]["completion"])',
'        self.assertEqual(states[last]["native_processes"],0)',
'        self.assertEqual(P.decide(P.FIXED[4][0],states,2000),("ENTER_ONCE",[]))',
"",
""].join("\n"));
replace("actual-first-last-success-and-exact-single-edge",method("test_09_original_dependency_success_and_real_zero_dependencies","test_10_no_retry_after_entry_failure_success_or_skip"),[
"    def test_09_real_first_g47_success_unlocks_only_exact_dependent(self):",
"        dep=P.FIXED[2][0];last=P.FIXED[3][0]",
"        states=P.initial_state(fixture());accepted(states,dep)",
'        self.assertEqual(P.decide(last,states,2000),("ENTER_ONCE",[]))',
'        self.assertEqual([r["queue_dependencies"] for r in REAL["targets"]],',
"                         [[],[],[],[dep],[]])",
"        for source,_,_,deps in P.FIXED:",
"            if source!=last:",
"                self.assertEqual(deps,())",
"        # A later unrelated failure cannot change the already accepted dependency.",
"        s=P.FIXED[1][0];P.record_entered(states,s,PIN);P.record_terminal(states,s,PIN,False,1)",
'        self.assertEqual(P.decide(last,states,2000),("ENTER_ONCE",[]))',
"",
""].join("\n"));
const s17=old.indexOf("    def test_17_"),e18=old.indexOf('\nif __name__=="__main__":',s17);
replace("six-original-singleton-custody-positive-and-negative-checks",old.slice(s17,e18),[
"    def test_17_six_actual_original_singletons_validate_without_execution(self):",
'        donor=imported("queue4_original_donor_validation_only",args.donor)',
"        for module in ("+Object.keys(I.local_descriptors).map(m=>JSON.stringify(m)).join(",")+"):",
"            config,plan,base,root,rules=singleton_original_fixture(module)",
'            with unittest.mock.patch.object(donor,"ROOT",root),\\',
'                 unittest.mock.patch.object(donor,"LOCAL_VERIFIED_SPECS",config["local_verified_providers"]),\\',
'                 unittest.mock.patch.object(donor,"LOCAL_PROVIDER_RULES",rules):',
"                result=donor.verified_local_provider_inputs(config,plan,base,module)",
'                self.assertEqual(result["source_git_blob"],config["local_verified_providers"][module]["source"]["git_blob"])',
'                self.assertEqual(result["object_git_blob"],config["local_verified_providers"][module]["object"]["git_blob"])',
'                self.assertFalse(result["provider_compilation_or_replay"])',
"",
"    def test_18_singleton_provider_rejects_pending_custody_changed_bytes_and_wrong_authority(self):",
'        donor=imported("queue4_original_donor_negative_only",args.donor)',
"        for module in ("+Object.keys(I.local_descriptors).map(m=>JSON.stringify(m)).join(",")+"):",
"            config,plan,base,root,rules=singleton_original_fixture(module)",
'            with unittest.mock.patch.object(donor,"ROOT",root),\\',
'                 unittest.mock.patch.object(donor,"LOCAL_VERIFIED_SPECS",config["local_verified_providers"]),\\',
'                 unittest.mock.patch.object(donor,"LOCAL_PROVIDER_RULES",rules):',
'                broken=copy.deepcopy(config);broken["local_verified_providers"][module]["status"]="RAW_CUSTODY_PENDING"',
"                with self.assertRaises(RuntimeError):donor.verified_local_provider_inputs(broken,plan,base,module)",
"                original_read=Path.read_bytes",
'                for role in ("report","accepted_object","source_consumption"):',
'                    changed_path=root/config["local_verified_providers"][module]["files"][role]["path"]',
"                    def changed_read(path):",
"                        raw=original_read(path)",
'                        return raw+b"\\n" if path==changed_path else raw',
'                    with unittest.mock.patch.object(Path,"read_bytes",changed_read):',
"                        with self.assertRaises(RuntimeError):donor.verified_local_provider_inputs(config,plan,base,module)",
'                changed_plan=copy.deepcopy(plan);changed_plan["providers"][module]["object"]["git_blob"]="c"*40',
"                with self.assertRaises(RuntimeError):donor.verified_local_provider_inputs(config,changed_plan,base,module)",
'                changed_base=copy.deepcopy(base);changed_base["runtime_records"]=[]',
"                with self.assertRaises(RuntimeError):donor.verified_local_provider_inputs(config,plan,changed_base,module)",
""].join("\n"));
return edit(old,changes,H);
};