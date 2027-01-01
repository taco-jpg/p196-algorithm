return function(H,SOURCEraw,INPUTraw,rawByRole,runtimeRaw,adoptionRaw){
const S=JSON.parse(SOURCEraw),I=JSON.parse(INPUTraw),A=JSON.parse(adoptionRaw),checks=[];
const check=(name,ok)=>{checks.push({name,pass:ok===true});if(ok!==true)throw Error(name);};
const canon=v=>JSON.stringify(v);
const pin=(role,raw,want)=>{const got=H.pin(raw);for(const k of["bytes","git_blob","sha256"])check(role+":"+k,got[k]===want[k]);};
pin("SOURCE",SOURCEraw,{git_blob:"29023920ae733a52833df0d342f0c00c34a3ee3d",bytes:597536,sha256:"01ae084caff458a67053072652970dde58fcc5b0ed16fba81f6aef05e4b3e07b"});
pin("INPUT",INPUTraw,S.INPUT);
check("exact_input_specs",canon(I.inputs)===canon(S.inputs));
for(const[role,want]of Object.entries(I.inputs))pin(role,rawByRole[role],want);
const paths=[".github/public-p196-unittests/fixed177-test-map.json",".github/public-p196-unittests/config.json",".github/workflows/verify-public-p196-unittests.yml"];
check("exact_three_modified_paths",canon(S.pairs.map(x=>x.path))===canon(paths)&&S.pairs.every(x=>x.op==="M"));
for(const pair of S.pairs){pin(pair.path+":before",pair.before.complete_utf8,pair.before.identity);pin(pair.path+":after",pair.after.complete_utf8,pair.after.identity);}
const oldMap=JSON.parse(rawByRole.map),map=JSON.parse(S.pairs[0].after.complete_utf8);
const old=JSON.parse(rawByRole.config),now=JSON.parse(S.pairs[1].after.complete_utf8),workflow=S.pairs[2].after.complete_utf8;
for(const[role,index]of[["map",0],["config",1],["workflow",2]])check("exact_before:"+role,S.pairs[index].before.complete_utf8===rawByRole[role]);
check("target_equals_Root_adopted",canon(now.target)===canon(I.target)&&A.after.commit===I.target.commit&&A.after.tree===I.target.tree&&A.after.files===124129);
check("same_source_selection",canon(S.target)===canon(I.target));
check("same_expected_CI_parent",canon(S.base_ci)===canon(I.ci_parent)&&I.ci_parent.files===837);
for(const key of Object.keys(old))if(!["target","source_pins","commands"].includes(key))check("literal_config:"+key,canon(old[key])===canon(now[key]));
check("five_commands",old.commands.length===5&&now.commands.length===5);
for(let i=1;i<5;i++)check("literal_command:"+i,canon(old.commands[i])===canon(now.commands[i]));
check("unfiltered_discovery",canon(now.commands[4])===canon({stage:"repository-unittest-discovery",argv:["python3","-B","-m","unittest","discover","-s","tools","-p","test_*.py","-v"],critical:true}));
const beforeRunner=old.commands[0].argv[4],runner=now.commands[0].argv[4];
const constant=(raw,name)=>JSON.parse(raw.split("\n").find(line=>line.startsWith(name+" = ")).slice(name.length+3));
const oldIds=constant(beforeRunner,"EXPECTED_IDS"),ids=constant(runner,"EXPECTED_IDS");
const names=[...rawByRole.tests.matchAll(/^    def (test[0-9]{2}_[A-Za-z0-9_]+)\(self\):/gm)].map(x=>x[1]).sort();
const newIds=names.map(n=>"test_audit_fixed176_manifests.Fixed176ManifestTests."+n);
check("literal_226_case_prefix",oldIds.length===226&&canon(ids.slice(0,226))===canon(oldIds));
check("exact_40_new_source_cases",names.length===40&&canon(ids.slice(226))===canon(newIds));
check("complete_266_case_domain",ids.length===266&&new Set(ids).size===266);
const oldGroups=constant(beforeRunner,"GROUPS"),groups=constant(runner,"GROUPS");
check("literal_five_groups",canon(groups.slice(0,5))===canon(oldGroups));
check("six_group_counts",canon(groups.map(g=>g.count))===canon([66,40,40,40,40,40]));
check("literal64_CI_paths",canon(constant(beforeRunner,"CI_PATHS"))===canon(constant(runner,"CI_PATHS"))&&Object.keys(constant(runner,"CI_PATHS")).length===64);
check("new_parse_import_case",ids[263]==="test_audit_fixed176_manifests.Fixed176ManifestTests.test38_parent_hook_has_complete_inverse_and_all_sources_parse_import");
const currentFiles=[["tools/audit_fixed177_manifests.py","parent"],["tools/audit_fixed176_manifests.py","helper"],["tools/fixed176_manifest_bindings.json","table"],["tools/tests/test_audit_fixed176_manifests.py","tests"]];
for(const[path,role]of currentFiles)check("selected_source:"+path,canon(now.source_pins[path])===canon(I.inputs[role]));
for(const[path,identity]of Object.entries(old.source_pins))if(path!=="tools/audit_fixed177_manifests.py")check("literal_old_source:"+path,canon(now.source_pins[path])===canon(identity));
const fixtures=JSON.parse(rawByRole.fixtures);
check("23_current_originals",fixtures.files.length===23&&fixtures.whole_original_bytes===4236874);
for(const f of fixtures.files)check("new_current_fixture:"+f.canonical_path,canon(now.source_pins[f.canonical_path])===canon(f.identity)&&map.files.some(x=>x.path===f.canonical_path&&canon(x.identity)===canon(f.identity)));
check("107_exact_unique_inputs",map.files.length===107&&map.file_count===107&&new Set(map.files.map(x=>x.path)).size===107);
check("whole_input_byte_count",map.total_bytes===20842622&&map.files.reduce((n,x)=>n+x.identity.bytes,0)===20842622);
check("unchanged_individual_input_cap_fits",map.files.every(x=>Number.isSafeInteger(x.identity.bytes)&&x.identity.bytes<=1048576)&&runner.includes("MAX_INPUT = 1048576\n"));
check("all81_map_rows_preserved",canon(map.files.slice(0,81).map(x=>x.path==="tools/audit_fixed177_manifests.py"?{...x,identity:oldMap.files.find(y=>y.path===x.path).identity}:x))===canon(oldMap.files));
check("exact_new_physical_fixture_fallback",runner.includes('module.FIXTURES = None if group["fixture"] == "fixed176" else str(fixtures[group["fixture"]])')&&rawByRole.tests.includes('if FIXTURES:')&&rawByRole.tests.includes('cls.raw[blob] = A.B.read_regular(ROOT, row["canonical_path"], row["identity"]["bytes"])'));
function inverse(before,after,spans,label){let f=before;for(const[i,s]of spans.entries()){check(label+":forward:"+i,f.slice(s.offset,s.offset+s.before.length)===s.before);f=f.slice(0,s.offset)+s.after+f.slice(s.offset+s.before.length);}check(label+":whole_forward",f===after);let r=after;for(const[i,s]of spans.map((s,i)=>[i,s]).reverse()){check(label+":inverse:"+i,r.slice(s.offset,s.offset+s.after.length)===s.after);r=r.slice(0,s.offset)+s.before+r.slice(s.offset+s.after.length);}check(label+":whole_inverse",r===before);}
inverse(beforeRunner,runner,S.sequential_runner_spans,"runner");
inverse(rawByRole.workflow,workflow,S.sequential_workflow_spans,"workflow");
check("14_complete_phases",workflow.includes('len(expected_labels) == 14')&&workflow.includes('"ALL_PHASES_SUCCESS_COMPLETE_STREAMS_AND_CLEANUP"'));
check("read_only_permissions",workflow.includes("permissions:\n  contents: read\n")&&!workflow.includes("contents: write"));
check("same_control_pins",canon(now.control_pins)===canon(old.control_pins));
pin("runtime",runtimeRaw,now.control_pins["process_runtime.py"]);
check("exact_compact_ASCII_encoder",runtimeRaw.includes('json.dumps(value, ensure_ascii=True, sort_keys=True,\n                       separators=(",", ":"), allow_nan=False) + "\\n"'));
for(const text of['timeout-minutes: 70','timeout-minutes: 55','MAX_PRINT = 4194304','MAX_STREAM = 67108864','len(encoded) <= 65536','if: always()','include-hidden-files: true','overwrite: false'])check("retained_workflow_boundary:"+text,workflow.includes(text)&&rawByRole.workflow.includes(text));
for(const text of['result.started_ids == expected and result.passed_ids == expected','and not any(group_counts.values())','before == after == expected_inputs','"EXACT_SIX_CASE_REPORTS"','"ZERO_GROUP_CASE_EXCEPTION_"','"EXACT_CASE_IDENTITIES_"','"ALL_WHOLE_INPUTS_UNCHANGED"'])check("strict_case_receipt:"+text,runner.includes(text)||workflow.includes(text));
const allIds=now.commands.slice(0,4).map(c=>constant(c.argv[4],"EXPECTED_IDS"));
check("owned_group_domain",canon(allIds.map(x=>x.length))===canon([266,138,44,38]));
const dummy=()=>({bytes:4194304,sha256:"f".repeat(64),git_blob:"f".repeat(40)});
const summaries=groups.map(g=>({source:g.source,count:g.count,tests_run:g.count,status:"PASS",report:dummy(),report_file:g.report,errors:0,failures:0,skipped:0,expected_failures:0,unexpected_successes:0}));
const report=(i,count,mp,ic)=>({count,case_ids:allIds[i],report:dummy(),test_map:mp,complete_inputs_before_after:ic,groups:i===0?summaries:null,current_origin_selection:null});
const summary={diagnostic:"PUBLIC_HISTORICAL266_GZIP138_PUBLISHER44_CODEC_ACCOUNTING38_SUCCESS",target:now.target,configuration:H.pin(S.pairs[1].after.complete_utf8),result:dummy(),historical266:report(0,266,H.pin(S.pairs[0].after.complete_utf8),107),binding138:report(1,138,constant(now.commands[1].argv[4],"EXPECTED_MAP_PIN"),12),offline_publisher44:report(2,44,null,5),codec_accounting38:report(3,38,null,11),phase_receipts:Object.fromEntries(now.commands.map((c,i)=>[String(5+i).padStart(3,"0")+"-"+c.stage,dummy()])),whole_dispatcher_parse_and_import:"PASS",unfiltered_repository_discovery:"PASS; case count not inferred",changed_paths:[],complete_streams_and_cleanup:true,current_origin_selection:null,native_acceptance:null,production_DATA:null,final39_or_publisher_acceptance:null};
const encoded=JSON.stringify(summary)+"\n";
check("bounded_ASCII_success_model",/^[\x00-\x7f]*$/.test(encoded)&&H.pin(encoded).bytes===59837&&H.pin(encoded).bytes<=65536);
return{schema:"p196.fixed176.current266-CI.independent-source-review.v1",status:"PASS_SOURCE_ONLY",conditions:checks.length,checks,target:I.target,base_ci:I.ci_parent,
whole_source:H.pin(SOURCEraw),whole_input:H.pin(INPUTraw),whole_runtime:H.pin(runtimeRaw),physical_adoption:H.pin(adoptionRaw),
author_replay:{conditions:291,expected_result:S.expected_result,qualification:"Reproduced separately against all eight whole exact inputs; not Python execution."},
scope:{operations:"3M",retained_historical_methods:226,new_methods:40,other_literal_groups:[138,44,38],owned_total:486,full_unfiltered_discovery:true,phases:14,input_files:107,input_bytes:20842622,read_only:true},
success_summary_model:{maximum_bytes:59837,cap:65536,headroom:5699,qualification:"Exact ASCII fixed-domain model with each variable record byte count set to its allowed 4MiB maximum; not an actual execution report."},
limitations:{actual_CI_tree_review:false,Python_executed:false,original_endpoints:0,ref_mutations:0,origin_profile_admission:false,native_acceptance:false,final39_or_publisher_acceptance:false}};
};