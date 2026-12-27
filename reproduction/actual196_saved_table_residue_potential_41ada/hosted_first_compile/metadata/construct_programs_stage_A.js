function constructResiduePrograms(inputs,C){
 const programs={},edits={};
 const paths=['restore_inputs.py','require_actual_dependencies.py','install_new_source.py','compile_source/harness/compile_new_module.py','run_first_compile.py','official/run_same_object.py','official/replay_owned_module.py','print_retained_diagnostics.py','owned_decoder/decode_owned_original.js','workflow.yml.draft'];
 const apply=(path,before,after,expected=null)=>{const s=programs[path],n=s.split(before).length-1;if(!before||n===0||(expected!==null&&n!==expected))throw Error('construction selector '+path+' '+JSON.stringify(before)+' count '+n);programs[path]=s.split(before).join(after);edits[path].push({before,after,occurrences:n});};
 for(const path of paths){programs[path]=inputs[path].raw;edits[path]=[];}
 const names=[[C.donor.prefix,C.package],['reproduction/actual196_candidate110_split21_41ada/persistent_quotient_separation_0001/source_preparation',C.source_prefix],['GuardedHornSeparation0001',C.name],['guarded_horn_separation_0001',C.slug],['guarded-horn-separation-0001',C.kebab],['GUARDED_HORN_SEPARATION_0001',C.upper]];
 for(const path of paths)for(const [a,b]of names)if(programs[path].includes(a))apply(path,a,b);
 const shortOld='["accepted_input_requires_separation", "actual196_quotient_split_required"]',shortNew=JSON.stringify(C.endpoints).replace(/,/g,', ');
 apply('official/run_same_object.py',shortOld,shortNew,2);
 const fullOld='["Agent104.DFASafety.NativeRefinements.'+C.name+'.accepted_input_requires_separation","Agent104.DFASafety.NativeRefinements.'+C.name+'.actual196_quotient_split_required"]';
 apply('run_first_compile.py',fullOld,JSON.stringify(C.endpoints.map(x=>C.namespace+'.'+x)),1);
 for(const p of ['official/run_same_object.py','run_first_compile.py'])for(const [a,b]of [["['endpoint_count'] == 2","['endpoint_count'] == 3"],["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 3"],["fresh_endpoint_audits=2","fresh_endpoint_audits=3"],["['fresh_endpoint_audits'] == 2","['fresh_endpoint_audits'] == 3"],["'target_axiom_print_commands': 2","'target_axiom_print_commands': 3"],['fresh two-endpoint audit','fresh three-endpoint audit'],['audit two endpoints','audit three endpoints'],['accepted two endpoint statements','accepted three endpoint statements'],['the two exact endpoints','the three exact endpoints']])if(programs[p].includes(a))apply(p,a,b);
 apply('compile_source/harness/compile_new_module.py','ap.add_argument("--seconds",type=int,default=60)','ap.add_argument("--seconds",type=int,default=120)',1);
 apply('official/replay_owned_module.py','def main():',"STEP_TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}\ndef main():",1);
 apply('official/replay_owned_module.py',"'timeout_per_step':60","'timeout_per_step':120,'stage_timeout_seconds':dict(STEP_TIMEOUTS)",1);
 apply('official/replay_owned_module.py','timeout=60,preexec_fn=limits','timeout=STEP_TIMEOUTS[kind],preexec_fn=limits',1);
 apply('official/replay_owned_module.py',"'stage':kind,'command':cmd","'stage':kind,'timeout_seconds':STEP_TIMEOUTS[kind],'command':cmd",1);
 apply('official/run_same_object.py',"cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120",1);
 apply('official/run_same_object.py',"'timeout_seconds': 60, 'address_space_limit_bytes'","'timeout_seconds': step['timeout_seconds'], 'address_space_limit_bytes'",1);
 apply('official/run_same_object.py',"plan['official_timeout_per_step'] == 60","plan['official_timeout_per_step'] == 120 and\n         plan['official_kernel_timeout_seconds'] == 120 and plan['fresh_axiom_audit_timeout_seconds'] == 60",1);
 apply('official/run_same_object.py',"rec['timeout_per_step'] == 60","rec['timeout_per_step'] == 120 and\n             rec['stage_timeout_seconds'] == {'official_kernel_replay':120,'imported_axiom_audit':60}",1);
 apply('official/run_same_object.py',"helper.NS = 'P196.FoldedDFAMonitor.NativeRefinements.'","need(helper.STEP_TIMEOUTS == {'official_kernel_replay':120,'imported_axiom_audit':60}, 'Exact separate official stage limits')\n    helper.NS = 'P196.FoldedDFAMonitor.NativeRefinements.'",1);
 apply('official/run_same_object.py',"[[step['stage'], step['command']] for step in steps] == expected and","[[step['stage'], step['command']] for step in steps] == expected and\n             [step['timeout_seconds'] for step in steps] == [120, 60] and",1);
 apply('official/run_same_object.py',"'finite_label_first_official_helper'","'saved_table_residue_first_official_helper'",1);
 apply('run_first_compile.py',"cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120",1);
 apply('run_first_compile.py',"plan['first_timeout_seconds'] == 60 and plan['official_timeout_per_step'] == 60","plan['first_timeout_seconds'] == 120 and plan['official_timeout_per_step'] == 120 and\n         plan['official_kernel_timeout_seconds'] == 120 and plan['fresh_axiom_audit_timeout_seconds'] == 60",1);
 apply('run_first_compile.py',"'--seconds', '60'","'--seconds', '120'",1);
 apply('run_first_compile.py',"child(plan['compiler_command'], STATE / 'compile_helper.log', 180, sanitized_environment())","child(plan['compiler_command'], STATE / 'compile_helper.log', 240, sanitized_environment())",1);
 apply('run_first_compile.py',"child(command, STATE / 'official_wrapper.log', 180, sanitized_environment())","child(command, STATE / 'official_wrapper.log', 300, sanitized_environment())",1);
 apply('require_actual_dependencies.py','before GuardedHorn restoration','before SavedTableResiduePotential restoration',1);
 apply('workflow.yml.draft','/first_compile/source_api_review.json','/first_compile/source_api_review.json\n            /workspace/scratch/41adaf5a294f/'+C.slug+'/first_compile/source_api_evidence.json\n            /workspace/scratch/41adaf5a294f/'+C.slug+'/first_compile/source_Root_API_review.json',1);
 return {programs,edits,stage:'NEW_SOURCE_CONSTRUCTION_DRAFT_DATA_AND_ROOT_BINDINGS_PENDING'};
}
