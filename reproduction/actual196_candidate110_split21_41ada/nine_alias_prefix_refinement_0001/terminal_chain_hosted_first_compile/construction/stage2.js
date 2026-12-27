function deriveTerminalChainPrograms(state,i,H){
 const f=state.files,C=state.config,derivations={},J=x=>JSON.stringify(x,null,2)+"\n";
 state.replacements.push(["rolling_pair_residue_collision_current_accepted_dependencies","nine_alias_terminal_chain_current_accepted_dependencies"]);
 function add(path,raw,existing=false){f[path]={raw,pin:H.pinText(raw),existing};return f[path].pin;}
 function derive(path,extra=[]){
  let raw=i[path].raw;const original=raw,ops=[];
  function replace(before,after,label,required=false){
   if(before===after)return;
   const count=raw.split(before).length-1;if(!count){if(required)throw Error("Missing current derivative span "+path+": "+label);return;}
   const offsets=[];let at=0;while((at=raw.indexOf(before,at))!==-1){offsets.push(at);at+=before.length;}
   const beforePin=H.pinText(raw);raw=raw.split(before).join(after);
   ops.push({kind:"exact_literal_substitution",label,before,after,count,utf16_offsets_before:offsets,before_pin:beforePin,after_pin:H.pinText(raw)});
  }
  if(path!=="official/replay_owned_module.py"){for(const[a,b]of state.replacements)replace(a,b,"current target name/path/source/API identity");for(const row of extra)replace(...row);}
  let inverse=raw;
  for(const op of [...ops].reverse()){
   let shift=0;const positions=[];
   for(const off of op.utf16_offsets_before){const at=off+shift;if(inverse.slice(at,at+op.after.length)!==op.after)throw Error("Inverse position mismatch "+path);positions.push(at);shift+=op.after.length-op.before.length;}
   for(const at of positions.reverse())inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
  }
  if(inverse!==original)throw Error("Inverse bytes mismatch "+path);
  const pin=add(path,raw,path==="official/replay_owned_module.py");
  derivations[path]={schema:"p196.exact_current_program_derivative.v1",source_path:path,donor_commit:C.donor_commit,donor_pin:i[path].pin,current_pin:pin,operation_count:ops.length,substitutions:ops.reduce((n,r)=>n+r.count,0),operations:ops,inverse_exact:true,subject_program_evaluated:false};
 }
 const g=i["require_actual_dependencies.py"].raw;
 const begin=g.indexOf("    need(root_review['source_commit']"),end=g.indexOf("    need(verification['schema']",begin);
 if(begin<0||end<0)throw Error("Root schema span absent");
 const before=g.slice(begin,end);
 const after="    need(root_review['schema'] == 'p196.root.nine_alias_terminal_chain.source_API_adoption.v1' and\n"+
 "         root_review['reviewer'] == 'Root' and root_review == source_review and\n"+
 "         plan['source_API_roles_alias_one_exact_Root_record'] is True and\n"+
 "         plan['source_api_review_commit'] == plan['Root_source_API_commit'] and\n"+
 "         plan['source_api_review_sha256'] == plan['Root_source_api_review_sha256'] and\n"+
 "         root_review['source_commit'] == plan['compile_preparation_commit'] and\n"+
 "         root_review['source']['sha256'] == plan['source_sha256'] and\n"+
 "         root_review['source']['git_blob'] == plan['source_git_blob'] and\n"+
 "         root_review['source']['bytes'] == plan['source_bytes'] and\n"+
 "         root_review['module'] == MODULE and root_review['source_API_compatible'] is True and\n"+
 "         root_review['direct_imports'] == ['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'] and\n"+
 "         root_review['accepted_dependency_count'] == 13 and\n"+
 "         root_review['prospective_complete_closure'] == 14 and\n"+
 "         root_review['endpoint_count'] == 3 and root_review['endpoints'] == plan['endpoints'] and\n"+
 "         root_review['new_physical_check_obligations'] == 7 and\n"+
 "         root_review['accepted_side_premise_explicit'] is True and\n"+
 "         root_review['closed_and_safe_premises_explicit'] is True and\n"+
 "         root_review['Lean_status'] == 'UNCOMPILED' and root_review['object'] is None and\n"+
 "         type(root_review['compiler_calls']) is int and root_review['compiler_calls'] == 0 and\n"+
 "         root_review['reviewer_physical_evaluations'] == 0 and\n"+
 "         root_review['reviewer_checkBadChain_invocations'] == 0 and\n"+
 "         root_review['reviewer_old_proof_replays'] == 0 and\n"+
 "         root_review['full_kernel_acceptance'] is False,\n"+
 "         'Exact sole independent Root source/API record and uncompiled terminal-chain scope')\n";
 derive("require_actual_dependencies.py",[
  ["before Rolling collision restoration","before TerminalChain restoration","current description",true],
  ["== 4232","== "+C.source.bytes,"exact source bytes",true],
  [before,after,"genuine direct Root independent source/API schema and shared exact aliases",true],
  ["binding['distinct_payloads'] == len(contents) == 35","binding['distinct_payloads'] == len(contents) == "+C.distinct_payloads,"deduplicated current evidence contents",true],
  ["len(git_rows) == 20 and len(index['entries']) == 20","len(git_rows) == "+C.checkout.count+" and len(index['entries']) == "+C.checkout.count,"current checkout payload count",true],
  ["transport['checkout']['unique_payloads'] == 20","transport['checkout']['unique_payloads'] == "+C.checkout.count,"current transport payload count",true]
 ]);
 const restorer=i["restore_inputs.py"].raw;
 const oldIndexBytes=restorer.match(/^CHECKOUT_INDEX_BYTES = \d+$/m)?.[0],oldTree=restorer.match(/^CHECKOUT_TREE = '.+'$/m)?.[0];
 if(!oldIndexBytes||!oldTree)throw Error("Checkout constants absent");
 derive("restore_inputs.py",[
  [i["expected/requirements.json"].pin.sha256,f["requirements.json"].pin.sha256,"current requirements digest",true],
  [i["checkout_payload_index.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256,"current checkout index digest",true],
  [oldIndexBytes,"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,"current index byte length",true],
  [oldTree,"CHECKOUT_TREE = '"+C.checkout.tree+"'","exact current checkout tree",true],
  ["len(index['entries']) == 20","len(index['entries']) == "+C.checkout.count,"current checkout rows",true],
  ["index['entry_count'] == 20","index['entry_count'] == "+C.checkout.count,"current checkout entry count",true],
  ["== 1235773","== "+C.checkout.bytes,"current checkout total bytes",true],
  ["len(contents) == int('35')","len(contents) == int('"+C.distinct_payloads+"')","current distinct payload count",true]
 ]);
 derive("compile_source/harness/compile_new_module.py",[[i["expected/execution_inputs.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,"current protected-input contract digest",true]]);
 const oldNames=JSON.parse(i["accepted/plan.json"].raw).endpoints.map(n=>n.split(".").pop());
 const names=a=>"["+a.map(x=>JSON.stringify(x)).join(", ")+"]";
 derive("official/run_same_object.py",[
  ["SOURCE_BYTES = 4232","SOURCE_BYTES = "+C.source.bytes,"exact current source size",true],
  [names(oldNames),names(C.endpoints),"three exact endpoint short names",true],
  ["endpoint['endpoint_count'] == 7","endpoint['endpoint_count'] == 3","current endpoint count",true],
  ["review['endpoint_count'] == 7","review['endpoint_count'] == 3","review endpoint count",true],
  ["fresh_endpoint_audits=7","fresh_endpoint_audits=3","invocation endpoint count",true],
  ["'fresh_endpoint_audits': 7","'fresh_endpoint_audits': 3","report endpoint count",true],
  ["audit seven endpoints","audit three endpoints","current description",true],
  ["accepted seven endpoint statements","accepted three endpoint statements","current description",true]
 ]);
 derive("official/replay_owned_module.py");derive("workflow.yml.draft");derive("print_retained_diagnostics.py");derive("owned_decoder/decode_owned_original.js");
 for(const[path,d]of Object.entries(derivations))add("derivations/"+path.replaceAll("/","__")+".json",J(d));
 for(const path of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){const old=i["helpers/"+path];f[path]={...old,existing:true};f["helpers/"+path]={...old,existing:true};}
 state.files=f;state.derivations=derivations;return state;
}
