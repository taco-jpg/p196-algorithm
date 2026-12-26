function reviewStd58(d,H){
 const checks=[],details={inverses:[],blocks:[],fixtures:[],subjects:[]};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
 const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 function txt(label,a,b,ops){
  function apply(s,reverse){for(const [i,o] of (reverse?[...ops].reverse():ops).entries()){
   const from=reverse?o.after:o.before,to=reverse?o.before:o.after;
   const pos=reverse?o.positions_after:o.positions_before;
   if(pos){for(const p of [...pos].sort((x,y)=>y-x)){ck(label+"/"+reverse+"/"+i+"/"+p,s.slice(p,p+from.length)===from);s=s.slice(0,p)+to+s.slice(p+from.length);}}
   else{ck(label+"/"+reverse+"/"+i,s.split(from).length-1===(o.occurrences??o.count));s=s.split(from).join(to);}
  }return s;}
  const forward=apply(a,false),inverse=apply(b,true);
  ck(label+"/whole_forward",forward===b);ck(label+"/whole_inverse",inverse===a);
  details.inverses.push({label,operations:ops.length,before:H.pin(a),after:H.pin(b),forward:forward===b,inverse:inverse===a});
 }
 function json(label,a,b,ops){
  const A=JSON.parse(a),B=JSON.parse(b),f=copy(A),r=copy(B);
  for(const o of ops){ck(label+"/before/"+o.key,o.op==="add"?!Object.hasOwn(f,o.key):eq(f[o.key],o.before));f[o.key]=copy(o.after);}
  for(const o of [...ops].reverse()){ck(label+"/after/"+o.key,eq(r[o.key],o.after));if(o.op==="add")delete r[o.key];else r[o.key]=copy(o.before);}
  ck(label+"/whole_forward_bytes",JSON.stringify(f,null,2)+"\n"===b);
  ck(label+"/whole_inverse_bytes",JSON.stringify(r,null,2)+"\n"===a);
  details.inverses.push({label,operations:ops.length,before:H.pin(a),after:H.pin(b),forward:eq(f,B),inverse:eq(r,A)});
 }
 function blocks(s){
  const ms=[...s.matchAll(/^(?:def|class) (\w+)[(:]/gm)];
  return ms.map((m,i)=>{let e=ms[i+1]?.index??s.length,p=s.indexOf("\nif __name__",m.index);if(p>=0)e=Math.min(e,p);return{name:m[1],full:s.slice(m.index,e).trimEnd()+"\n"};});
 }
 function methods(s){const ms=[...s.matchAll(/^    def (\w+)\(/gm)];return ms.map((m,i)=>({name:m[1],full:s.slice(m.index,ms[i+1]?.index??s.indexOf("\ndef main(",m.index)).trimEnd()+"\n"}));}
 function constant(s,name){
  const p=s.indexOf(name+" = ")+name.length+3;if(p<name.length+3)throw Error(name);
  let n=0,q=false,esc=false;
  for(let i=p;i<s.length;i++){const c=s[i];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')q=false;continue;}
   if(c==='"')q=true;else if(c==="["||c==="{")n++;else if(c==="]"||c==="}"){if(--n===0)return JSON.parse(s.slice(p,i+1));}}
  throw Error("constant "+name);
 }
 const I=d.inputs,C=I.controller.text,F=I.fixture.text,W=I.workflow.text,V=JSON.parse(I.inventory.text),G=JSON.parse(I.config.text);
 for(const [k,x] of Object.entries(I))ck("pin/"+k,eq(H.pin(x.text),x.pin));
 txt("controller",I.controller_before.text,C,d.controller_delta.operations);
 txt("fixture",I.fixture_before.text,F,d.fixture_delta.operations);
 txt("workflow",I.workflow_before.text,W,d.config_delta.workflow.operations);
 json("inventory",I.inventory_before.text,I.inventory.text,d.inventory_delta.operations);
 json("config",I.config_before.text,I.config.text,d.config_delta.inputs.operations);
 const old=blocks(I.controller_before.text),now=blocks(C),changed=[];
 ck("22_top_blocks",old.length===22&&now.length===22);
 for(const a of now){const b=old.find(x=>x.name===a.name),same=b&&a.full===b.full;
  ck("prior_block/"+a.name,!!b);if(!same)changed.push(a.name);
  details.blocks.push({name:a.name,unchanged:!!same,before:b?.full,after:a.full,before_pin:b?H.pin(b.full):null,after_pin:H.pin(a.full)});
 }
 ck("four_changed_blocks",eq(changed,["audit_axioms","emit_retained_text","validate_scope","main"]));
 const fa=methods(F),fb=methods(I.fixture_before.text),ids=[],equal=[];
 for(const a of fa){const id=/^test_(\d\d)_/.exec(a.name)?.[1],b=id?fb.find(x=>x.name.startsWith("test_"+id+"_")):fb.find(x=>x.name===a.name),same=b&&b.full===a.full;
  if(id){ids.push(Number(id));if(same)equal.push(Number(id));}
  details.fixtures.push({name:a.name,unchanged:!!same,before:b?.full,after:a.full,before_pin:b?H.pin(b.full):null,after_pin:H.pin(a.full)});
 }
 ck("all20_cases",eq(ids,Array.from({length:20},(_,i)=>i+1)));
 ck("12_exact_test_bodies",eq(equal,[2,4,5,6,7,8,9,10,12,13,14,15]));
 const S=constant(C,"SUBJECTS"),P=constant(C,"PREVIOUS_SOURCE_PINS"),M=constant(C,"EXPECTED_IMPORTS"),A=constant(C,"EXPECTED_AXIOM_COMMANDS"),R=constant(C,"SOURCE_REVIEW");
 ck("58_exact_subjects",S.length===58&&eq(S,V.subjects.map(x=>[x.module,x.source.git_blob])));
 ck("58_import_nodes",Object.keys(M).length===58&&eq(M,V.imports));
 ck("one_full_source_peer",eq(V.source_reviews,[R])&&eq(G.source_reviews,[R])&&eq(R,I.source_peer.pin));
 ck("source_peer_index",eq(d.source_peer.current_source_index,I.source_index.pin));
 ck("CP147_commit",V.source_checkpoint===d.checkpoint.sha&&G.source_checkpoint===d.checkpoint.sha);
 ck("CP147_tree",V.source_checkpoint_tree===d.checkpoint.tree.sha);
 ck("CP147_sole_parent",eq(d.checkpoint.parents.map(x=>x.sha),[V.source_checkpoint_parent]));
 const scope={subjects:58,original_research_dependencies:0,total_repository_modules:58,new_source_axiom_commands:59,old_source_compiles:0,old_proof_replays:0,original_actions_artifact_downloads:0,canonical_acceptance:false,ledger_adoption:false};
 ck("fixed_scope",eq(V.scope,scope)&&eq(G.scope,scope));
 ck("no_research_payload",eq(V.original_objects,[])&&V.foundation_bundle===null&&eq(V.external,["Std"]));
 ck("inert",G.ready===false&&V.ready===false);
 ck("20_fixtures",G.required_synthetic_tests===20);
 for(const [k,n] of [["controller","controller"],["tests","fixture"],["restoration","inventory"]])ck("config_binding/"+k,eq(G[k],I[n].pin));
 ck("limits_unchanged",eq(G.limits,JSON.parse(I.config_before.text).limits));
 ck("toolchain_unchanged",eq(G.toolchain,JSON.parse(I.config_before.text).toolchain)&&eq(V.toolchain,JSON.parse(I.inventory_before.text).toolchain));
 const available=new Set(["Std"]);let prints=0;
 for(const row of V.subjects){
  const m=row.module,s=d.sources[m],ix=d.source_index.files.find(x=>x.module===m),px=d.previous_index.files.find(x=>x.module===m);
  ck("source_pin/"+m,eq(s.pin,row.source));
  ck("committed_path/"+m,s.commit===V.source_checkpoint&&s.path===row.committed_source.path);
  ck("source_index/"+m,ix.git_blob===row.source.git_blob&&ix.bytes===row.source.bytes&&ix.sha256===row.source.sha256);
  ck("previous_source/"+m,px.git_blob===row.previous_uninvoked_source.git_blob&&px.bytes===row.previous_uninvoked_source.bytes&&px.sha256===row.previous_uninvoked_source.sha256&&P[m]===px.git_blob);
  const im=[...s.text.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),ns=[...s.text.matchAll(/^namespace\s+(\S+)$/gm)][0]?.[1];
  const ac=[...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].startsWith(ns+".")?x[1]:ns+"."+x[1]);
  ck("imports/"+m,eq(im,row.imports)&&eq(im,M[m]));ck("topology/"+m,im.every(x=>available.has(x)));
  ck("namespace/"+m,ns===row.declaration_namespace);ck("prints/"+m,eq(ac,row.axiom_commands)&&eq(ac,A[m]));
  ck("fixed_source_path/"+m,row.stored_source==="source/"+m.replaceAll(".","/")+".lean.txt");
  ck("subject_status/"+m,row.prior_status==="NOT_INVOKED");ck("subject_peer/"+m,eq(row.source_review,R));
  prints+=ac.length;available.add(m);details.subjects.push({module:m,source:s.pin,commit:s.commit,path:s.path,imports:im,axiom_commands:ac});
 }
 ck("59_prints",prints===59);
 const body=n=>now.find(x=>x.name===n).full;
 const requirements=[
 ["source_bound_audit",body("audit_axioms").includes('commands == EXPECTED_AXIOM_COMMANDS[module]')],
 ["audit_allowed_axioms",body("audit_axioms").includes('set(axioms) <= ALLOWED_AXIOMS')],
 ["dependency_blocking",body("main").includes('if not prerequisites <= passed:')],
 ["no_existing_subject_output",body("main").includes('"subject object already exists"')],
 ["exact_compile_limits",body("main").includes('1200, 6442450944, 67108864, 33554432')&&body("main").includes('"-j1"')],
 ["raw_before_audit",body("main").indexOf('shutil.copyfile(object_path, retained_object)')<body("main").indexOf('audit = audit_axioms(')],
 ["raw_before_envelope",body("main").indexOf('shutil.copyfile(object_path, retained_object)')<body("main").indexOf('original_envelope(data')],
 ["failed_partial_retained",body("main").includes('"PARTIAL_UNACCEPTED.olean.bin"')],
 ["unknown_process_lower_bound",body("main").includes('result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])')],
 ["tokens_removed",body("main").includes('env.pop("GH_TOKEN", None)')&&body("main").includes('env.pop("GITHUB_TOKEN", None)')],
 ["single_import_root",body("main").includes('env["LEAN_PATH"] = str(new_library)')],
 ["workflow_fixture_first",W.indexOf("run 20 synthetic controller cases")<W.indexOf("Verify the fifty-eight new Std-only subjects")],
 ["workflow_digest",W.split(H.pin(I.config.text).sha256).length-1===1],
 ["read_only_permissions",W.includes("permissions:\n  contents: read")],
 ["one_attempt_latch",W.includes('os.environ["GITHUB_RUN_ATTEMPT"] != "1"')],
 ["pinned_actions",W.includes("actions/checkout@"+G.actions.checkout)&&W.includes("actions/upload-artifact@"+G.actions.upload_artifact)],
 ["live_stdout_and_complete_file",W.includes("python3 -u")&&W.includes('tee "$RUNNER_TEMP/p196-clock-five-cell-std58-source-control/STDOUT.txt"')],
 ["both_pipeline_statuses",W.includes('controller_pipeline=("${PIPESTATUS[@]}")')&&W.includes('exit "$stdout_tee_rc"')],
 ["always_upload_originals",W.includes("if: always()")&&W.includes("p196-clock-five-cell-std58-source-work/new-lib/")&&W.includes("overwrite: false")],
 ["65_and75_bounds",W.includes("timeout-minutes: 75")&&W.includes("65m python3 -u")],
 ["fixture_literal",F.includes(I.controller.pin.git_blob)&&F.includes(I.controller.pin.sha256)],
 ["fixture_report_cli",F.includes('parser.add_argument("--report", required=True)')&&W.includes("--report")],
 ["wrong_namespace_negative",F.includes('self.assertNotEqual(wrong_name, row["axiom_commands"][0])')],
 ["blocked57_truthful",F.includes('self.assertEqual(len(blocked), 57)')&&F.includes('self.assertNotIn("execution", row)')],
 ["fixture_count_exit",F.includes('suite.countTestCases() != 20')&&F.includes('return 0 if report["status"] == "PASS" else 1')],
 ["actual_fixture_pins",["git_blob","bytes","sha256"].every(k=>d.fixture_result.controller[k]===I.controller.pin[k]&&d.fixture_result.inventory[k]===I.inventory.pin[k])],
 ["actual_fixture20_pass",d.fixture_result.status==="PASS"&&d.fixture_result.tests_run===20&&d.fixture_result.failures===0&&d.fixture_result.errors===0&&d.fixture_result.Lean_invocations===0],
 ["actual_fixture_process",eq(d.fixture_process.report,I.fixture_result.pin)&&d.fixture_process.returncode===0&&d.fixture_process.wall_limit_seconds===120&&d.fixture_process.address_space_limit_bytes===2147483648],
 ["actual_AST_qualification",d.ast_result.status==="PASS"&&d.ast_result.Lean_invocations===0&&d.ast_result.fixture_invocations===0&&d.ast_result.controller_main_invocations===0]
 ];
 for(const [n,p] of requirements)ck(n,p);
 return{schema:"p196-std58-independent-full-source-config-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,controller_blocks:22,controller_unchanged:18,fixture_cases:20,unchanged_test_bodies:12,subjects:58,prints,original_research_objects:0},checks,details,qualification:"Independent text/API/import/committed-source review. Retained author fixture and AST outcomes are separately bound. No reviewer Python, fixture, Lean, model or payload execution; no native outcome or activation is asserted."};
}
