return (function(I,H){
 const checks=[];function ok(label,pass,detail=null){checks.push({label,pass:!!pass,detail});if(!pass)throw Error(label);}
 const pin=(raw)=>H.pin(raw),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [name,v]of Object.entries(I.bodies))ok("whole identity "+name,same(pin(v.raw),v.identity),v.identity);
 for(const pair of I.correspondence.value.pairs){
  ok("pair whole before "+pair.label,same(pin(pair.before.complete_utf8),pair.before.identity));
  ok("pair whole after "+pair.label,same(pin(pair.after.complete_utf8),pair.after.identity));
  let raw=pair.before.complete_utf8;
  for(const [i,s]of pair.forward.stages.entries()){
   ok(pair.label+" forward "+i+" before identity",same(pin(raw),s.before_identity));
   ok(pair.label+" forward "+i+" exact span",raw.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before);
   ok(pair.label+" forward "+i+" UTF8 offset",H.utf8(raw.slice(0,s.offset_utf16)).length===s.offset_utf8);
   raw=raw.slice(0,s.offset_utf16)+s.after+raw.slice(s.offset_utf16+s.before.length);
   ok(pair.label+" forward "+i+" after identity",same(pin(raw),s.after_identity));
  }
  ok(pair.label+" whole forward",raw===pair.after.complete_utf8);
  for(const [i,s]of [...pair.forward.stages].reverse().entries()){
   ok(pair.label+" inverse "+i+" exact span",raw.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after);
   raw=raw.slice(0,s.offset_utf16)+s.before+raw.slice(s.offset_utf16+s.after.length);
   ok(pair.label+" inverse "+i+" whole stage",same(pin(raw),s.before_identity));
  }
  ok(pair.label+" whole inverse",raw===pair.before.complete_utf8);
 }
 const before=I.bodies.failed_bootstrap.raw,current=I.bodies.current_bootstrap.raw;
 function decls(s){
  const matches=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];
  const end=s.indexOf('if __name__=="__main__":');
  return Object.fromEntries(matches.map((m,i)=>[m[1],s.slice(m.index,i+1<matches.length?matches[i+1].index:end>=0?end:s.length).trimEnd()]));
 }
 const b=decls(before),a=decls(current),changed=["run_process","run_worker","upload_evidence","retain","main"],added=["critical_capture_directory","critical_source","capture_critical","publish_critical"];
 ok("43 predecessor declarations",Object.keys(b).length===43);
 ok("47 current declarations",Object.keys(a).length===47);
 for(const n of Object.keys(b))ok("declaration scope "+n,changed.includes(n)?a[n]!==b[n]:a[n]===b[n]);
 ok("only four added declarations",same(Object.keys(a).filter(n=>!(n in b)),added));
 for(const n of added)ok("no direct new process or original API in "+n,!/subprocess|\/actions\/|urlopen|urllib|exec\(|eval\(/.test(a[n]));
 const constant=(s,n)=>s.split("\n").find(x=>x.startsWith(n+" = "));
 for(const n of ["CANDIDATE","ASSEMBLY_FENCE","TRANSPORT_FENCE","BASE","SOURCE_CUT","SOURCE_TREE","DATA_PIN","SIDECAR_CONTEXT_PIN","WORKER_PACKET","WORKER_MANIFEST","WORKER_REVIEW","RUNTIME_POLICY","MAX_INPUT","MAX_INPUT_TOTAL","MAX_GIT_JSON","MAX_CUSTODY_FILES"])
  ok("fixed existing literal "+n,constant(before,n)===constant(current,n));
 ok("author exclusion names current author",constant(current,"AUTHOR")==='AUTHOR = "/root/union_lean_inputs"');
 ok("same clock function",a.clock===b.clock);
 ok("same child timeout and grace path",a.run_worker.includes("7500,grace=80,allow_failure=True)")&&a.retain.includes("root,1220,grace=20,"));
 ok("original file/type/stability inventory exact",a.all_files===b.all_files);
 ok("materialization/test/context/map algorithms exact",["materialize","focused_tests_preflight","checkpoint_export_tests_preflight","materialize_documentation_contexts","materialize_map_preimages"].every(n=>a[n]===b[n]));
 ok("capture before bulk path",a.retain.indexOf('critical_remote=publish_critical(capture)')<a.retain.indexOf('joined=fresh_dir(root/"outer/bootstrap-originals")'));
 ok("capture only materialization inventory differs",a.retain.includes('entry_limit=MAX_MATERIALIZE_ENTRIES if name=="bootstrap-evidence" else 2048')&&a.retain.includes('total_limit=128*1024**2'));
 ok("same-copy fail closed",a.capture_critical.includes('read(target,MAX_INPUT)==raw')&&a.capture_critical.includes('"Captured source disappeared"'));
 ok("single-link critical source",a.critical_source.includes('before.st_nlink==1'));
 ok("run root only after loaded",a.run_worker.indexOf('CAPTURE_ROOT=root')>a.run_worker.indexOf('loaded(args,"run")'));
 ok("retain root after source review",a.retain.indexOf('CAPTURE_ROOT=root')>a.retain.indexOf('"UNION_ACCOUNTING_BOOTSTRAP_SOURCE",source_binding())'));
 ok("remote full readback is reused",a.upload===b.upload&&a.fetch===b.fetch&&a.api===b.api);
 ok("flushed pin after remote full upload",a.publish_critical.indexOf('remote=upload(raw')<a.publish_critical.indexOf('flush=True'));
 ok("shared entry and bytes charge",a.upload_evidence.includes('count=EVIDENCE_USED["entries"]')&&a.upload_evidence.includes('total=EVIDENCE_USED["bytes"]')&&a.upload_evidence.includes('EVIDENCE_USED.update(entries=count,bytes=total)'));
 ok("limits unchanged in shared charge",a.upload_evidence.includes('count<=MAX_CUSTODY_FILES and total<=1024**3'));
 ok("nonzero result stays nonzero",a.main.includes('if result==0:\n                result=1')&&a.main.endsWith("return result"));
 const oldTests=I.bodies.old_tests.raw,newTests=I.bodies.current_tests.raw;
 function methods(s){const ms=[...s.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf('if __name__=="__main__":')).trimEnd()]));}
 const ot=methods(oldTests),nt=methods(newTests);
 for(const n of Object.keys(ot))ok("exact old SOURCE method/helper "+n,ot[n]===nt[n]);
 ok("nine old SOURCE test methods",Object.keys(ot).filter(x=>x.startsWith("test_")).length===9);
 ok("twenty current SOURCE methods",Object.keys(nt).filter(x=>x.startsWith("test_")).length===20);
 ok("current fixture source guard",newTests.includes(I.bodies.current_bootstrap.identity.sha256));
 ok("fixture actual parser available",newTests.includes('("need","encoded","parse","pin"'));
 for(const name of ["test_10_real_inventory_derived_boundary_and_old_limit","test_11_actual_materialization_command_bound","test_12_exact_fixed_capture_and_remote_complete_readbacks","test_13_actual_retain_publishes_before_forced_bulk_failure","test_14_absence_is_explicit_without_invented_outcome","test_15_redirected_and_shared_files_are_rejected","test_16_file_aggregate_and_changed_copy_boundaries","test_17_exact_phase_root_and_attempt_are_required","test_18_remote_failure_keeps_complete_local_originals","test_19_cumulative_custody_limits_do_not_expand","test_20_main_preserves_failure_and_captures_retain_exception"])
  ok("owned fixture present "+name,!!nt[name]);
 const packet=JSON.parse(I.bodies.worker_packet.raw);
 ok("whole worker packet unchanged",same(pin(I.bodies.worker_packet.raw),I.fixed.worker_packet));
 ok("15 whole worker records",packet.records.length===15);
 for(const r of packet.records)ok("worker record exact "+r.path,same(pin(r.complete_utf8),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const W=Object.fromEntries(packet.records.map(r=>[r.path,r.complete_utf8]));
 ok("20 mandatory focused methods literal",(W["test_union_accounting.py"].match(/^\s+def test_/gm)||[]).length===20);
 ok("16 mandatory checkpoint methods literal",(W["test_checkpoint_output_accounting.py"].match(/^\s+def test_/gm)||[]).length===16);
 const oldC=JSON.parse(I.bodies.old_contract.raw),C=JSON.parse(I.bodies.current_contract.raw),M=JSON.parse(I.bodies.current_manifest.raw),recipe=JSON.parse(I.bodies.current_recipe.raw);
 ok("whole budget object unchanged",same(oldC.budget,C.budget));
 ok("whole resource-bound object unchanged",same(oldC.resource_bounds,C.resource_bounds));
 ok("disabled activation template",JSON.parse(I.bodies.activation.raw).enabled===false);
 ok("inert four workflow placeholders",(I.bodies.workflow.raw.match(/'UNBOUND'/g)||[]).length===4);
 ok("workflow exact accepted predecessor",same(pin(I.bodies.workflow.raw),I.accepted_workflow));
 ok("workflow always uploads fixed phase root",I.bodies.workflow.raw.includes('path: ${{ env.P196_PHASE_STREAMS }}')&&I.bodies.workflow.raw.includes("always() && steps.streams.outcome == 'success'"));
 ok("workflow exact20/16 and total210 minutes",I.bodies.workflow.raw.includes("timeout-minutes: 210")&&I.bodies.workflow.raw.includes("run the 20 and 16 isolated tests"));
 ok("no template field source rebind needed",C.binding.bootstrap_fields_to_bind.length===0);
 ok("current code pin in contract",same(C.existing_source.bootstrap_template,I.bodies.current_bootstrap.identity));
 ok("current code pin in recipe",same(recipe.known_template.bootstrap,I.bodies.current_bootstrap.identity));
 ok("current contract pin in recipe",same(recipe.contract,I.bodies.current_contract.identity));
 ok("current recipe pin in manifest",same(M.preparation_action.recipe,I.bodies.current_recipe.identity));
 ok("current contract pin in manifest",same(M.preparation_action.contract,I.bodies.current_contract.identity));
 ok("current worker count documented14",M.preparation_action.worker_files_exact===14);
 ok("current fixtures pin",same(recipe.new_source_fixture_plan.identity,I.bodies.current_tests.identity));
 for(const [path,p]of Object.entries(M.files))ok("active file map "+path,same({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},I.active_file_pins[path]));
 for(const k of ["source_review","INPUT","authority","slot","control_commit","run","Python","worker_result","custody"])
  ok("new actual null "+k,C.focused_capture_retention_successor.actuals[k]===null);
 const D=JSON.parse(I.bodies.fixed_data.raw),P=JSON.parse(I.bodies.fixed_plan.raw);
 ok("fixed DATA identity",same(pin(I.bodies.fixed_data.raw),I.fixed.data));
 ok("fixed plan identity",same(pin(I.bodies.fixed_plan.raw),I.fixed.plan));
 ok("fixed126 input aliases",Object.keys(D.request_template.inputs).length===126);
 ok("fixed candidate in DATA",same(D.candidate,I.fixed.candidate));
 ok("fixed candidate in plan",same(P.candidate,I.fixed.candidate));
 const B=JSON.parse(I.bodies.bounds.raw);
 ok("derived command terms",B.command_terms.reduce((n,x)=>n+x.commands,0)===2210);
 ok("derived entry formula",5*2210+B.other_possible_root_files.length+1+256===11318);
 ok("old fixed lower bound",5*(2*222+2*(127+55))===4040&&4040>2048);
 ok("capture body plus four manifest reserves",B.new_capture.body_bytes+4*B.new_capture.manifest_bytes===B.new_capture.whole_local_bytes);
 const cases=[];
 function model(name,actual,expected){cases.push({name,actual,expected,pass:same(actual,expected)});ok("qualified JS model "+name,same(actual,expected));}
 for(const n of [0,2210,2211])model("max-command algebra "+n,n<=2210,n!==2211);
 for(const n of [11318,11319])model("derived inventory "+n,n<=11318,n===11318);
 for(const n of [2048,2049])model("unchanged other-root inventory "+n,n<=2048,n===2048);
 for(const [exit,capture,expected]of [[0,true,0],[0,false,1],[68,true,68],[68,false,68],[1,false,1]])
  model("exit preservation "+exit+"/"+capture,exit===0&&!capture?1:exit,expected);
 for(const [used,added,expected]of [[1073741821,3,true],[1073741824,1,false],[32767,1,true],[32768,1,false]])
  model("shared existing bound "+used+"/"+added,used+added<=(used>32768?1073741824:32768),expected);
 for(const [run,attempt,expected]of [["123","1",true],["0","1",false],["123","2",false],["abc","1",false]])
  model("exact capture run "+run+"/"+attempt,/^[1-9][0-9]*$/.test(run)&&attempt==="1",expected);
 return{schema:"p196.preparation.capture-retention.author-observation.v1",status:"PASS_FINITE_STATIC_SOURCE_CHECKS_ONLY",checks,check_count:checks.length,failures:checks.filter(x=>!x.pass),qualified_Javascript_models:cases,
  pair_count:I.correspondence.value.pair_count,forward_spans:I.correspondence.value.forward_span_count,inverse_spans:I.correspondence.value.inverse_span_count,
  changed_existing_declarations:changed,added_declarations:added,unchanged_existing_declarations:38,
  actual_Python:null,actual_source_fixture_execution:null,actual_worker:null,authority:null,run:null,
  qualification:"Pure JavaScript identities, complete correspondence and bounded arithmetic/state models only. No Python fixture, bootstrap, worker, Git subprocess, original endpoint or native execution; no independent approval or actual fit/cause claim."};
});
