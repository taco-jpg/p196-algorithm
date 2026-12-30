/* Static source comparison only. No Python, fixture, payload or native invocation. */
function reviewCore1CountRepair(files,H){
 const checks=[]; const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const get=p=>files[p].text;
 const val=p=>JSON.parse(get(p));
 const count=(s,x)=>s.split(x).length-1;
 const pin=(p)=>{const r=files[p];ck("full identity "+p,eq(H.pin(r.text),r.pin));return r.pin;};
 for(const p of Object.keys(files))pin(p);
 function inverse(label,original,current,record,expectedCount){
  ck(label+" operation count",record.operations.length===expectedCount);
  ck(label+" before pin",eq(H.pin(original),record.before));
  ck(label+" after pin",eq(H.pin(current),record.after));
  let f=original;
  record.operations.forEach((op,i)=>{ck(label+" unique forward "+i,count(f,op.before)===1);f=f.replace(op.before,op.after);});
  ck(label+" whole forward",f===current);
  let b=current;
  [...record.operations].reverse().forEach((op,i)=>{ck(label+" unique reverse "+i,count(b,op.after)===1);b=b.replace(op.after,op.before);});
  ck(label+" whole reverse",b===original);
 }
 const oldC=get("original/controller.py"),newC=get("controller.py"),oldT=get("original/tests.py"),newT=get("tests.py");
 inverse("controller",oldC,newC,val("CONTROLLER_INVERSE.json"),2);
 inverse("fixture",oldT,newT,val("FIXTURE_INVERSE.json"),1);
 function record(t,name,start,end,kind){
  const full=t.slice(start,end);let typeEnd=full.indexOf("\n");
  while(typeEnd>=0&&!full.slice(0,typeEnd).trimEnd().endsWith(":")){
   const next=full.indexOf("\n",typeEnd+1);if(next<0)break;typeEnd=next;
  }
  const type=full.slice(0,typeEnd),body=full.slice(typeEnd+1);
  return {name,kind,start_byte:H.utf8(t.slice(0,start)).length,end_byte:H.utf8(t.slice(0,end)).length,
    full,type,separator:"\n",body,pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 }
 function top(t){
  const ms=[...t.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];
  return ms.map((m,i)=>{let end=i+1<ms.length?ms[i+1].index:t.length;const z=t.indexOf("\nif __name__",m.index);if(z>=0)end=Math.min(end,z);return record(t,m[2],m.index,end,m[1]);});
 }
 function methods(t){
  const ms=[...t.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];
  const endClass=t.indexOf("\ndef main(");
  return ms.map((m,i)=>record(t,m[1],m.index,i+1<ms.length?ms[i+1].index:endClass,"method"))
   .concat(top(t).filter(x=>x.name==="main"));
 }
 const bc=top(oldC),ac=top(newC),bt=methods(oldT),at=methods(newT);
 ck("controller 39 blocks",bc.length===39&&ac.length===39);
 ck("fixture 44 methods and main",bt.length===44&&at.length===44);
 ck("controller names same",eq(bc.map(x=>x.name),ac.map(x=>x.name)));
 ck("fixture names same",eq(bt.map(x=>x.name),at.map(x=>x.name)));
 const controller=ac.map((r,i)=>{
  const prior=bc[i],changed=r.full!==prior.full;
  ck("controller block "+r.name,changed===(r.name==="restore_foundation"));
  ck("controller signature "+r.name,r.type===prior.type);
  return {name:r.name,changed,before_source:files["original/controller.py"].pin,after_source:files["controller.py"].pin,before:prior,after:r};
 });
 const fixture=at.map((r,i)=>{
  const prior=bt[i],changed=r.full!==prior.full;
  ck("fixture block "+r.name,changed===(r.name==="test_12_one_selective_tar_stream"));
  ck("fixture signature "+r.name,r.type===prior.type);
  return {name:r.name,changed,before_source:files["original/tests.py"].pin,after_source:files["tests.py"].pin,before:prior,after:r};
 });
 const tests=at.filter(x=>x.name.startsWith("test_"));
 ck("exact tests 01 to 36",tests.length===36&&tests.every((x,i)=>x.name.startsWith("test_"+String(i+1).padStart(2,"0")+"_")));
 ck("expected 36 literal",count(newT,"EXPECTED_TESTS = 36")===1&&count(oldT,"EXPECTED_TESTS = 36")===1);
 const ci=val("CONTROLLER_INVERSE.json").operations;
 ck("only count predicate change",ci[0].before==='    require(inventory["selected_object_files"] == 104 and\n'&&ci[0].after==='    require(inventory["selected_object_files"] == 50 and\n');
 ck("only progress count/status change",ci[1].before==='    progress.update(status="EXACT_104_ORIGINALS_RESTORED", selected_objects=104)\n'&&ci[1].after==='    progress.update(status="EXACT_50_ORIGINALS_RESTORED", selected_objects=50)\n');
 const restore=ac.find(x=>x.name==="restore_foundation").full;
 ck("byte total equality retained",restore.includes('inventory["declared_regular_bytes"] == bundle["cache_regular_bytes"]'));
 ck("same selective stream call",restore.includes('read_foundation_tar(tar_path, cache["files"], bundle["selected"], library, 4096, 536870912, deadline)'));
 ck("predicate before restoration receipt",restore.indexOf('"foundation restoration totals"')<restore.indexOf('"FOUNDATION_RESTORATION.json"'));
 ck("progress only after predicate and receipt",restore.indexOf('"EXACT_50_ORIGINALS_RESTORED"')>restore.indexOf('"FOUNDATION_RESTORATION.json"'));
 const tar=ac.find(x=>x.name==="read_foundation_tar").full;
 ck("selected-map uniqueness retained",tar.includes('require(len(selected_map) == len(selected), "duplicate selected archive paths")'));
 ck("all selected restored retained",tar.includes('require(selected_seen == set(selected_map), "complete selected original restoration")'));
 ck("count from actual selected set",tar.includes('"selected_object_files": len(selected_seen)'));
 const scope=ac.find(x=>x.name==="validate_scope").full;
 ck("manifest exact50 before stream",scope.includes('require(len(originals) == 5 and len(foundation) == 50'));
 const main=ac.find(x=>x.name==="main").full;
 ck("scope before restore",main.indexOf("validate_scope(")<main.indexOf("restore_foundation("));
 ck("restore before toolchain",main.indexOf("restore_foundation(")<main.indexOf("download_toolchain("));
 ck("restore before subject process",main.indexOf("restore_foundation(")<main.indexOf('run_process([str(lean)'));
 const M=val("RESTORATION.json"),cfg=val("original/INPUTS.json"),R=val("original/RESULT.json");
 ck("unchanged restoration pin in original inputs",eq(cfg.restoration,files["RESTORATION.json"].pin));
 ck("exact50 foundation records",M.foundation_bundle.selected.length===50);
 ck("unique50 foundation modules",new Set(M.foundation_bundle.selected.map(x=>x.module)).size===50);
 ck("unique50 selected paths",new Set(M.foundation_bundle.selected.map(x=>x.inner_path)).size===50);
 ck("exact5 other originals",M.original_objects.length===5);
 ck("exact55 unique originals",new Set([...M.foundation_bundle.selected,...M.original_objects].map(x=>x.module)).size===55);
 ck("exact1 subject",M.subjects.length===1&&M.subjects[0].source.git_blob==="dbbe3504d0d80c2a81fb0f2c705e4791f94ae7d6");
 ck("exact3 prints",M.subjects[0].axiom_commands.length===3);
 ck("scope fixed 1/55/50/5/56/3",eq([M.scope.subjects,M.scope.original_dependencies,M.scope.accepted191_dependencies,M.scope.other_original_dependencies,M.scope.total_modules,M.scope.new_source_axiom_commands],[1,55,50,5,56,3]));
 ck("two selected Native33 originals",eq(M.selected_recent_modules,["P196.W20ScalarT240.ActualPackedCarryGates","P196.W20ScalarT240.PersistentThirdColumnSupport"]));
 ck("official and Std2 current selection empty",M.selected_official_modules.length===0&&M.selected_std2_modules.length===0);
 ck("fixed36 fixtures",M.required_synthetic_cases===36);
 ck("limits same 1200/6GiB/32MiB/64MiB",eq([M.limits.per_subject_wall_seconds,M.limits.per_subject_address_space_bytes,M.limits.per_subject_log_bytes,M.limits.per_subject_file_bytes],[1200,6442450944,33554432,67108864]));
 ck("historical original failure exact",eq(R.error,{message:"foundation restoration totals",type:"RuntimeError"}));
 ck("result exactzero subject invocations",R.native_invocations===0&&R.current_source_first_invocations===0&&R.completed_process_records===0&&R.native_invocations_count_is_lower_bound===false);
 ck("no started subject with missing final",R.started_without_final_process_record.length===0);
 ck("sole subject NOT_INVOKED",R.subjects.length===1&&R.subjects[0].status==="NOT_INVOKED"&&R.subjects[0].source_git_blob===M.subjects[0].source.git_blob);
 ck("no prior raw Native33 installation claimed",R.authenticated_recent_originals.raw_verification_completed===false&&R.authenticated_recent_originals.native33_originals.raw_installations===0);
 ck("original hosted36 pass lines",get("original/JOB.log").includes("Ran 36 tests in 4.842s")&&/^\S+ OK$/m.test(get("original/JOB.log")));
 const case12=at.find(x=>x.name==="test_12_one_selective_tar_stream").full;
 const initial=bt.find(x=>x.name==="test_12_one_selective_tar_stream").full.trimEnd();
 ck("original case12 body prefix intact",case12.startsWith(initial+"\n"));
 for(const s of ['syntax = ast.parse(Path(C.__file__).read_text())','node.name == "restore_foundation"','node.value.func.id == "require"','node.value.args[1].value == "foundation restoration totals"','node.value.func.value.id == "progress"','keyword.arg == "selected_objects"','self.assertEqual(len(predicates), 1)','self.assertEqual(len(updates), 1)','body=[copy.deepcopy(predicates[0]), copy.deepcopy(updates[0])]','exec(exact_block, context)','with self.assertRaisesRegex(RuntimeError, "^foundation restoration totals$")','self.assertEqual(progress, {})'])ck("fixture AST source binding "+s,case12.includes(s));
 for(const s of ['(50, 321, True)','(0, 321, False)','(1, 321, False)','(49, 321, False)','(51, 321, False)','(104, 321, False)','(50, 320, False)','(50, 322, False)'])ck("fixture table row "+s,count(case12,s)===1);
 ck("fixture exact positive progress",case12.includes('self.assertEqual(progress, {"status": "EXACT_50_ORIGINALS_RESTORED", "selected_objects": 50})'));
 ck("fixture invented byte total",case12.includes('"cache_regular_bytes": 321')&&case12.includes('"declared_regular_bytes": total'));
 ck("no new external call in case12",!/(?:C\.(?:restore_foundation|git_blob|api_json|download_toolchain|run_process)|subprocess|requests\.)/.test(case12));
 const additions=case12.slice(initial.length);
 ck("only fixture source compilation not subject invocation",additions.includes("compile(block,")&&!additions.includes("C.main("));
 ck("ast and copy imports preserved",newT.includes("\nimport ast\n")&&newT.includes("\nimport copy\n")&&oldT.includes("\nimport ast\n")&&oldT.includes("\nimport copy\n"));
 ck("baseline source peer binds old source",val("baseline/CONTROL_REVIEW.json").controller.git_blob===files["original/controller.py"].pin.git_blob);
 ck("baseline fixture peer binds old fixture",val("baseline/FIXTURE_REVIEW.json").fixture.git_blob===files["original/tests.py"].pin.git_blob);
 ck("baseline metadata peer binds restoration",get("baseline/METADATA_REVIEW.json").includes(files["RESTORATION.json"].pin.git_blob));
 return {schema:"p196-core1-foundation-count-independent-comparison-v1",status:"ALL_STATIC_CHECKS_PASS",count:checks.length,checks,
  source_pins:Object.fromEntries(Object.entries(files).map(([p,r])=>[p,r.pin])),
  controller_blocks:controller,fixture_blocks:fixture,foundation_selection:M.foundation_bundle.selected,
  original_outcome:{result:files["original/RESULT.json"].pin,log:files["original/JOB.log"].pin,error:R.error,native_invocations:R.native_invocations,subject_status:R.subjects[0].status,raw_recent_verification:false},
  synthetic_cases:{count:36,changed:"test_12_one_selective_tar_stream",source_only_table:[[50,321,true],[0,321,false],[1,321,false],[49,321,false],[51,321,false],[104,321,false],[50,320,false],[50,322,false]],executed:false},
  invocations:{python_ast:0,fixture:0,controller:0,parser:0,lean:0,host:0,original_endpoint:0,raw_payload_decode:0}};
}
