function compareRemaining47(author, baselineDoc, controllerDoc, restorationDoc, contractDoc, metadataDocs, pin) {
  const checks = [];
  function check(name, ok, detail=null) {
    checks.push({name,pass:!!ok,detail});
    if(!ok) throw Error("remaining47 static comparison: " + name);
  }
  function methods(text) {
    const starts=[...text.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],start:m.index}));
    return starts.map((x,i)=>{
      const next=i+1<starts.length?starts[i+1].start:text.indexOf("\ndef main",x.start)+1;
      const full=text.slice(x.start,next);
      return {...x,end:next,full,pin:pin(full)};
    });
  }
  function functions(text) {
    const starts=[...text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],start:m.index}));
    return starts.map((x,i)=>{
      let end=i+1<starts.length?starts[i+1].start:text.length;
      const tail=text.indexOf('\nif __name__',x.start);
      if(tail>=0&&tail<end)end=tail+1;
      const full=text.slice(x.start,end);
      let depth=0,quote=null,escaped=false,split=-1;
      for(let j=0;j<full.length;j++){
        const ch=full[j];
        if(quote){if(escaped)escaped=false;else if(ch==="\\")escaped=true;else if(ch===quote)quote=null;continue;}
        if(ch==="'"||ch==='"'){quote=ch;continue;}
        if("([{".includes(ch))depth++;
        if(")]}".includes(ch))depth--;
        if(ch===":"&&depth===0){split=j+1;break;}
      }
      if(split<0)throw Error("Python header boundary "+x.name);
      const signature=full.slice(0,split),body=full.slice(split);
      return {...x,end,full,signature,body,pin:pin(full),signature_pin:pin(signature),body_pin:pin(body)};
    });
  }
  const oldText=baselineDoc.text,newText=author.source,controller=controllerDoc.text,r=restorationDoc.value;
  for(const [label,doc] of [["baseline",baselineDoc],["controller",controllerDoc],["restoration",restorationDoc],["contract",contractDoc]]){
    check(label+" exact full pin",["git_blob","bytes","sha256"].every(k=>pin(doc.text)[k]===doc.pin[k]),doc.pin);
  }
  check("required35cases",author.case_count===35 && newText.includes("EXPECTED_TESTS = 35"));
  check("sequentialcaseidentities",[...newText.matchAll(/^    def test_(\d\d)_/gm)].map(m=>m[1]).join(",")===Array.from({length:35},(_,i)=>String(i+1).padStart(2,"0")).join(","));
  check("exactchangedcases",JSON.stringify(author.changed_cases)===JSON.stringify([6,10,11,21,32,34,35]));
  check("28wholecasesunchanged",author.comparisons.filter(x=>x.unchanged).length===28);
  for(const row of author.comparisons){
    check("case"+row.case+" full old pin",pin(row.before).git_blob===row.before_pin.git_blob);
    check("case"+row.case+" full new pin",pin(row.after).git_blob===row.after_pin.git_blob);
    if(row.unchanged)check("case"+row.case+" whole-body equality",row.before===row.after);
  }
  let replay=oldText;
  for(const op of author.operations){
    const i=replay.indexOf(op.before);
    check(op.label+" unique forward region",i>=0&&replay.indexOf(op.before,i+1)<0);
    replay=replay.slice(0,i)+op.after+replay.slice(i+op.before.length);
  }
  check("whole forward equals successor",replay===newText);
  for(const op of [...author.operations].reverse()){
    const i=replay.indexOf(op.after);
    check(op.label+" unique inverse region",i>=0&&replay.indexOf(op.after,i+1)<0);
    replay=replay.slice(0,i)+op.before+replay.slice(i+op.after.length);
  }
  check("whole inverse equals baseline",replay===oldText);
  const oldMethods=methods(oldText),newMethods=methods(newText);
  const helperRecords=oldMethods.filter(x=>!x.name.startsWith("test_")).map(x=>{
    const current=newMethods.find(y=>y.name===x.name);
    check("retained helper "+x.name,current?.full===x.full);
    return {name:x.name,full:x.full,pin:x.pin};
  });
  check("seven retained class helpers",helperRecords.length===7);
  const oldMain=functions(oldText).find(x=>x.name==="main"),newMain=functions(newText).find(x=>x.name==="main");
  check("complete CLI/report main exact",oldMain.full===newMain.full);
  check("baseline import/header exact",oldText.slice(0,oldMethods[0].start)===newText.slice(0,newMethods[0].start));
  check("originalsevenenvelopebodypreserved",author.comparisons[5].after.startsWith(author.comparisons[5].before.trimEnd()+"\n"));
  check("actualprocessASTregressionsunchanged",author.comparisons[17].unchanged);
  check("qualifiedaxiomnegativesunchanged",author.comparisons[21].unchanged);
  const scope=r.scope;
  check("full47scope",scope.subjects===47 && scope.original_dependencies===73 &&
    scope.accepted191_dependencies===50&&scope.other_original_dependencies===23&&
    scope.total_modules===120&&scope.new_source_axiom_commands===313);
  check("fixed35metadata",r.required_synthetic_cases===35);
  check("allsubjectsnotinvoked",r.subjects.every(x=>x.current_verification_status==="NOT_INVOKED"));
  check("33observedfailures",r.subjects.filter(x=>x.prior_status==="OFFICIAL_COMPILE_FAILED").length===33);
  check("14originalblocked",r.subjects.filter(x=>x.prior_status==="BLOCKED_BY_FAILED_SUBJECT").length===14);
  check("5sourceinferredonly",r.subjects.filter(x=>x.segment==="SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED").length===5);
  check("9unchangedblocked",r.subjects.filter(x=>x.segment==="UNCHANGED_BLOCKED_DEPENDENT").length===9);
  check("historicalUNKNOWNretained",r.prior_native103_unknown.original_outcome==="UNKNOWN"&&r.prior_native103_unknown.original_outcome_reclassified===false);
  check("emptyhistoricalselector",r.selected_official_modules.length===0);
  check("18successfulimports",r.selected_native65_modules.length===18&&r.selected_native65_modules.every(m=>r.original_objects.some(x=>x.module===m)));
  check("no18rebuildoverlap",r.selected_native65_modules.every(m=>!r.subjects.some(x=>x.module===m)));
  const shared=r.subjects.flatMap(x=>x.axiom_commands.map(command=>({command,module:x.module}))).filter(x=>!x.command.startsWith(x.module.replace(/^P196\./,"")+"."));
  check("313sharednamespaces",shared.length===313);
  const metadata=Object.fromEntries(metadataDocs.map(x=>[x.binding.name,x.value]));
  check("sevenmetadata",metadataDocs.length===7);
  for(const d of metadataDocs){
    check(d.binding.name+" whole raw pin",["git_blob","bytes","sha256"].every(k=>pin(d.text)[k]===d.binding.pin[k]));
    check(d.binding.name+" staged path",d.binding.path.startsWith("gate/PRIOR_NATIVE65_")&&d.binding.path.endsWith(".json"));
  }
  const prior=r.prior_native65_verification;
  check("completepriorresults",JSON.stringify(prior.complete_original_subject_results)===JSON.stringify(metadata.result.subjects));
  check("completepriorauthentication",JSON.stringify(prior.complete_original_authentication)===JSON.stringify(metadata.authentication));
  check("completepriorplan",JSON.stringify(prior.complete_original_subject_plan)===JSON.stringify(metadata.restoration.subjects));
  check("selectedelapsedfieldexists",typeof metadata.result.subjects.find(x=>x.module===r.selected_native65_modules[0]).execution.elapsed_seconds==="number");
  check("nonemptyaxiomauditexists",metadata.authentication.successful_originals.some(x=>x.axioms.length>0));
  check("newauthnoobjectreadmocked",["decode_object","bounded_gzip","copy_original","download_toolchain","api_json","git_blob","run_process"].every(n=>author.comparisons[5].after.includes('mock.patch.object(C, "'+n+'"')));
  check("rawverificationcontractasserted",author.comparisons[5].after.includes('"REQUIRED_BEFORE_INSTALL"'));
  check("threeactualguardnegativeassertions",author.comparisons[5].after.includes('"original successful bounded process"')&&author.comparisons[5].after.includes('"exact original printed declaration and permitted axioms"'));
  for(const [a,b] of [
    ["P196_NATIVE65_REMAINING47_RETAINED_","P196_NATIVE65_REMAINING47_RETAINED_"],
    ["p196-native65-remaining47-retained-text-parts-v1","p196-native65-remaining47-retained-text-parts-v1"],
    ["p196-native65-remaining47-empty-selected-official-originals-v1","p196-native65-remaining47-empty-selected-official-originals-v1"]]){
    check("actual protocol "+a,newText.includes(a)&&controller.includes(b));
  }
  const apiFunctions=functions(controller);
  for(const f of apiFunctions){
    check("complete controller block "+f.name,controller.slice(f.start,f.end)===f.full&&f.signature+f.body===f.full);
  }
  const api={schema:"p196-native65-remaining47-fixture-complete-called-api-v1",
    controller:controllerDoc.pin,fixture:author.source_pin,restoration:restorationDoc.pin,
    note:"Complete controller definitions are retained as text, never invoked by this comparison. Module __file__ is existing importlib metadata, not a callable.",
    complete_controller_functions:apiFunctions,
    controller_preamble:{full:controller.slice(0,apiFunctions[0].start),pin:pin(controller.slice(0,apiFunctions[0].start))},
    retained_fixture_helpers:helperRecords,complete_fixture_main:newMain,
    new_authenticator_signature:apiFunctions.find(x=>x.name==="authenticate_native65_originals").signature,
    staged_metadata:r.native65_metadata_bindings};
  return {schema:"p196-native65-remaining47-fixture-source-comparison-v1",
    status:"STATIC_FULL_SOURCE_INVERSE_AND_API_COMPARISON_PASS",
    baseline:baselineDoc.pin,fixture:author.source_pin,controller:controllerDoc.pin,restoration:restorationDoc.pin,
    checks,check_count:checks.length,failed_checks:checks.filter(x=>!x.pass).length,
    complete_case_records:author.comparisons,helper_count:helperRecords.length,
    controller_function_count:apiFunctions.length,api,
    python_ast_status:"NOT_RUN_HOST_OFFLINE",fixture_invocations:0,controller_invocations:0,native_invocations:0,
    limits_and_scope:"47 new subjects,73 original imports,120 total modules,313 prints,35 synthetic cases; existing subject/decoder/resource limits remain unchanged."};
}
