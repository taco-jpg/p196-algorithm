function qualifyNative65Repairs(input,H) {
  const checks=[],sources=[],declarations=[],operations=[],diagnostics=[];
  const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
  const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  function check(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error(id);}
  const texts=new Map(input.texts.map(f=>[f.pin.git_blob,f]));
  const inv=input.inventory,result=input.result;
  const parse=t=>{
    const starts=[...t.matchAll(/^(def|theorem)\s+([A-Za-z0-9_']+)\b/gm)];
    return starts.map((m,i)=>{
      const next=i+1<starts.length?starts[i+1].index:t.indexOf("\nend ",m.index);
      let region=t.slice(m.index,next<0?t.length:next);
      const print=region.indexOf("\n#print axioms");
      if(print>=0)region=region.slice(0,print);
      const full=region.trimEnd()+"\n",sep=full.indexOf(" :=");
      if(sep<0||t.slice(m.index,m.index+full.length)!==full)throw Error("declaration boundary "+m[2]);
      return {kind:m[1],name:m[2],full,type:full.slice(0,sep),separator:" :=",body:full.slice(sep+3),
        source_start:H.utf8(t.slice(0,m.index)).length,source_end:H.utf8(t.slice(0,m.index+full.length)).length,
        full_pin:H.pin(full),type_pin:H.pin(full.slice(0,sep)),body_pin:H.pin(full.slice(sep+3))};
    });
  };
  check("scope.exact33",inv.failed.length===33);
  check("scope.original_counts",same(inv.counts,{passed_records:18,failed:33,blocked:14,native_invocations:51}));
  check("scope.result_counts",result.subjects.filter(s=>s.status==="OFFICIAL_COMPILE_FAILED").length===33&&result.successful_subjects.length===18&&result.subjects.filter(s=>s.status==="BLOCKED_BY_FAILED_SUBJECT").length===14&&result.native_invocations===51);
  check("scope.no_new_invocation",inv.new_native_invocations===0);
  const failed=new Set(inv.failed.map(f=>f.source.module));
  check("scope.unique_failed",failed.size===33);
  for(const f of inv.failed){
    const module=f.source.module,oldPin=f.source.source,old=texts.get(oldPin.git_blob);
    const o=input.oldOverlay.operations.find(x=>x.module===module);
    const current=input.oldOverlayIndex.files.find(x=>x.module===module);
    const now=texts.get(current.git_blob),stdout=texts.get(f.original_result.execution.stdout.git_blob),stderr=texts.get(f.original_result.execution.stderr.git_blob);
    check(module+".full_original_result",same(result.subjects.find(x=>x.module===module),f.original_result));
    check(module+".original_source_identity",same(oldPin,f.original_result.source)&&f.original_result.source_git_blob===oldPin.git_blob);
    check(module+".failed_rc1",f.original_result.status==="OFFICIAL_COMPILE_FAILED"&&f.original_result.execution.returncode===1);
    check(module+".exact_old_source",same(H.pin(old.text),oldPin)&&same(o.old,oldPin));
    check(module+".exact_current_source",same(H.pin(now.text),o.new)&&current.git_blob===o.new.git_blob&&same(current.previous_source,oldPin));
    check(module+".stdout_pin",same(H.pin(stdout.text),f.original_result.execution.stdout));
    check(module+".stderr_pin_empty",stderr.text===""&&same(H.pin(stderr.text),f.original_result.execution.stderr));
    check(module+".one_region",o.edits.length===1);
    const edit=o.edits[0],p=/Group(\d+)_(\d+)$/.exec(module),s=Number(p[1]),g=p[2],name="groupStep"+s+"_"+g;
    check(module+".group_scope",!!p&&edit.declaration===name&&s>=53&&s<=64);
    check(module+".minimal_and_assoc",edit.old==="  simp only [groupRows"+s+"_"+g+", List.all_append, Bool.and_eq_true]"&&edit.new===edit.old.slice(0,-1)+", and_assoc]");
    check(module+".whole_forward",old.text.split(edit.old).length===2&&old.text.replace(edit.old,edit.new)===now.text);
    check(module+".whole_inverse",now.text.split(edit.new).length===2&&now.text.replace(edit.new,edit.old)===old.text);
    check(module+".only11bytes",o.new.bytes===o.old.bytes+11);
    const oldDecl=parse(old.text),newDecl=parse(now.text);
    check(module+".complete_decl_order",same(oldDecl.map(d=>[d.kind,d.name]),newDecl.map(d=>[d.kind,d.name])));
    let changed=0;
    for(let i=0;i<oldDecl.length;i++){
      const a=oldDecl[i],b=newDecl[i];
      check(module+"."+a.name+".public_type_exact",a.type===b.type);
      check(module+"."+a.name+".split_exact",a.type+a.separator+a.body===a.full&&b.type+b.separator+b.body===b.full);
      if(a.name===name){
        check(module+"."+a.name+".sole_proof_delta",a.full.replace(edit.old,edit.new)===b.full);changed++;
      }else check(module+"."+a.name+".whole_body_exact",a.full===b.full);
      declarations.push({module,old_source:oldPin,current_source:o.new,name:a.name,old:a,current:b});
    }
    check(module+".one_changed_decl",changed===1);
    const group=newDecl.find(d=>d.name===name),calls=[...group.body.matchAll(/partStep\d+_\d+ c/g)].map(m=>m[0]);
    check(module+".same_carry_order",same(calls,edit.ordered_same_carry_calls));
    check(module+".same_complete_tuple",group.body.endsWith("  exact ⟨"+calls.join(", ")+"⟩\n"));
    check(module+".same_limits_imports",same(old.text.split("\n").filter(l=>/^(import|set_option|open|namespace) /.test(l)),now.text.split("\n").filter(l=>/^(import|set_option|open|namespace) /.test(l))));
    const printNames=[...now.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>"W20ScalarT240.Terminal53PersistentThreeColumnLateCut."+m[1]);
    check(module+".exact_print_names",same(printNames,f.source.axiom_commands));
    check(module+".no_new_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(now.text.replace(/^#print axioms.*$/gm,"")));
    const lines=stdout.text.split("\n"),err=lines.filter(l=>l.includes(": error:"));
    check(module+".two_diagnosed_errors",err.length===2&&err[0].includes("application type mismatch")&&err[1].includes("invalid constructor"));
    const expectedPath=module.replace(/\./g,"/")+".lean";
    const loc=err.map(l=>/^(.+\.lean):(\d+):(\d+): error:/.exec(l));
    check(module+".diagnostic_source_path",loc.every(x=>x&&x[1]===expectedPath)&&f.original_result.execution.command.at(-1)===expectedPath);
    check(module+".diagnostic_tuple_line",loc.every(x=>old.text.split("\n")[Number(x[2])-1].trim().startsWith("exact ⟨partStep")));
    check(module+".diagnostic_left_nested_context",stdout.text.includes("And.intro ("+calls[0]+")")&&stdout.text.includes("but is expected to have type")&&stdout.text.includes("∧"));
    const ax=lines.flatMap(line=>{const m=/^'([^']+)' depends on axioms: \[([^\]]*)\]$/.exec(line);return m?[{declaration:m[1],axioms:m[2]?m[2].split(", "):[],raw:line}]:[];});
    check(module+".complete_original_prints",same(ax.map(a=>a.declaration),f.source.axiom_commands));
    check(module+".only_failed_group_sorryAx",ax.filter(a=>a.axioms.includes("sorryAx")).length===1&&ax.at(-1).declaration==="W20ScalarT240.Terminal53PersistentThreeColumnLateCut."+name&&ax.at(-1).axioms.includes("sorryAx"));
    check(module+".leaf_prints_preserved_not_adopted",ax.slice(0,-1).every(a=>a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
    operations.push({module,path:current.path,old:oldPin,current:o.new,edits:[{declaration:name,old:edit.old,current:edit.new,ordered_same_carry_calls:calls}],whole_forward_exact:true,whole_inverse_exact:true,original_result_record:f.original_result,diagnostic_pins:f.diagnostics,historical_source_inferred_operation:o,qualification:"OBSERVED_NATIVE65_DIAGNOSTIC_MATCHED; REPAIRED_SOURCE_NOT_INVOKED"});
    diagnostics.push({module,stdout:f.original_result.execution.stdout,stderr:f.original_result.execution.stderr,complete_stdout:stdout.text,errors:err,original_axiom_lines:ax,complete_execution:f.original_result.execution,original_result_status:f.original_result.status,old_source:oldPin,current_source:o.new});
    sources.push({module,path:current.path,source:o.new,previous_source:oldPin,imports:f.source.imports,axiom_commands:f.source.axiom_commands,source_print_commands:f.source.source_print_commands,status:"DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",prior_native_status:"OFFICIAL_COMPILE_FAILED",historical_source_record:f.source,original_result_record:f.original_result,original_diagnostics:f.diagnostics,previous_source_inferred_overlay:o.new,previous_overlay_peer:input.oldPeer});
  }
  const outside=input.oldOverlay.operations.filter(o=>!failed.has(o.module));
  check("scope.exact_five_separate_prior_edits",outside.length===5&&outside.every(o=>/Step(56|57|58|59|60)$/.test(o.module)));
  check("scope.no_passed_or_blocked_source_changed",sources.every(s=>failed.has(s.module)&&!result.successful_subjects.includes(s.module)));
  check("scope.complete_decl_count",declarations.length===572);
  return {schema:"p196-native65-diagnosed33-proof-repair-comparison-v1",checks,sources,declarations,operations,diagnostics,
    counts:{sources:33,changed_proofs:33,complete_public_declarations:declarations.length,unchanged_leaf_proofs:253,unchanged_prints:286},
    separate_preexisting_inferred_edits:outside.map(o=>({module:o.module,current:o.new,original_status:result.subjects.find(s=>s.module===o.module).status,new_repair_scope:false})),
    scope:"Source-text/inverse/original-diagnostic comparisons only; no proof, kernel, model, query, object restoration or native execution."};
}
