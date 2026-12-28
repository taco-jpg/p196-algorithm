"use strict";

function decls(s) {
 const matches=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)[\s\S]*?:=/gm)];
 return matches.map((m,i)=>{
   const start=m.index,header=m[0].slice(0,-2).trimEnd(),tail=s.slice(start+m[0].length);
   const endRel=tail.search(/\n(?:(?:private )?(?:theorem|def) |#print|end )/);
   const end=endRel<0?s.length:start+m[0].length+endRel;
   return {name:m[3],kind:m[2],private:!!m[1],header,body:s.slice(start+m[0].length,end).trimEnd(),block:s.slice(start,end).trimEnd()};
 });
}
function telescope(header) {
 const first=header.search(/\b(?:theorem|def) [^\s(:]+/);
 let s=header.slice(first).replace(/^(?:theorem|def) [^\s(:]+/,""),i=0,args=[],groups=[];
 while(i<s.length){
  while(/\s/.test(s[i]||""))i++;
  if(!"([{".includes(s[i]||"\0"))break;
  const start=i,stack=[s[i++]];while(i<s.length&&stack.length){let ch=s[i++];if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch))stack.pop();}
  const group=s.slice(start,i),inner=group.slice(1,-1),colon=inner.indexOf(":");
  if(colon<0)throw Error("binder colon");
  const names=inner.slice(0,colon).trim().split(/\s+/);args.push(...names);groups.push(group);
 }
 while(/\s/.test(s[i]||""))i++;
 if(s[i]!==":")throw Error("result colon");
 return {args,groups,telescope:s.slice(0,i),result:s.slice(i+1).trim()};
}
function balanced(s){const stack=[];for(const ch of s){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)){const p=stack.pop();if(!p||"([{".indexOf(p)!==")]}".indexOf(ch))return false;}}return stack.length===0;}
function compact(s){return s.replace(/\s+/g," ").trim();}

function strip(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
function split(s){s=strip(s);let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(s[i]==="∧"&&depth===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("no top conjunction");}
function leadingGuards(s,n){let depth=0,count=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="→"&&depth===0){count++;if(count===n)return{prefix:s.slice(0,i+1),body:s.slice(i+1).trim()};}}throw Error("guard count "+n);}
function verifyCompleteStatePhaseBAttachment(files,H){
  const checks=[];
  const add=(name,pass,evidence)=>checks.push({name,status:pass?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});
  const parse=(path,name)=>{if(typeof files[path]!=="string")throw Error("missing "+path);const ds=decls(files[path]);const d=ds.find(x=>x.name===name);if(!d)throw Error("missing declaration "+name);return{...d,type:telescope(d.header),path};};
  const json=p=>JSON.parse(files[p]);
  const same=(x,y)=>H.canon(x)===H.canon(y);
  const count=(s,needle)=>s.split(needle).length-1;
  const gp=parse("reference/ParentSource/OneTenEightSeventeenFullPhase.lean","same_complete_two_phase_first_exit");
  const ga=parse("reference/ParentSource/OneTenEightSeventeenFullPhaseAudit.lean","literal_same_complete_two_phase_first_exit");
  const ap=parse("reference/ParentSource/SeventeenOneU26OneVariablePhaseExit.lean","same_u26_one_variable_phase_first_exit");
  const aa=parse("reference/ParentSource/SeventeenOneU26OneVariablePhaseExitAudit.lean","literal_same_u26_one_variable_phase_first_exit");
  const bp=parse("reference/PhaseB/EightSeventeenExitPorts.lean","same_eight_seventeen_non_nine_exit_ports");
  const ba=parse("reference/PhaseB/EightSeventeenExitPortsAudit.lean","literal_same_eight_seventeen_non_nine_exit_ports");
  const gn=parse("draft/OneTenEightSeventeenFullPhaseBExit.lean","same_complete_two_phase_first_exit_with_phase_b");
  const gan=parse("draft/OneTenEightSeventeenFullPhaseBExitAudit.lean","literal_same_complete_two_phase_first_exit_with_phase_b");
  const an=parse("draft/SeventeenOneU26OneVariablePhaseBExit.lean","same_u26_one_variable_phase_first_exit_with_phase_b");
  const aan=parse("draft/SeventeenOneU26OneVariablePhaseBExitAudit.lean","literal_same_u26_one_variable_phase_first_exit_with_phase_b");
  const publicTypes=json("PUBLIC_TYPES.json"),composition=json("SOURCE_COMPOSITION.json"),bindings=json("CURRENT_DEPENDENCY_BINDINGS.json"),scope=json("SOURCE_SCOPE.json");
  const expectedPins={
    "draft/OneTenEightSeventeenFullPhaseBExit.lean":"d44c40ec911ae1c4bcb6f86a8fe943680bee59bb68487bf059b71adba9aa0dbd",
    "draft/SeventeenOneU26OneVariablePhaseBExit.lean":"b0953c165132293b580b6774d07bfe0b31af743cac90841da5aec12807b82212",
    "draft/OneTenEightSeventeenFullPhaseBExitAudit.lean":"1f5bb2128b8c92ae8d5219bdee8fe8c81d80849b09868537c80a3b70b2fa1451",
    "draft/SeventeenOneU26OneVariablePhaseBExitAudit.lean":"ceae85e84fda542abd396a8e0431b0e61129fcf3ee12c61751399de020c8e955",
    "reference/PhaseB/EightSeventeenExitPorts.lean":"8d57ccf9c4080dd3645fb2dccfe0d4eb88695bbc9aedb6a4881350e1fa3e0958",
    "reference/PhaseB/EightSeventeenExitPortsAudit.lean":"3504d5827ba174fb7551bf4ebdb13631be03a62726b1498ab6271a934f385b9d"
  };
  for(const [path,sha] of Object.entries(expectedPins))add("exact-body:"+path,H.fingerprint(files[path]).sha256===sha);
  for(const d of [gn,gan,an,aan]){
    add("single-public-declaration:"+d.path,decls(files[d.path]).length===1&&!d.private);
    add("balanced-delimiters:"+d.path,balanced(files[d.path]));
    add("no-forbidden-proof-term:"+d.path,!/\b(sorry|admit|sorryAx|unsafe|axiom)\b|\brun_tac\b/.test(files[d.path]));
    add("explicit-autoImplicit-false:"+d.path,files[d.path].includes("set_option autoImplicit false"));
    add("one-endpoint-query:"+d.path,count(files[d.path],"#print axioms ")===1);
  }
  for(const [label,current,prior,arity] of [["generic",gn,gp,31],["generic-literal",gan,ga,31],["actual",an,ap,50],["actual-literal",aan,aa,50]]){
    add("arity:"+label,current.type.args.length===arity&&prior.type.args.length===arity);
    add("whole-telescope:"+label,current.type.telescope===prior.type.telescope);
    add("ordered-arguments:"+label,same(current.type.args,prior.type.args));
  }
  const gparts=split(gn.type.result),glparts=split(gan.type.result);
  const oldAfter=leadingGuards(ap.type.result,12),oldLiteralAfter=leadingGuards(aa.type.result,12);
  const newAfter=leadingGuards(an.type.result,12),newLiteralAfter=leadingGuards(aan.type.result,12);
  const apart=split(newAfter.body),alpart=split(newLiteralAfter.body);
  add("generic-whole-parent-first-conjunct",strip(gparts[0])===strip(gp.type.result));
  add("generic-whole-literal-parent-first-conjunct",strip(glparts[0])===strip(ga.type.result));
  add("actual-twelve-guards-exact",newAfter.prefix===oldAfter.prefix);
  add("actual-literal-twelve-guards-exact",newLiteralAfter.prefix===oldLiteralAfter.prefix);
  add("actual-whole-parent-first-conjunct",strip(apart[0])===strip(oldAfter.body));
  add("actual-whole-literal-parent-first-conjunct",strip(alpart[0])===strip(oldLiteralAfter.body));
  const oldWitness=leadingGuards(strip(split(oldAfter.body)[1]),5);
  const oldLiteralWitness=leadingGuards(strip(split(oldLiteralAfter.body)[1]),5);
  const newWitness=leadingGuards(strip(apart[1]),5);
  const newLiteralWitness=leadingGuards(strip(alpart[1]),5);
  add("actual-five-guards-exact",oldWitness.prefix===newWitness.prefix);
  add("actual-literal-five-guards-exact",oldLiteralWitness.prefix===newLiteralWitness.prefix);
  const resultAtJ=bp.type.result.replace(/\bi\b/g,"j"),literalAtJ=ba.type.result.replace(/\bi\b/g,"j");
  const appendix="(P j=8 ∨ P j=17) →\n      ("+resultAtJ+")";
  const literalAppendix="(P j=8 ∨ P j=17) →\n      ("+literalAtJ+")";
  const extend=(old,extra)=>strip(old)+" ∧\n      ("+extra+")";
  add("generic-entire-same-j-witness-plus-supplier",strip(gparts[1])===extend(gp.type.result,appendix));
  add("generic-literal-entire-same-j-witness-plus-supplier",strip(glparts[1])===extend(ga.type.result,literalAppendix));
  add("actual-entire-same-j-witness-plus-supplier",strip(newWitness.body)===extend(oldWitness.body,appendix));
  add("actual-literal-entire-same-j-witness-plus-supplier",strip(newLiteralWitness.body)===extend(oldLiteralWitness.body,literalAppendix));
  add("phase-B-supplier-arity",bp.type.args.length===19&&ba.type.args.length===19);
  add("phase-B-source-literal-argument-names",same(bp.type.args,ba.type.args));
  add("phase-B-complete-source-result",composition.new_phase_b_result_at_same_j===resultAtJ);
  add("phase-B-complete-literal-result",composition.new_phase_b_literal_result_at_same_j===literalAtJ);
  add("expanded-ExitRows-literal",! /\bExitRows\b/.test(ba.type.result)&&! /\bExitRows\b/.test(gan.type.result)&&! /\bExitRows\b/.test(aan.type.result));
  const supplied=["P","U","W","L","j","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","(states j after (Nat.le_refl j)).1","phaseB","notNine"];
  for(let i=0;i<supplied.length;i++)add("supplier-argument-"+(i+1),same(composition.supplier_application_arguments[i]?.formal,bp.type.args[i])&&composition.supplier_application_arguments[i]?.supplied===supplied[i]);
  const phaseCall="P196.Research.EightSeventeenExitPorts.same_eight_seventeen_non_nine_exit_ports\n    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR\n    (states j after (Nat.le_refl j)).1 phaseB notNine";
  const tuple="j,after,ancestorRoom,room,notNine,states,nines,swaps,\n    ancestorAfter,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,phaseA";
  for(const [label,d] of [["generic",gn],["actual",an]]){
    add("one-supplier-application:"+label,count(d.body,phaseCall)===1);
    add("single-existing-exit-destructure:"+label,count(d.body,"obtain ⟨"+tuple+"⟩ :=")===1);
    add("same-exit-and-all-old-fields-returned:"+label,count(d.body,"refine ⟨"+tuple+",?_⟩")===1);
    add("phase-B-is-introduced-after-parent:"+label,d.body.indexOf("intro phaseB")>d.body.indexOf("refine ⟨"+tuple+",?_⟩"));
    add("parent-proof-retained-as-first-conjunct:"+label,d.body.includes("refine ⟨previous,?_⟩"));
  }
  add("generic-single-parent-call",count(gn.body,"P196.Research.OneTenEightSeventeenFullPhase.same_complete_two_phase_first_exit")===1);
  add("actual-single-parent-call",count(an.body,"P196.Research.SeventeenOneU26OneVariablePhaseExit.same_u26_one_variable_phase_first_exit")===1);
  add("actual-existing-guarded-witness-selected",an.body.includes(":= previous.2 q4215 q4415 u4 q483 q4910"));
  add("actual-no-second-existential-selection",!an.body.includes("same_complete_two_phase_first_exit")&&!an.body.includes("Classical.choose"));
  const head=composition.exact_copied_head_proof;
  add("actual-head-proof-exact-parent-copy",head.length>0&&count(files[ap.path],head)===1&&count(files[an.path],head)===1);
  add("actual-head-proof-pin",same(H.fingerprint(head),composition.exact_copied_head_binding));
  add("generic-parent-ordered-call",compact(gn.body).includes(compact(gp.type.args.join(" "))));
  add("actual-parent-ordered-call",compact(an.body).includes(compact(ap.type.args.join(" "))));
  for(const [label,d,a] of [["generic",gn,gan],["actual",an,aan]]){
    const entry=publicTypes[label],full=d.header.slice("theorem ".length+d.name.length),literal=a.header.slice("theorem ".length+a.name.length);
    add("public-full-type:"+label,entry.complete_source_type===full&&entry.full_type===full);
    add("public-literal-full-type:"+label,entry.complete_literal_audit_type===literal&&entry.full_literal_type===literal);
    add("public-telescope:"+label,entry.public_telescope===d.type.telescope&&same(entry.argument_names,d.type.args));
    add("source-audit-pins:"+label,same(entry.source_binding,H.fingerprint(files[d.path]))&&same(entry.audit_binding,H.fingerprint(files[a.path])));
    add("literal-direct-complete-application:"+label,compact(a.body)==="by exact P196.Research."+ (label==="generic"?"OneTenEightSeventeenFullPhaseBExit":"SeventeenOneU26OneVariablePhaseBExit")+"."+d.name+" "+d.type.args.join(" "));
  }
  const imports=p=>[...files[p].matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  add("generic-two-required-imports",same(imports(gn.path),["OneTenEightSeventeenFullPhase","EightSeventeenExitPorts"]));
  add("actual-two-required-imports",same(imports(an.path),["SeventeenOneU26OneVariablePhaseExit","EightSeventeenExitPorts"]));
  add("generic-audit-import",same(imports(gan.path),["OneTenEightSeventeenFullPhaseBExit"]));
  add("actual-audit-import",same(imports(aan.path),["SeventeenOneU26OneVariablePhaseBExit"]));
  for(const [path,binding] of Object.entries(bindings.exact_reference_bindings)){
    const got=H.fingerprint(files[path]);add("complete-reference:"+path,got.bytes===binding.bytes&&got.sha256===binding.sha256&&got.git_blob_sha1===binding.git_blob_sha1&&got.mode===binding.mode);
  }
  const parent=json("reference/ParentChecked/LEAN_VERIFICATION.json"),failure=json("reference/PhaseBPartialFailure/LEAN_VERIFICATION.json");
  add("saved-parent-six-passing-stages",parent.stages.length===6&&parent.stages.every(s=>s.returncode===0&&s.timed_out===false));
  add("saved-parent-source-identity",parent.source_commit==="6c12cbae7138e0434ba8197b22748ea3a3ccd283");
  for(const [role,b] of Object.entries(parent.sources))add("parent-native-source-pin:"+role,same(b.binding,H.fingerprint(files["reference/ParentSource/"+b.relative_path])));
  add("saved-phase-B-partial-stages",failure.stages.length===3&&failure.stages[0].returncode===0&&failure.stages[1].returncode===0&&failure.stages[2].returncode===-9&&failure.stages[2].timed_out===true);
  add("saved-phase-B-source-identity",failure.source_commit==="02f3e333f11766a3a210bb6a4f2f98a521c0224f");
  add("phase-B-failure-not-admitted",bindings.phase_b.native_acceptance===false&&scope.phase_b_audit_status==="COMPILE_AND_REPLAY_PASS_LITERAL_AUDIT_TIMEOUT_NOT_ACCEPTED");
  add("no-historical-suite-or-native-run",scope.native_runs===0&&scope.parent_stages_rerun===0&&scope.historical_checker_runs===0&&scope.finite_enumeration_runs===0);
  add("source-only-acceptance-fence",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_acceptance===false&&scope.new_object===null&&scope.control_approval===false);
  add("no-global-closure-or-new-premise",scope.additional_public_premises===0&&scope.global_branch_closure===false&&scope.P196==="UNDECIDED");
  add("column-history-not-reset",scope.current_column_history_seconds==="1102.1589683719926"&&scope.separate_root_phase_b_component_seconds==="184.989905597"&&scope.history_reset===false);
  add("local-offline-qualification",scope.local_materialization==="PENDING_EXECUTOR_RESTORATION");
  add("source-locator-qualified",json("LOCATOR_QUALIFICATIONS.json").phase_b_source.correct_source_file==="EightSeventeenExitPorts.lean");
  const failed=checks.filter(x=>x.status!=="PASS");
  return {schema:1,status:failed.length?"FAIL_CURRENT_SOURCE_ATTACHMENT_DATA":"PASS_CURRENT_SOURCE_ATTACHMENT_DATA",entrypoint:"verifyCompleteStatePhaseBAttachment",checks,passed:checks.length-failed.length,failed:failed.length,native_runs:0,historical_suites_rerun:0,finite_search_runs:0,source_compilation_claimed:false};
}
