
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

function expandAliases(source,templates) {
 let current=source;
 for(const [key,definition] of Object.entries(templates)){
  const pattern=/[A-Za-z_][A-Za-z0-9_'.]*/g;
  let result="",cursor=0,match;
  while((match=pattern.exec(current))!==null){
   if(match[0]!==key)continue;
   let end=pattern.lastIndex,values=[];
   for(let a=0;a<definition.args.length;a++){
    while(/\s/.test(current[end]||""))end++;
    let start=end;
    if(current[end]==="("){
     let depth=1;end++;
     while(end<current.length&&depth){if(current[end]==="(")depth++;else if(current[end]===")")depth--;end++;}
     if(depth)throw Error("unbalanced argument "+key);
    }else{
     const atom=current.slice(end).match(/^(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/);
     if(!atom)throw Error("missing argument "+key);end+=atom[0].length;
    }
    values.push(current.slice(start,end));
   }
   const substitutions=Object.fromEntries(definition.args.map((name,i)=>[name,values[i]]));
   const body=definition.body.replace(/[A-Za-z_][A-Za-z0-9_]*/g,token=>substitutions[token]??token);
   result+=current.slice(cursor,match.index)+"("+body+")";cursor=end;pattern.lastIndex=end;
  }
  current=result+current.slice(cursor);
 }
 return current;
}

function guards(s,n){let d=0,c=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="→"&&d===0&&++c===n)return{prefix:s.slice(0,i+1),body:s.slice(i+1).trim()};}throw Error("guard count "+n);}
function instantiate(s,m){return s.replace(/[A-Za-z_][A-Za-z0-9_]*/g,t=>m[t]??t);}
function typeOnly(d){return d.header.replace(/^(?:private )?(?:theorem|def) [^\s(:]+/,"");}
function verifyPhaseBMatchedExitConnection(files,H){
 const checks=[],check=(name,ok)=>checks.push({name,status:ok?"PASS":"FAIL"});
 const J=p=>JSON.parse(files[p]),one=(p,n)=>{const d=decls(files[p]).filter(d=>d.name===n);if(d.length!==1)throw Error("declaration "+p+" "+n);return d[0];};
 const equal=(a,b)=>H.canon(a)===H.canon(b),same=(a,b)=>compact(a)===compact(b);
 const pinMatches=(s,p)=>{const a=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);};
 const expected={"draft/EightSeventeenMatchedExitConnection.lean":{"bytes":14288,"sha256":"804de9b3c9d18ae66b96031846dc7a9ffb13d1ce40f891e7fe258efa2122f5ab","git_blob_sha1":"a4b2e3599decdd7949f2e9aacd9eba30d462022c","mode":"100644"},"draft/SeventeenOneU26OneMatchedExitConnection.lean":{"bytes":31526,"sha256":"c58f5439f02a1368530d685687c3cfa72fa6c743a95f4c58015510358c1fe60c","git_blob_sha1":"7c63aa6a130e1bf29c69ff3460745ac3bada51b7","mode":"100644"},"draft/EightSeventeenMatchedExitConnectionAudit.lean":{"bytes":19569,"sha256":"bffa39438613f0f19a0961d5d63afa4ccf1ae47142196aa55d6b90bbc64d2a9d","git_blob_sha1":"3bcd0e2da2ebcbabbe71bd3121cd9e6cd3cd0d2b","mode":"100644"},"draft/SeventeenOneU26OneMatchedExitConnectionAudit.lean":{"bytes":35812,"sha256":"1c8aadf9cd40af3c294d8dd9adcda97ea8681b3d9dec61daad9a5ae152e977b5","git_blob_sha1":"1e971e58394e44bcf6fc364c35ba1558e303aed6","mode":"100644"}};
 for(const [p,b]of Object.entries(expected)){check("exact-current-body:"+p,pinMatches(files[p],b));check("balanced-current-body:"+p,balanced(files[p]));check("no-forbidden-term:"+p,!/\b(?:sorry|admit|unsafe|axiom)\b/.test(files[p].replace(/^#print axioms.*$/gm,"")));check("no-native-eval:"+p,!/#(?:eval|reduce)|native_decide/.test(files[p]));}
 const types=J("PUBLIC_TYPES.json"),composition=J("SOURCE_COMPOSITION.json"),scope=J("SOURCE_SCOPE.json"),deps=J("CURRENT_DEPENDENCY_BINDINGS.json"),search=J("BOUNDED_REUSE_SEARCH.json");
 const declarations={};
 for(const key of ["ports","generic","actual"]){
  const t=types[key],s=one(t.source_file,t.public_name),a=one(t.audit_file,t.literal_name),st=telescope(s.header),at=telescope(a.header);
  declarations[key]={s,a,st,at};
  check(key+":source-arity",st.args.length===t.arity);
  check(key+":literal-arity",at.args.length===t.arity);
  check(key+":argument-names",equal(st.args,t.argument_names)&&equal(st.args,at.args));
  check(key+":complete-source-type",typeOnly(s)===t.complete_source_type&&t.full_type===t.complete_source_type);
  check(key+":complete-literal-type",typeOnly(a)===t.complete_literal_audit_type&&t.full_literal_type===t.complete_literal_audit_type);
  check(key+":public-telescope",st.telescope===t.public_telescope);
  check(key+":complete-headers",s.header===t.source_header&&a.header===t.literal_header);
  check(key+":source-pin",pinMatches(files[t.source_file],t.source));
  check(key+":audit-pin",pinMatches(files[t.audit_file],t.audit));
  check(key+":zero-extra-premises",t.additional_public_premises===0);
  check(key+":direct-literal-application",a.body.includes("exact P196.Research."+(key==="actual"?"SeventeenOneU26OneMatchedExitConnection":"EightSeventeenMatchedExitConnection")+"."+t.public_name+"\n")&&same(a.body.replace(/^\s*by\s*exact\s+\S+\s*/,""),st.args.join(" ")));
 }
 const b=one("reference/PhaseB/EightSeventeenExitPorts.lean","same_eight_seventeen_non_nine_exit_ports"),ba=one("reference/PhaseB/EightSeventeenExitPortsAudit.lean","literal_same_eight_seventeen_non_nine_exit_ports");
 const g=one("reference/Parent/OneTenEightSeventeenFullPhaseBExit.lean","same_complete_two_phase_first_exit_with_phase_b"),ga=one("reference/Parent/OneTenEightSeventeenFullPhaseBExitAudit.lean","literal_same_complete_two_phase_first_exit_with_phase_b");
 const a=one("reference/Parent/SeventeenOneU26OneVariablePhaseBExit.lean","same_u26_one_variable_phase_first_exit_with_phase_b"),aa=one("reference/Parent/SeventeenOneU26OneVariablePhaseBExitAudit.lean","literal_same_u26_one_variable_phase_first_exit_with_phase_b");
 const bt=telescope(b.header),bat=telescope(ba.header),gt=telescope(g.header),gat=telescope(ga.header),at=telescope(a.header),aat=telescope(aa.header);
 for(const [key,old,oldA]of [["ports",bt,bat],["generic",gt,gat],["actual",at,aat]]){
  check(key+":unchanged-source-telescope",declarations[key].st.telescope===old.telescope);
  check(key+":unchanged-literal-telescope",declarations[key].at.telescope===oldA.telescope);
 }
 check("ports:whole-parent-result",same(strip(split(declarations.ports.st.result)[0]),bt.result));
 check("ports:whole-parent-literal-result",same(strip(split(declarations.ports.at.result)[0]),bat.result));
 check("generic:whole-parent-result",same(strip(split(declarations.generic.st.result)[0]),gt.result));
 check("generic:whole-parent-literal-result",same(strip(split(declarations.generic.at.result)[0]),gat.result));
 const oldActual=guards(at.result,12),newActual=guards(declarations.actual.st.result,12),oldLiteral=guards(aat.result,12),newLiteral=guards(declarations.actual.at.result,12);
 check("actual:exact-twelve-source-guards",oldActual.prefix===newActual.prefix);
 check("actual:exact-twelve-literal-guards",oldLiteral.prefix===newLiteral.prefix);
 check("actual:whole-parent-result",same(strip(split(newActual.body)[0]),oldActual.body));
 check("actual:whole-parent-literal-result",same(strip(split(newLiteral.body)[0]),oldLiteral.body));
 const oldFive=guards(strip(split(oldActual.body)[1]),5),newFive=guards(strip(split(newActual.body)[1]),5);
 const oldFiveLit=guards(strip(split(oldLiteral.body)[1]),5),newFiveLit=guards(strip(split(newLiteral.body)[1]),5);
 check("actual:exact-five-source-guards",oldFive.prefix===newFive.prefix);
 check("actual:exact-five-literal-guards",oldFiveLit.prefix===newFiveLit.prefix);
 check("generic:same-j-complete-old-witness",same(strip(split(declarations.generic.st.result)[1]),strip(split(gt.result)[1])+" ∧ ("+composition.new_addition+")"));
 check("generic:same-j-complete-old-literal-witness",same(strip(split(declarations.generic.at.result)[1]),strip(split(gat.result)[1])+" ∧ ("+composition.new_literal_addition+")"));
 check("actual:same-j-complete-old-witness",same(newFive.body,strip(oldFive.body)+" ∧ ("+composition.new_addition+")"));
 check("actual:same-j-complete-old-literal-witness",same(newFiveLit.body,strip(oldFiveLit.body)+" ∧ ("+composition.new_literal_addition+")"));
 for(const [key,body]of [["ports",composition.small_proof],["generic",composition.generic_proof],["actual",composition.actual_proof]])check(key+":complete-proof-binding",declarations[key].s.body.replace(/^\s*by\n/,"").trim()===body.trim());
 check("private:three-complete-bodies",decls(files[types.ports.source_file]).filter(d=>d.private).map(d=>d.block).join("\n\n")===composition.private_helpers.trim());
 const exitMatch=one(types.ports.source_file,"exit_ports_match"),scalar=one(types.ports.source_file,"successor_arithmetic_bound");
 check("matched:one-determined-base",exitMatch.body.includes("let base := U (i+1)-8"));
 check("matched:all-four-exits",same(telescope(exitMatch.header).groups[2],"(values : U (i+1)=10 ∨ U (i+1)=11 ∨ U (i+1)=12 ∨ U (i+1)=14)"));
 check("matched:both-carry-alternatives",exitMatch.body.includes("rcases ports with ⟨relation,back,low⟩ | ⟨relation,back,low⟩")&&(exitMatch.body.match(/exact low\.trans back\.symm/g)||[]).length===2);
 check("matched:exact-same-P-frame",exitMatch.body.includes("change P (i+1)=base+9*carry P (W-(i+1)) ∧\n    carry P (i+2)=carry P (W-(i+1))"));
 check("matched:bases-two-three-four-six",composition.matched_bases.join(",")==="2,3,4,6");
 const ancestor=one("reference/Checked/ActualAncestorPhaseClosure.lean","same_matched_ancestor_phase_step"),future=one("reference/Checked/NineZeroLowFutureTransition.lean","future_nine_zero_next_low_support");
 const anc=telescope(ancestor.header),ft=telescope(future.header);
 check("supplier:ancestor-exact-eleven",anc.args.length===11&&anc.args.join(" ")==="A P V i base hA hi hGrowA hAP hBase hMatch");
 check("supplier:future-exact-fourteen",ft.args.length===14&&ft.args.join(" ")==="q L i hq hB hi hg hB0 hC0 hsmall hqi hql hBl hCl");
 check("supplier:ancestor-complete-result-at-exit",composition.exact_checked_ancestor_result_instantiated_at_exit===instantiate(anc.result,{A:"P",P:"U",V:"W",i:"(i+1)"}));
 const q="(nextColumns (nextColumns (nextColumns U L) L) L)";
 check("supplier:future-complete-result-at-same-j",composition.exact_checked_future_result_at_same_j===instantiate(ft.result,{q,i:"j"}));
 check("supplier:exact-ancestor-call",declarations.ports.s.body.includes("P U W (i+1) base hP room hGrowP hPU (phase_base_bound base bases) matched"));
 check("supplier:exact-phase-B-nineteen-call",declarations.ports.s.body.includes(bt.args.join(" ")));
 check("successor:full-ancestor-result-retained",composition.new_matched_result.includes(composition.exact_checked_ancestor_result_instantiated_at_exit));
 check("successor:bound-isolated",telescope(scalar.header).args.length===4&&scalar.body.trim()==="by\n  omega");
 check("successor:all-three-alternatives-retained",declarations.ports.s.body.includes("rcases step.2 with")&&declarations.ports.s.body.includes("⟨_nextLower,nextSum⟩ | ⟨_nextUpper,nextSum⟩"));
 check("successor:strict-room-reused",declarations.ports.s.body.includes("simpa only [Nat.add_assoc,Nat.reduceAdd] using previous.1"));
 check("successor:bound-present",composition.new_matched_result.includes("U ((i+1)+1)≤base+10"));
 for(const key of ["generic","actual"]){
  const body=declarations[key].s.body;
  check(key+":single-old-selected-witness",(body.match(/obtain ⟨j,/g)||[]).length===1&&body.includes("phaseA,phaseBPorts⟩ := previous.2"));
  check(key+":same-selected-witness-return",body.includes("refine ⟨j,after,ancestorRoom,room,notNine,states,nines,swaps,"));
  check(key+":full-old-tuple-return",body.includes("ancestorAfter,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,phaseA,phaseBPorts,?_,?_⟩"));
  check(key+":future-state-from-same-j",body.includes("(states j after (Nat.le_refl j)).2.2.1"));
  check(key+":future-width-from-retained-room",body.includes("Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self (j+1)) room)\n        (Nat.lt_succ_self W)"));
  check(key+":exact-future-call",body.includes(q+" L j hQ hB roomL hcQ hcB hcC hsmall qj qlj blj clj"));
  check(key+":same-j-phase-B-call",body.includes("P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR\n      (states j after (Nat.le_refl j)).1 phaseB notNine).2"));
 }
 check("actual:derived-head-port",declarations.actual.s.body.includes(composition.head_proof_indentation_only_copy));
 const parentHead=a.body.slice(a.body.indexOf("  have head :="),a.body.indexOf("\n  exact",a.body.indexOf("  have head :=")));
 check("actual:head-proof-exact-parent-copy",compact(composition.head_proof_indentation_only_copy)===compact(parentHead));
 check("actual:no-new-existential-ancestor",!/(?:obtain|rcases) ⟨(?:A|P|U|a|p|V|W),/.test(declarations.actual.s.body));
 check("actual:parent-called-once",(declarations.actual.s.body.match(/same_u26_one_variable_phase_first_exit_with_phase_b/g)||[]).length===1);
 check("generic:parent-called-once",(declarations.generic.s.body.match(/same_complete_two_phase_first_exit_with_phase_b/g)||[]).length===1);
 const templates=composition.alias_expansion_templates;
 for(const key of ["Matched","CarryTransfer","LowerMismatch","UpperMismatch"]){
  const provider=["LowerMismatch","UpperMismatch"].includes(key)?"reference/Checked/ActualAncestorPhaseClosure.lean":"reference/Checked/NineMatchedAncestorPorts.lean",d=one(provider,key);
  check("literal:exact-definition:"+key,equal(telescope(d.header).args,templates[key].args)&&d.body.trim()===templates[key].body.trim());
 }
 check("literal:full-new-matched-expansion",expandAliases(composition.new_matched_result,templates)===composition.new_matched_literal_result);
 check("literal:full-new-addition-expansion",expandAliases(composition.new_addition,templates)===composition.new_literal_addition);
 check("literal:ports-exact-appendix",same(strip(split(declarations.ports.at.result)[1]),composition.new_matched_literal_result));
 for(const [path,pin]of Object.entries(deps.reference_origins))check("reference-whole-identity:"+path,pin.complete_prior_body===true&&pinMatches(files[path],pin));
 const an=J("reference/Checked/ANCESTOR_NATIVE.json"),fn=J("reference/Checked/FUTURE_NATIVE.json"),pn=J("reference/PhaseB/LEAN_VERIFICATION.json");
 check("saved-ancestor:three-successful-stages",an.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&an.stages.length===3&&an.stages.every(s=>s.returncode===0&&!s.timed_out));
 check("saved-ancestor:source-audit-bindings",pinMatches(files["reference/Checked/ActualAncestorPhaseClosure.lean"],an.source)&&pinMatches(files["reference/Checked/ActualAncestorPhaseClosureAudit.lean"],an.audit));
 check("saved-future:six-successful-stages",fn.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&fn.stages.length===6&&fn.stages.every(s=>s.returncode===0&&!s.timed_out));
 check("saved-future:source-audit-bindings",pinMatches(files["reference/Checked/NineZeroLowFutureTransition.lean"],fn.sources.generic_source.binding)&&pinMatches(files["reference/Checked/NineZeroLowFutureTransitionAudit.lean"],fn.sources.generic_audit.binding));
 check("phase-B:partial-failure-preserved",pn.status==="FAILED"&&pn.stages.length===3&&pn.stages[0].returncode===0&&pn.stages[1].returncode===0&&pn.stages[2].returncode===-9&&pn.stages[2].timed_out===true);
 check("phase-B:separate-timeout-cost",pn.current_charge_seconds==="184.989905597");
 check("scope:original-hypotheses-preserved",scope.additional_public_premises===0&&equal(scope.public_arities,{ports:19,generic:31,actual:50})&&equal(scope.unchanged_actual_guards,{leading:12,later:5}));
 check("scope:all-four-exits-and-free-bits",equal(scope.exit_values_preserved,[10,11,12,14])&&scope.free_reflected_bits_preserved===true&&scope.complete_future_cases_preserved===true);
 check("scope:source-only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_acceptance===false&&scope.new_object===null&&scope.control_approval===false);
 check("scope:no-native-or-old-suites",scope.native_runs===0&&scope.historical_suite_repeats===0&&scope.finite_enumeration_runs===0&&scope.parent_stage_repeats===0);
 check("scope:no-closure-or-invariant",scope.global_branch_closure===false&&scope.invariant_claim===false&&scope.P196==="UNDECIDED");
 check("scope:history-preserved",scope.column_history_seconds==="1102.1589683719926"&&scope.history_reset===false);
 check("scope:upstream-original-boundary-retained",scope.original_17_14_five_upstream_edited===false&&scope.new_original196_consumer===false);
 check("scope:parent-remains-pending",deps.parent.status==="SOURCE_ONLY_PARENT_GENUINE_PEER_ASSIGNED_TO_CAP"&&deps.parent.native_acceptance===false&&deps.phase_b.native_acceptance===false);
 check("reuse:bounded-search-only",search.repository_wide_absence_claim===false&&search.old_enumeration_runs===0);
 check("reuse:corridor-not-imported",!/^import .*Corridor/gm.test(files[types.ports.source_file]+files[types.actual.source_file]));
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
 check("recipe:complete-current-inputs",recipe.ordered_whole_text_inputs.every(p=>typeof files[p]==="string")&&new Set(recipe.ordered_whole_text_inputs).size===recipe.ordered_whole_text_inputs.length);
 return{schema:1,status:checks.every(c=>c.status==="PASS")?"PASS_BOUNDED_PHASE_B_MATCHED_EXIT_SOURCE_DATA":"FAIL",entrypoint:"verifyPhaseBMatchedExitConnection",checks,passed:checks.filter(c=>c.status==="PASS").length,failed:checks.filter(c=>c.status!=="PASS").length,native_runs:0,historical_suites_rerun:0,finite_enumeration_runs:0,source_compilation_claimed:false};
}
