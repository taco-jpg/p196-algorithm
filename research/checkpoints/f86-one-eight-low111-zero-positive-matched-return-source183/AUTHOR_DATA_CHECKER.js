
function decls(s) {
 const matches=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)[\s\S]*?:=/gm)];
 return matches.map((m,i)=>{
   const start=m.index,header=m[0].slice(0,-2).trimEnd(),tail=s.slice(start+m[0].length);
   const endRel=tail.search(/\n(?:(?:private )?(?:theorem|def) |#print|#check|end )/);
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

function strip(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
function split(s){s=strip(s);let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(s[i]==="∧"&&depth===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("no top conjunction");}
function verifyZeroPositiveMatchedReturn(files,H) {
 const checks=[]; const ck=(id,value,observed=null)=>checks.push({id,pass:!!value,observed});
 const j=p=>JSON.parse(files[p]); const eq=(a,b)=>H.canon(a)===H.canon(b);
 const scope=j("SOURCE_SCOPE.json"),pub=j("PUBLIC_TYPES.json"),composition=j("PROOF_COMPOSITION.json");
 const dep=j("DEPENDENCY_BINDINGS.json"),copies=j("COPIED_PROOF_BINDINGS.json"),templates=j("LITERAL_EXPANSION_TEMPLATES.json");
 const paths=Object.keys(scope.source_files),sources=paths.map(p=>files[p]);
 const declarations=sources.flatMap(decls), publicDecls=declarations.filter(d=>d.kind==="theorem"&&!d.private&&!d.name.startsWith("literal_"));
 const audits=declarations.filter(d=>d.kind==="theorem"&&d.name.startsWith("literal_"));
 function expand(s){for(let k=0;k<40;k++){const n=expandAliases(s,templates);if(n===s)return s;s=n;}throw Error("literal expansion did not stabilize");}
 for(const p of paths){
  ck("source-whole:"+p,eq(H.fingerprint(files[p]),scope.source_files[p]),H.fingerprint(files[p]));
  ck("source-balanced:"+p,balanced(files[p]));
  ck("no-proof-escape:"+p,!/\b(?:sorry|admit|sorryAx|unsafe|native_decide)\b/.test(files[p])&&!/^axiom\s/m.test(files[p])&&!/set_option\s+(?:linter.unusedVariables|warningAsError)\s+false/.test(files[p]));
 }
 ck("five-public-interfaces",publicDecls.length===5&&pub.interfaces.length===5);
 ck("public-arities",eq(publicDecls.map(d=>telescope(d.header).args.length),[18,11,31,31,50]));
 ck("five-literal-interfaces",audits.length===5);
 for(const declared of pub.interfaces){
  const d=publicDecls.find(x=>x.name===declared.name),a=audits.find(x=>x.name==="literal_"+declared.name);
  ck("complete-source-header:"+declared.name,d&&d.header===declared.complete_header);
  ck("complete-source-proof:"+declared.name,d&&d.body===declared.proof);
  ck("complete-source-type:"+declared.name,d&&telescope(d.header).result===declared.complete_type);
  ck("complete-literal-header:"+declared.name,a&&a.header===declared.complete_literal_header);
  ck("complete-literal-type:"+declared.name,a&&telescope(a.header).result===declared.complete_literal_type);
  ck("same-argument-names:"+declared.name,d&&a&&eq(telescope(d.header).args,telescope(a.header).args));
  ck("exact-direct-literal-application:"+declared.name,a&&compact(a.body).endsWith(telescope(d.header).args.join(" ")));
  ck("source-axiom-query:"+declared.name,sources.filter(s=>s.includes("#print axioms P196.Research.")&&s.includes("."+declared.name+"\n")).length===1);
  ck("literal-axiom-query:"+declared.name,sources.filter(s=>s.includes("Literal.literal_"+declared.name+"\n")).length===1);
  if(declared.arity!==50&&declared.name!=="same_complete_phase_b_zero_positive_matched_return")
   ck("new-complete-literal-expansion:"+declared.name,compact(strip(telescope(a.header).result))===compact(strip(expand(telescope(d.header).result)))&&compact(telescope(a.header).telescope)===compact(expand(telescope(d.header).telescope)));
 }
 const generic=files[paths[0]];
 const genericDecl=decls(generic);
 ck("exact-private-copy-count",genericDecl.filter(d=>d.private).length===12&&copies.copies.length===12);
 for(const item of copies.copies){
  const old=decls(files[item.origin]).find(d=>d.name===item.name),now=genericDecl.find(d=>d.name===item.name);
  ck("copied-source-body:"+item.name,old&&old.block===item.block);
  ck("copied-current-body:"+item.name,now&&now.block===item.block);
  const descriptor=dep.copies.find(x=>x.name===item.name);
  ck("copied-whole-binding:"+item.name,descriptor&&eq(H.fingerprint(item.block),{bytes:descriptor.bytes,sha256:descriptor.sha256,git_blob_sha1:descriptor.git_blob_sha1,mode:descriptor.mode}));
 }
 for(const op of composition.operations){
  const old=decls(files[op.parent_file]).find(d=>d.name===op.parent_declaration);
  const current=decls(files[op.current_file]).find(d=>d.name===op.current_declaration);
  ck("parent-unique-forward:"+op.name,old&&old.header.split(op.before).length===2);
  ck("parent-unique-inverse:"+op.name,current&&current.header.split(op.after).length===2);
  ck("whole-parent-header-inverse:"+op.name,old&&current&&current.header.replace(op.after,op.before).replace(op.rename_after,op.rename_before)===old.header);
  ck("whole-parent-telescope:"+op.name,old&&current&&telescope(old.header).telescope===telescope(current.header).telescope);
 }
 ck("four-parent-inverses",composition.operations.length===4);
 ck("source-parent-entire-graft",dep.parent_complete_graft.whole_bodies===61&&dep.parent_complete_graft.path==="parent");
 ck("parent-publication-identity",eq(j("reference/Parent_PUBLICATION_COMPLETE.json").candidate,scope.parent));
 ck("parent-readback-identity",eq(H.fingerprint(files["reference/Parent_SOURCE_READBACK.json"]),{bytes:scope.parent_readback.bytes,sha256:scope.parent_readback.sha256,git_blob_sha1:scope.parent_readback.git_blob_sha1,mode:scope.parent_readback.mode}));
 const parentReport=j("parent/AUTHOR_DATA_REPORT.json");
 ck("saved-parent-report-authenticated-only",parentReport.passed===155&&parentReport.failed===0);
 const canonical=genericDecl.find(d=>d.name==="same_canonical_nine_future_complete_step");
 const oldCanonical=decls(files["reference/Checked/ComplementaryFutureNineStep.lean"]).find(d=>d.name==="future_nine_step_with_polarity");
 ck("canonical-same-eighteen-arguments",eq(telescope(canonical.header).args,telescope(oldCanonical.header).args));
 ck("canonical-complete-old-conclusion",compact(strip(split(telescope(canonical.header).result)[0]))===compact(strip(telescope(oldCanonical.header).result)));
 ck("canonical-old-prefix-exact",oldCanonical.body.startsWith(copies.canonical_prefix.original_prefix));
 ck("canonical-current-prefix-exact",canonical.body.startsWith(copies.canonical_prefix.current_prefix));
 ck("canonical-old-theorem-application",canonical.body.includes("P196.Research.ComplementaryFutureNineStep.future_nine_step_with_polarity\n    q L i b hq hB hi hg hB0 hC0 hsmall hb hqi hql hqh hBi hBl hCl"));
 const finite=genericDecl.find(d=>d.name==="same_lower_nine_first_positive_matched_return");
 ck("finite-retained-return-consumed",finite.body.includes("obtain ⟨finish,base,after,inside,bound,matched,uExit,run⟩ := hReturn"));
 ck("finite-existing-finish-preserved",finite.body.includes("exact ⟨after,inside,bound,matched,uExit,run⟩"));
 ck("finite-run-induction",finite.body.includes("induction d with")&&finite.body.includes("have transport : ∀ d, n+d<finish"));
 ck("finite-both-length-cases",finite.body.includes("by_cases immediate : finish=n+1")&&finite.body.includes("have long : n+1<finish"));
 ck("finite-reflected-bit-is-actual",finite.body.includes("let b := carry Q (L-n)"));
 ck("finite-width-from-same-head",finite.body.includes("room_after_nonhead P W finish hP inside hP0")&&finite.body.includes("have finishV : finish<V"));
 ck("finite-same-ancestor-step",finite.body.includes("A P V last hA (by omega) hGrowA hAP previous.2.1"));
 ck("finite-saved-predecessor-step",finite.body.includes("P U W last hP (by omega) hGrowP hPU lowerLast"));
 ck("all-three-surviving-values",generic.includes("have exitValues : U finish=14 ∨ U finish=17 ∨ U finish=18"));
 ck("all-three-positive-bases",generic.includes("have baseValues : base=4 ∨ base=7 ∨ base=8"));
 for(const name of ["same_complete_phase_b_zero_positive_matched_return","same_u26_one_phase_b_zero_positive_matched_return"]){
  const d=publicDecls.find(x=>x.name===name);
  ck("same-selected-future-projection:"+name,d.body.includes("have current := data.2.2 zero nine"));
  ck("same-existing-lower-witness:"+name,d.body.includes("have retainedReturn := data.1.1.2 zero"));
  ck("new-finite-call-derived-premises:"+name,d.body.includes("hcU hcT hcR hcQ hcB hcC hsmall current.2 current.1.2.1 retainedReturn"));
  ck("complete-parent-forwarded:"+name,d.body.includes("refine ⟨previous.1,?_⟩")&&d.body.includes("refine ⟨exit,data.1,data.2,?_⟩"));
 }
 const actual=publicDecls.find(x=>x.name==="same_u26_one_phase_b_zero_positive_matched_return");
 ck("actual-head-ten-derived",actual.body.includes("have head := folded_emission_overflow A V 0 hA.1 hGrowA")&&actual.body.includes("have hP0 : P 0=10"));
 ck("actual-twelve-leading-guards",actual.body.includes("intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40"));
 ck("actual-five-later-guards",actual.body.includes("intro q4215 q4415 u4 q483 q4910"));
 ck("same-two-conclusion-guards",scope.guards.new_conclusion_guards.length===0&&eq(scope.guards.reused_conclusion_guards,["U(exit+1)=0","U(exit+2)=9"]));
 for(const d of pub.definitions){
  ck("complete-definition:"+d.name,genericDecl.find(x=>x.name===d.name)?.block===d.complete_declaration);
  ck("definition-binding:"+d.name,eq(H.fingerprint(d.complete_declaration),{bytes:d.bytes,sha256:d.sha256,git_blob_sha1:d.git_blob_sha1,mode:d.mode}));
  ck("new-alias-absent-from-literals:"+d.name,!new RegExp("\\b"+d.name+"\\b").test(sources[1]+sources[3]));
 }
 const receipt=j("reference/Checked/COMPLEMENTARY_LEAN_VERIFICATION.json");
 ck("checked-complementary-whole-source",eq(H.fingerprint(files["reference/Checked/ComplementaryFutureNineStep.lean"]),receipt.source));
 ck("saved-complementary-three-pass",receipt.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&receipt.stages.length===3&&receipt.stages.every(s=>s.returncode===0&&!s.timed_out&&s.dependency_objects_unchanged));
 ck("saved-complementary-same-object",receipt.stages.every(s=>eq(s.object,receipt.object)));
 ck("source-only-classification-qualified",dep.scalar_source_only.status==="SOURCE_ONLY_UNCOMPILED"&&dep.scalar_source_only.whole_component_imported===false&&dep.scalar_source_only.AncestorFilter_acceptance_inferred===false);
 ck("source-only-classification-whole",eq(H.fingerprint(files["reference/SourceOnly/LowerZeroNinePhaseExit.lean"]),dep.scalar_source_only.source));
 ck("checked-ancestor-exact-locator",typeof files[dep.checked_ancestor_source.file]==="string");
 ck("current-two-generic-imports",generic.startsWith("import OneEightLow111ZeroNineFutureEntry\nimport ComplementaryFutureNineStep\n"));
 ck("no-Uniform-source-only-import",!/^import LowerZeroNinePhaseExit$/m.test(generic));
 ck("no-new-caller-premises",scope.new_caller_premises===0);
 ck("source-only-status",scope.status==="SOURCE_ONLY_UNCOMPILED");
 ck("no-new-native-object",scope.new_object===null&&scope.native_acceptance===false&&scope.control_approval===false);
 ck("no-execution-or-old-suite",scope.native_runs===0&&scope.official_replays===0&&scope.imported_audit_runs===0&&scope.old_suite_runs===0&&scope.finite_enumerations===0);
 ck("no-cost-reset",scope.history.new_native_cost===0&&scope.history.current_live_ledger_not_inferred===true);
 ck("P196-open",scope.P196==="UNDECIDED");
 return {schema:"p196-zero-positive-return-current-data-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"FAIL_SOURCE_DATA_ONLY",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_runs:0,old_suite_runs:0,finite_enumerations:0};
}
