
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

function guards(s,n){s=strip(s);let depth=0,count=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="→"&&depth===0&&++count===n)return {prefix:s.slice(0,i+1),body:s.slice(i+1).trim()};}throw Error("guard count "+n);}
function witness(s){s=strip(s);if(!s.startsWith("∃ j,"))throw Error("same j witness");return s.slice(4).trim();}
function verifyPhaseBFourteenMatchedReturn(files,H){
 const records=[];const check=(id,ok,detail={})=>records.push({id,pass:!!ok,...detail});
 const eq=(id,a,b)=>check(id,H.canon(a)===H.canon(b));
 const J=p=>JSON.parse(files[p]); const find=(s,n)=>decls(s).find(d=>d.name===n);
 const gPath="draft/EightSeventeenFourteenMatchedReturn.lean",aPath="draft/SeventeenOneU26OneFourteenMatchedReturn.lean";
 const gaPath="draft/EightSeventeenFourteenMatchedReturnAudit.lean",aaPath="draft/SeventeenOneU26OneFourteenMatchedReturnAudit.lean";
 const g=files[gPath],a=files[aPath],ga=files[gaPath],aa=files[aaPath],types=J("PUBLIC_TYPES.json"),comp=J("SOURCE_COMPOSITION.json"),scope=J("SOURCE_SCOPE.json"),dep=J("CURRENT_DEPENDENCY_BINDINGS.json"),recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
 for(const p of recipe.ordered_whole_text_inputs)check("whole:"+p,typeof files[p]==="string");
 check("recipe-unique",new Set(recipe.ordered_whole_text_inputs).size===recipe.ordered_whole_text_inputs.length);
 eq("recipe-entrypoint",recipe.entrypoint,"verifyPhaseBFourteenMatchedReturn");
 for(const [p,origin] of Object.entries(dep.complete_reuse_origins)){
  const f=H.fingerprint(files[p]);eq("reuse-size:"+p,f.bytes,origin.bytes);eq("reuse-sha:"+p,f.sha256,origin.sha256);eq("reuse-git:"+p,f.git_blob_sha1,origin.git_blob_sha1);
 }
 const decl=[...decls(g),...decls(a)], audits=[...decls(ga),...decls(aa)];
 for(const t of types.source_interfaces){
  const d=decl.find(x=>x.name===t.name),aud=audits.find(x=>x.name==="literal_"+t.name),dt=telescope(d.header),at=telescope(aud.header);
  eq(t.name+":source-header",d.header,t.complete_source_header);eq(t.name+":literal-header",aud.header,t.complete_literal_header);
  eq(t.name+":arity",dt.args.length,t.arity);eq(t.name+":literal-arity",at.args.length,t.arity);eq(t.name+":arguments",dt.args,at.args);
  eq(t.name+":source-type",dt.result,t.complete_source_type);eq(t.name+":literal-type",at.result,t.complete_literal_type);
  check(t.name+":complete-source-query",g.includes("#print axioms "+t.name)||a.includes("#print axioms "+t.name));
  check(t.name+":complete-literal-query",ga.includes("#print axioms literal_"+t.name)||aa.includes("#print axioms literal_"+t.name));
 }
 eq("public-arities",types.source_interfaces.map(x=>x.arity),[24,19,31,50]);
 for(const p of [gPath,aPath,gaPath,aaPath]){
  check("balanced:"+p,balanced(files[p]));check("no-forbidden:"+p,!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(files[p]));
  check("no-skip-kernel:"+p,!/skipKernelTC|maxHeartbeats\s+0/.test(files[p]));
 }
 const parentG=files["reference/Parent/EightSeventeenMatchedExitConnection.lean"],parentA=files["reference/Parent/SeventeenOneU26OneMatchedExitConnection.lean"];
 const parentGA=files["reference/Parent/EightSeventeenMatchedExitConnectionAudit.lean"],parentAA=files["reference/Parent/SeventeenOneU26OneMatchedExitConnectionAudit.lean"];
 const pairs=[["same_phase_b_fourteen_matched_return","same_phase_b_exit_matched_successor"],["same_complete_phase_b_fourteen_return","same_complete_phase_b_exit_connection"]];
 for(const [name,old] of pairs){
  const now=telescope(find(g,name).header),before=telescope(find(parentG,old).header),lit=telescope(find(ga,"literal_"+name).header),oldLit=telescope(find(parentGA,"literal_"+old).header);
  eq(name+":unchanged-telescope",now.telescope,before.telescope);eq(name+":unchanged-literal-telescope",lit.telescope,oldLit.telescope);
  eq(name+":whole-parent-first-conjunct",strip(split(now.result)[0]),before.result);
  eq(name+":whole-literal-parent-first-conjunct",strip(split(lit.result)[0]),oldLit.result);
  if(name===pairs[0][0])eq(name+":new-literal-expansion",compact(expandAliases(split(now.result)[1],comp.source_and_literal_expansions)),compact(split(lit.result)[1]));
  else{
   const witnessNew=split(witness(split(now.result)[1])),witnessOld=witness(split(before.result)[1]);
   const witnessLit=split(witness(split(lit.result)[1])),witnessOldLit=witness(split(oldLit.result)[1]);
   eq("generic-same-j-whole-witness",strip(witnessNew[0]),witnessOld);
   eq("generic-same-j-whole-literal-witness",strip(witnessLit[0]),witnessOldLit);
   eq("generic-new-literal-expansion",compact(expandAliases(witnessNew[1],comp.source_and_literal_expansions)),compact(witnessLit[1]));
  }
 }
 const act=telescope(find(a,"same_u26_one_phase_b_fourteen_return").header),oldAct=telescope(find(parentA,"same_u26_one_phase_b_exit_connection").header),litAct=telescope(find(aa,"literal_same_u26_one_phase_b_fourteen_return").header),oldLitAct=telescope(find(parentAA,"literal_same_u26_one_phase_b_exit_connection").header);
 eq("actual50-whole-telescope",act.telescope,oldAct.telescope);eq("actual50-literal-whole-telescope",litAct.telescope,oldLitAct.telescope);
 const ag=guards(act.result,12),og=guards(oldAct.result,12),alg=guards(litAct.result,12),olg=guards(oldLitAct.result,12);
 eq("actual12-guards",ag.prefix,og.prefix);eq("literal12-guards",alg.prefix,olg.prefix);
 eq("actual-whole-parent",strip(split(ag.body)[0]),og.body);eq("literal-whole-parent",strip(split(alg.body)[0]),olg.body);
 const tail=guards(split(ag.body)[1],5),oldTail=guards(split(og.body)[1],5),litTail=guards(split(alg.body)[1],5),oldLitTail=guards(split(olg.body)[1],5);
 eq("actual-five-guards",tail.prefix,oldTail.prefix);eq("literal-five-guards",litTail.prefix,oldLitTail.prefix);
 eq("actual-same-j-whole-witness",strip(split(witness(tail.body))[0]),witness(oldTail.body));
 eq("actual-same-j-whole-literal-witness",strip(split(witness(litTail.body))[0]),witness(oldLitTail.body));
 eq("actual-new-literal-expansion",compact(expandAliases(split(witness(tail.body))[1],comp.source_and_literal_expansions)),compact(split(witness(litTail.body))[1]));
 for(const row of comp.exact_private_copies){const old=find(files[row.from],row.name),current=find(files[row.current],row.name);eq("private-copy:"+row.name,current.block,old.block);eq("private-copy-metadata:"+row.name,current.block,row.whole_block);}
 for(const row of comp.new_private_proofs){const current=find(g,row.name);eq("private-proof:"+row.name,current.body,row.complete_body);eq("private-proof-hash:"+row.name,H.fingerprint(current.block).sha256,row.sha256);}
 for(const row of comp.proof_bindings){const current=decl.find(d=>d.name===row.name);eq("public-proof:"+row.name,current.body,row.complete_proof);eq("public-proof-hash:"+row.name,H.fingerprint(current.body).sha256,row.sha256);}
 eq("five-reused-utilities",comp.exact_private_copies.length,5);eq("thirteen-new-private-proofs",comp.new_private_proofs.length,13);
 const rowDef=find(g,"FourteenSuccessorRows");eq("five-row-definition",rowDef.block,comp.new_definition.block);
 check("five-row-alternatives",(rowDef.body.match(/∨/g)||[]).length===4);
 check("base8-terminal-alternative",find(g,"same_eight_low111_high000_nine").header.includes("(i+2<W ∨ W=i+2)"));
 check("base8-terminal-head",find(g,"same_eight_low111_high000_nine").header.includes("(W=i+2 → P (i+1)=10)"));
 check("repeat14-terminal-retained",find(g,pairs[0][0]).header.includes("(W=(i+2)+2 → P ((i+2)+1)=10)"));
 check("reflected-zero-not-old-high100",find(g,"same_eight_low111_high000_nine").header.includes("(uh : carry U (L-(i+1))=0)"));
 check("same-ancestor-eleven-call",g.includes("same_matched_ancestor_phase_step\n    P U W i 8 hP room hGrowP hPU (by decide) matched"));
 check("internally-derived-P0",a.includes(comp.actual_same_head_derivation));
 for(const [label,s]of [["generic",g],["actual",a]]){
  check(label+":same-j-pair",s.includes("obtain ⟨j,witness⟩ := previous.2")&&s.includes("refine ⟨j,witness,?_⟩"));
  check(label+":future14-call",s.includes("L (j+1)\n    hQ hB nextRoomL hcQ hcB hcC hsmall qExitNine futurePorts.1"));
  check(label+":future-B-C-derived",s.includes("futurePorts.2.2.2.2.2 qExitNine"));
  check(label+":no-new-witness-choice",!/Classical\.choose|choose |let j\s*:=/.test(s));
 }
 const primary=files["reference/primary/NatBasic.lean.txt"];
 eq("primary-source-fingerprint",H.fingerprint(primary),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,dep.primary_runtime_source[k]])));
 check("installed-left-cancellation",primary.includes("protected theorem add_left_cancel {n m k : Nat} : n + m = n + k → m = k"));
 check("installed-right-cancellation",primary.includes("protected theorem add_right_cancel {n m k : Nat} (h : n + m = k + m) : n = k"));
 eq("source-only",scope.status,"SOURCE_ONLY_UNCOMPILED");eq("unchanged-guard-counts",scope.actual_guards,{leading:12,later:5});
 eq("new-caller-premises",scope.additional_actual_caller_premises,0);eq("native-runs",scope.native_runs,0);eq("old-suites",scope.old_data_suites_rerun,0);eq("enumerations",scope.finite_enumerations,0);
 eq("new-object",scope.new_object,null);eq("control-approval",scope.control_approval,false);eq("no-closure",scope.global_branch_closure,false);eq("no-invariant",scope.invariant_claim,false);
 eq("parent-source-only",dep.parent_status,"SOURCE_ONLY_UNCOMPILED");eq("terminal-preserved",scope.terminal_not_eliminated,true);
 check("history-preserved",J("SOURCE_PREPARATION_HISTORY.json").events.length===2);
 return {schema:1,status:records.every(x=>x.pass)?"PASS_BOUNDED_SOURCE_DATA_ONLY":"FAIL_BOUNDED_SOURCE_DATA_ONLY",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,records,native_runs:0,historical_suite_runs:0,finite_enumeration_runs:0};
}
