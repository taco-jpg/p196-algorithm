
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

function verifyIndependentFourReturn(files,H){
 const checks=[]; const check=(name,pass)=>checks.push({name,pass:pass===true});
 const J=p=>JSON.parse(files[p]), fp=s=>H.fingerprint(s);
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const bind=(s,b)=>{const a=fp(s);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);};
 const raw=J("RAW_CURRENT_GIT.json"),scope=J("SOURCE_SCOPE.json"),manifest=J("SOURCE_MANIFEST.json");
 const rows=raw.packet.tree.filter(x=>x.type==="blob");
 check("actual-candidate-commit",raw.commit.sha==="be879a4d62e1b4dc4b6852dc64a1689bd9877966");
 check("actual-candidate-tree",raw.commit.tree.sha==="a2b228b7aa98fbba9310d51317598aec00037fc5");
 check("actual-sole-parent",raw.commit.parents.length===1&&raw.commit.parents[0].sha==="8dcd158edb45636b217f6f210f4c1c86418d042e");
 check("complete-current-leaves",rows.length===42&&!raw.packet.truncated);
 for(const row of rows)check("whole-current:"+row.path,typeof files[row.path]==="string"&&fp(files[row.path]).bytes===row.size&&fp(files[row.path]).git_blob_sha1===row.sha&&row.mode==="100644");
 const built=H.buildGitTree(rows.map(r=>({path:r.path,...fp(files[r.path])})),H);
 check("actual-complete-packet-tree",built.sha===raw.packet.sha&&built.sha==="26ba9a869e5ae8ba1755dd105ea80722ce7b4688");
 for(const key of ["root","research","checkpoints","side_root","side_research","side_checkpoints","side_packet"])
   check("actual-tree-hash:"+key,H.hashEntries(raw[key].tree,H)===raw[key].sha&&!raw[key].truncated);
 const child=(tree,path,sha)=>tree.tree.some(x=>x.path===path&&x.type==="tree"&&x.sha===sha);
 check("current-path-spine",raw.root.sha===raw.commit.tree.sha&&child(raw.root,"research",raw.research.sha)&&child(raw.research,"checkpoints",raw.checkpoints.sha)&&child(raw.checkpoints,"f86-one-eight-low111-four-complete-return-source182",raw.packet.sha));
 check("sidecar-actual-commit",raw.side_commit.sha==="9d0d9d797f8b9a27aafcb53e26d0a85f0d77d7cb"&&raw.side_commit.parents.length===1&&raw.side_commit.parents[0].sha===raw.commit.sha);
 check("sidecar-path-spine",raw.side_root.sha===raw.side_commit.tree.sha&&child(raw.side_root,"research",raw.side_research.sha)&&child(raw.side_research,"checkpoints",raw.side_checkpoints.sha)&&child(raw.side_checkpoints,"f86-one-eight-low111-four-complete-return-source182-readback",raw.side_packet.sha));
 const sideRow=raw.side_packet.tree.find(r=>r.path==="SOURCE_READBACK.json"),sideBody=files["reference/CurrentReadback/SOURCE_READBACK.json"];
 check("whole-current-author-readback",fp(sideBody).bytes===51459&&fp(sideBody).sha256==="26a17f5323017820cc5b901aa242c3be85a50ef09e19ef9711e7533d4fbb5e90"&&fp(sideBody).git_blob_sha1===sideRow.sha);
 const rb=JSON.parse(sideBody);check("author-readback-current-candidate",rb.candidate.commit===raw.commit.sha&&rb.candidate.tree===raw.commit.tree.sha&&rb.candidate.packet_tree===raw.packet.sha&&rb.actual_leaf_count===42);
 check("manifest-complete-nonself",manifest.files.length===41&&manifest.manifest_excludes_itself===true);
 for(const b of manifest.files)check("manifest:"+b.file,bind(files[b.file],b));
 const reuse=J("REUSED_AUTHORITY_BINDINGS.json");
 for(const [path,b]of Object.entries(reuse.bindings))check("exact-held-authority:"+path,bind(files[path],b));
 check("authorship-disclosure",reuse.parent_author==="/root/audit_existing"&&reuse.current_U4_proof_author==="Root468"&&reuse.current_assembler==="/root/cap_continuation");
 const parentPeer=J("reference/Parent/ROOT_SOURCE_REVIEW.json"),supplierPeer=J("reference/Generalized/INDEPENDENT_SOURCE_REVIEW.json");
 check("parent-genuine-review-source-only",parentPeer.status==="PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING"&&parentPeer.reviewer===468&&parentPeer.native_runs===0&&parentPeer.new_caller_premises===0);
 check("generalized-current-peer-source-only",supplierPeer.status==="PASS_INDEPENDENT_SOURCE_ONLY_CURRENT_NATIVE_PENDING"&&supplierPeer.native_runs===0&&supplierPeer.native_acceptance===false);
 const sourcePaths=["draft/OneEightLow111FourReturn.lean","draft/SeventeenOneU26OneLow111FourReturn.lean"];
 const auditPaths=["draft/OneEightLow111FourReturnAudit.lean","draft/SeventeenOneU26OneLow111FourReturnAudit.lean"];
 const G=decls(files[sourcePaths[0]]),A=decls(files[sourcePaths[1]]),GL=decls(files[auditPaths[0]]),AL=decls(files[auditPaths[1]]);
 const sourceTheorems=[...G,...A].filter(d=>d.kind==="theorem"),literalTheorems=[...GL,...AL].filter(d=>d.kind==="theorem");
 check("new-declaration-inventory",G.length===5&&G.filter(d=>d.kind==="def").length===2&&A.length===1&&sourceTheorems.length===4&&sourceTheorems.every(d=>!d.private));
 check("literal-declaration-inventory",GL.length===3&&AL.length===1&&literalTheorems.length===4);
 const expectedArities=[18,32,31,50],rootDraft=J("reference/Root/ROOT_PROOF_DRAFTS.json"),interfaces=J("PUBLIC_INTERFACES.json");
 for(let i=0;i<4;i++){
   const d=sourceTheorems[i],l=literalTheorems[i],t=telescope(d.header),lt=telescope(l.header);
   check("source-arity:"+d.name,t.args.length===expectedArities[i]);
   check("literal-arity:"+d.name,lt.args.length===expectedArities[i]&&eq(t.args,lt.args));
   check("whole-Root-proof:"+d.name,d.body.trim()===rootDraft.proofs[d.name].trim());
   const recorded=interfaces.source.find(x=>x.name===d.name);
   check("current-source-interface:"+d.name,eq(t.args,recorded.args)&&bind(t.telescope,recorded.telescope_binding)&&bind(t.result,recorded.whole_type_binding)&&bind(d.body.trim(),recorded.proof_binding));
   check("balanced-current-header:"+d.name,balanced(d.header)&&balanced(l.header));
   check("literal-direct-application:"+d.name,l.body.includes(d.name)&&!/\b(sorry|admit|axiom|unsafe)\b/.test(l.body));
 }
 for(const p of [...sourcePaths,...auditPaths]){
   check("source-scope-pin:"+p,bind(files[p],scope.source_files[p]));
   check("no-forbidden-proof-introduction:"+p,!/^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide|sorryAx)\b/m.test(files[p]));
 }
 const templatePaths=["reference/Checked/ActualAncestorPhaseClosure.lean","reference/Checked/NineMatchedAncestorPorts.lean","reference/Checked/OneTenEightSeventeenNinePhase.lean","reference/Checked/OneTenEightSeventeenFullPhase.lean","reference/Parent/OneEightLow111Corridor.lean",sourcePaths[0]];
 const templateNames=["LowerMismatch","UpperMismatch","AncestorPhase","Matched","CarryTransfer","SevenPorts","TwoPorts","NineBoundary","TripleNine","PhaseSwap","FutureBoundary","OneLow111Rows","OneLow111AncestorRows","OneEightLow111Boundary","OneEightMatchedSwap","OneEightLow111CompleteState","OneEightLow111ExitPorts","OneEightLow111NineStep","FourBoundaryReturn","FourCompleteReturn"];
 const templates={};
 for(const p of templatePaths)for(const d of decls(files[p]))if(d.kind==="def"&&templateNames.includes(d.name)){
   const t=telescope(d.header);templates[d.name]={args:t.args,body:d.body.trim()};
 }
 for(const name of templateNames)check("whole-predicate-definition:"+name,!!templates[name]);
 const expand=s=>{for(let i=0;i<templateNames.length+2;i++){const n=expandAliases(s,templates);if(n===s)return n;s=n;}throw Error("bounded literal expansion did not settle");};
 for(let i=0;i<2;i++){
   const t=telescope(sourceTheorems[i].header),lt=telescope(literalTheorems[i].header);
   check("new-full-literal-telescope:"+sourceTheorems[i].name,compact(expand(t.telescope))===compact(lt.telescope));
   check("new-full-literal-conclusion:"+sourceTheorems[i].name,compact(strip(expand(t.result)))===compact(strip(lt.result)));
 }
 const parentPaths=["reference/Parent/OneEightLow111Corridor.lean","reference/Parent/SeventeenOneU26OneLow111Corridor.lean","reference/Parent/OneEightLow111CorridorAudit.lean","reference/Parent/SeventeenOneU26OneLow111CorridorAudit.lean"];
 const operations=J("SELECTED_EXIT_STRENGTHENING.json").operations;
 const currentDecls=[sourceTheorems[2],sourceTheorems[3],literalTheorems[2],literalTheorems[3]];
 for(let i=0;i<4;i++){
   const op=operations[i],old=decls(files[parentPaths[i]]).find(d=>d.name===op.name);
   const ot=telescope(old.header),nt=telescope(currentDecls[i].header);
   check("whole-parent-telescope:"+op.name,ot.telescope===nt.telescope&&eq(ot.args,nt.args));
   check("single-selected-exit-span:"+op.name,ot.result.split(op.before).length===2&&nt.result.split(op.after).length===2&&ot.result.indexOf(op.before)===op.offset_characters);
   check("whole-selected-type-forward:"+op.name,ot.result.replace(op.before,op.after)===nt.result);
   check("whole-selected-type-inverse:"+op.name,nt.result.replace(op.after,op.before)===ot.result);
   check("selected-data-retained:"+op.name,strip(split(op.after)[0])===strip(op.before));
 }
 for(let i=0;i<2;i++)check("complete-new-literal-tail:"+i,compact(expand(split(operations[i].after)[1]))===compact(split(operations[i+2].after)[1]));
 const core=decls(files["reference/Generalized/ThreeTwelveCarryBalanceReturn.lean"]).find(d=>d.name==="same_three_twelve_low011_high000_return");
 const coreType=telescope(core.header),shifted=coreType.result.replace(/\bi\b/g,"(i+1)");
 check("generalized-exact-24-telescope",coreType.args.length===24&&!coreType.args.includes("hPl")&&!coreType.telescope.includes("carry P i = 0"));
 const boundaryDef=templates.FourBoundaryReturn.body,bparts=split(boundaryDef),coreField=split(bparts[1])[0];
 check("entire-generalized-conclusion-retained",strip(coreField)===strip(shifted));
 check("both-predecessor-values-retained",sourceTheorems[0].body.includes("P (i+1)=3 ∨ P (i+1)=12")&&shifted.includes("=1 ∧")&&shifted.includes("=10 ∧"));
 check("exact-24-call",sourceTheorems[0].body.includes("P U W L (i+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR\n    room pValues lowU lowT lowR a0 b0 c0"));
 check("strict-next-room-retained",shifted.startsWith("(i+1)+2<W"));
 check("same-predecessor-matched-base1",boundaryDef.includes("Matched P W (i+2) 1")&&boundaryDef.includes("NineBoundary P U W L (i+2)"));
 const future=decls(files["reference/Checked/NineZeroLowFutureTransition.lean"]).find(d=>d.name==="future_nine_zero_next_low_support");
 const ancestor=decls(files["reference/Checked/ActualAncestorPhaseClosure.lean"]).find(d=>d.name==="same_ancestor_phase_successor");
 check("checked-future-interface-14",telescope(future.header).args.length===14);
 check("checked-ancestor-interface-9",telescope(ancestor.header).args.length===9);
 const completeBody=sourceTheorems[1].body;
 check("exactly-two-future-step-calls",(completeBody.match(/future_nine_zero_next_low_support/g)||[]).length===2);
 check("same-q-two-successive-indices",completeBody.includes("q L i hQ hB")&&completeBody.includes("q L (i+1) hQ hB"));
 check("second-future-premises-from-first",completeBody.includes("hcQ hcB hcC hsmall q1 first.1\n    firstNine.2.2.1 firstNine.2.2.2.1"));
 check("same-ancestor-successor-index",completeBody.includes("A P V (i+1) hA (by omega) hGrowA hAP hPhase"));
 check("reflected-Q-composition-direction",completeBody.includes("secondNine.2.1.trans firstNine.2.1"));
 check("complete-return-carry-endpoints",templates.FourCompleteReturn.body.includes("(L-(i+3))")&&templates.FourCompleteReturn.body.includes("(L-(i+1))"));
 for(const d of sourceTheorems.slice(2)){
   check("same-existing-witness:"+d.name,d.body.includes("obtain ⟨j,prior,exits⟩ := previous.2")&&d.body.includes("obtain ⟨exit,data⟩ := exits phaseB exitFourteen nextFourteen")&&d.body.includes("refine ⟨exit,data,?_⟩"));
   check("same-final-state-projection:"+d.name,d.body.includes("data.2.2.2.2.2.2.1")&&d.body.includes("(states exit data.1 (Nat.le_refl exit)).1"));
   check("current-exit-ports-and-future:"+d.name,d.body.includes("data.2.2.2.2.2.1 finalState.2.2 data.2.2.2.2.1 hFour"));
 }
 check("actual-head10-derived-internally",sourceTheorems[3].body.includes("have hP0 : P 0=10 := by")&&sourceTheorems[3].body.includes("folded_emission_overflow A V 0 hA.1 hGrowA"));
 check("actual-twelve-guards",sourceTheorems[3].body.includes("intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40"));
 check("actual-five-later-guards",sourceTheorems[3].body.includes("intro q4215 q4415 u4 q483 q4910"));
 check("all-scope-guards-retained",scope.guards.leading===12&&scope.guards.later===5&&scope.new_caller_premises===0&&eq(scope.old_exit_alternatives_retained,[0,1,4]));
 const report=J("AUTHOR_DATA_REPORT.json"),first=J("history/INITIAL_AUTHOR_DATA_REPORT.json"),correction=J("history/PEER_STATUS_SELECTOR_CORRECTION.json");
 check("saved-author-counts",report.passed===175&&report.failed===0&&report.checks.length===175&&report.checks.every(x=>x.pass===true));
 check("initial-author-failure-preserved",first.passed===174&&first.failed===1&&first.checks.filter(x=>!x.pass).length===1);
 const changed=report.checks.map((x,i)=>({i,x,old:first.checks[i]})).filter(x=>!eq(x.x,x.old));
 check("only-one-author-record-corrected",changed.length===1&&changed[0].x.name==="generalized-genuine-source-peer"&&changed[0].old.pass===false&&changed[0].x.pass===true);
 check("whole-author-checker-inverse",files["AUTHOR_DATA_CHECKER.js"].split(correction.after).length===2&&files["AUTHOR_DATA_CHECKER.js"].replace(correction.after,correction.before)===files["history/INITIAL_AUTHOR_DATA_CHECKER.js"]);
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");check("author-recipe-frozen",recipe.inputs.length===32&&recipe.expected_checks===175&&recipe.expected_failures===0);
 for(const b of recipe.inputs)check("saved-author-input:"+b.file,bind(files[b.file],b));
 check("source-only-boundary",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.new_object===null&&scope.control_approval===false&&scope.component_admission===false&&scope.P196==="UNDECIDED");
 return {schema:"p196-independent-four-return-current-data-v1",status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_SOURCE_DATA":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author_checker_runs:0,old_suite_runs:0,native_runs:0};
}
