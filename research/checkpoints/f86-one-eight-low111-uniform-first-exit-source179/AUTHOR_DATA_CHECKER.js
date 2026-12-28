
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
const stripSplit={strip,split};
function leadingGuards(s,n){let depth=0,count=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="→"&&depth===0){count++;if(count===n)return{prefix:s.slice(0,i+1),body:s.slice(i+1).trim()};}}throw Error("guard count "+n);}
function extendExists(s,extra){s=stripSplit.strip(s);if(!/^∃ j,/.test(s))throw Error("expected exact j");return s+" ∧\n      ("+extra+")";}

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

function verifyLow111CorridorPacket(files,H){
 const checks=[],ok=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const J=p=>JSON.parse(files[p]),F=p=>H.fingerprint(files[p]),D=(p,n)=>decls(files[p]).find(x=>x.name===n),T=(p,n)=>telescope(D(p,n).header);
 const s=J("SOURCE_SCOPE.json"),pub=J("PUBLIC_TYPES.json"),c=J("SOURCE_COMPOSITION.json"),dep=J("CURRENT_DEPENDENCY_BINDINGS.json"),recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
 for(const p of recipe.ordered_texts)ok("whole:"+p,typeof files[p]==="string");
 ok("source-only",s.status==="SOURCE_ONLY_UNCOMPILED");
 ok("zero-native",s.native_compile===0&&s.official_replay===0&&s.literal_audit_execution===0);
 ok("zero-old-suites",s.old_source_or_DATA_suite_runs===0&&s.finite_state_enumeration_runs===0);
 ok("zero-new-caller-premises",s.additional_caller_premises===0&&pub.new_caller_premises===0);
 ok("no-global-closure",s.P196==="UNDECIDED"&&s.canonical_admission===false&&s.whole_branch_exclusion===false);
 ok("same-witnesses",s.same_A_P_U_V_W_L_and_selected_j===true);
 ok("all-exits-retained",eq(s.surviving_first_non_nine_values,[0,1,4])&&s.all_free_reflected_bits_preserved===true);
 ok("no-cost-reset",s.resource_history.new_native_charge_seconds==="0"&&s.resource_history.cost_reset===false);
 for(const[p,b]of Object.entries(s.source_files))ok("source-pin:"+p,eq(F(p),b));
 for(const[p,b]of Object.entries(dep.current_reference_files))ok("reference-pin:"+p,eq(F(p),b));
 const G="draft/OneEightLow111Corridor.lean",A="draft/SeventeenOneU26OneLow111Corridor.lean",GL="draft/OneEightLow111CorridorAudit.lean",AL="draft/SeventeenOneU26OneLow111CorridorAudit.lean";
 const all=[G,A].flatMap(p=>decls(files[p]).filter(d=>!d.private&&d.kind==="theorem").map(d=>telescope(d.header).args.length));
 ok("all-public-arities",eq(all,[24,31,31,31,50])&&pub.interfaces.length===5);
 for(const x of pub.interfaces){
  const d=D(x.source_file,x.name),l=D(x.audit_file,"literal_"+x.name);ok("exists:"+x.name,!!d&&!!l);if(!d||!l)continue;
  const t=telescope(d.header),lt=telescope(l.header);
  ok("source-header:"+x.name,d.header===x.complete_source_header);
  ok("source-type:"+x.name,t.telescope+":\n"+t.result===x.complete_source_type);
  ok("literal-header:"+x.name,l.header===x.complete_literal_header);
  ok("literal-type:"+x.name,lt.telescope+":\n"+lt.result===x.complete_literal_type);
  ok("argument-names:"+x.name,eq(t.args,x.arguments)&&eq(t.args,lt.args)&&t.args.length===x.arity);
  ok("source-declaration:"+x.name,eq(H.fingerprint(d.block),x.source_declaration));
  ok("literal-declaration:"+x.name,eq(H.fingerprint(l.block),x.literal_declaration));
  ok("literal-application:"+x.name,l.body.trim()===x.qualified_name+" "+t.args.join(" "));
  for(const q of ["#check "+x.qualified_name,"#check literal_"+x.name,"#print axioms "+x.qualified_name,"#print axioms literal_"+x.name])ok("query:"+q,files[x.audit_file].includes(q+"\n"));
 }
 for(const p of[G,A,GL,AL]){
  ok("balanced:"+p,balanced(files[p]));
  ok("no-forbidden-proof-term:"+p,!/\b(?:sorry|admit|axiom|unsafe|sorryAx|native_decide|implemented_by)\b/.test(files[p]));
  ok("no-bad-recursor:"+p,!files[p].includes("Nat.strong_induction_on"));
  ok("no-simproc-rw:"+p,!/\brw\s*\[[^\]]*Nat\.reduceMod/.test(files[p]));
 }
 const gp=T("reference/Parent/EightSeventeenFourteenInterior.lean","same_complete_phase_b_fourteen_interior"),ap=T("reference/Parent/SeventeenOneU26OneFourteenInterior.lean","same_u26_one_phase_b_fourteen_interior");
 const glp=T("reference/Parent/EightSeventeenFourteenInteriorAudit.lean","literal_same_complete_phase_b_fourteen_interior"),alp=T("reference/Parent/SeventeenOneU26OneFourteenInteriorAudit.lean","literal_same_u26_one_phase_b_fourteen_interior");
 const gn=T(G,"same_complete_phase_b_one_eight_first_exit"),an=T(A,"same_u26_one_phase_b_one_eight_first_exit"),gln=T(GL,"literal_same_complete_phase_b_one_eight_first_exit"),aln=T(AL,"literal_same_u26_one_phase_b_one_eight_first_exit");
 const ag=leadingGuards(ap.result,12),alg=leadingGuards(alp.result,12),ang=leadingGuards(an.result,12),alng=leadingGuards(aln.result,12);
 for(const[tag,n,p]of[["generic-source",gn,gp],["actual-source",an,ap],["generic-literal",gln,glp],["actual-literal",aln,alp]])ok("whole-parent-telescope:"+tag,n.telescope===p.telescope);
 ok("whole-generic-source-parent",split(gn.result)[0]==="("+gp.result+")");
 ok("whole-generic-literal-parent",split(gln.result)[0]==="("+glp.result+")");
 ok("twelve-source-guards",ang.prefix===ag.prefix);ok("twelve-literal-guards",alng.prefix===alg.prefix);
 ok("whole-actual-source-parent",split(ang.body)[0]==="("+ag.body+")");
 ok("whole-actual-literal-parent",split(alng.body)[0]==="("+alg.body+")");
 const anew=leadingGuards(strip(split(ang.body)[1]),5),alnew=leadingGuards(strip(split(alng.body)[1]),5),aold=leadingGuards(strip(split(ag.body)[1]),5),alold=leadingGuards(strip(split(alg.body)[1]),5);
 ok("five-source-guards",anew.prefix===aold.prefix);ok("five-literal-guards",alnew.prefix===alold.prefix);
 const eb=x=>{x=strip(x);if(!x.startsWith("∃ j,"))throw Error("SAME j selector");return x.slice(4).trim();};
 for(const[tag,n,p]of[["generic-source",split(gn.result)[1],split(gp.result)[1]],["generic-literal",split(gln.result)[1],split(glp.result)[1]],["actual-source",anew.body,aold.body],["actual-literal",alnew.body,alold.body]])ok("SAME-j-whole-body:"+tag,split(eb(n))[0]==="("+eb(p)+")");
 const pr=c.parent_preservation;
 ok("recorded-parent-source",pr.generic_source_result===gp.result&&pr.actual_source_after_twelve_guards===ag.body);
 ok("recorded-parent-literal",pr.generic_literal_result===glp.result&&pr.actual_literal_after_twelve_guards===alg.body);
 ok("original-guard-counts",s.leading_guards===12&&s.later_guards===5&&s.new_fixed_column_enumeration===false);
 for(const x of c.exact_prior_private_copies){const d=D(x.file,x.name),o=D(x.origin_file,x.name);ok("private-copy:"+x.file+":"+x.name,!!d&&!!o&&d.block===o.block&&d.block===x.whole_block&&eq(H.fingerprint(d.block),x.binding));}
 const cc=c.current_private_copy;ok("current-private-copy",D(cc.file,cc.name).block===D(cc.origin_file,cc.name).block&&D(cc.file,cc.name).block===cc.whole_block);
 for(const x of c.new_proofs){const d=D(x.file,x.name);ok("new-proof:"+x.file+":"+x.name,!!d&&d.header===x.header&&d.body===x.body&&eq(H.fingerprint(d.block),x.binding));}
 const templates={};for(const n of c.literal_expansion_order)templates[n]={args:c.definitions[n].args,body:c.definitions[n].body};
 for(const n of["same_one_low111_high000_next","same_one_eight_low111_complete_step","same_one_eight_low111_first_exit"]){
  const t=T(G,n),lt=T(GL,"literal_"+n);
  ok("expanded-telescope:"+n,expandAliases(t.telescope,templates)===lt.telescope);
  ok("expanded-result:"+n,expandAliases(t.result,templates)===lt.result);
 }
 for(const p of[GL,AL])for(const n of c.literal_expansion_order)ok("expanded:"+p+":"+n,!new RegExp("\\b"+n+"\\b").test(files[p]));
 const defs=decls(files[G]).filter(d=>d.kind==="def");ok("seven-state-definitions",defs.length===7);
 for(const d of defs)ok("definition:"+d.name,c.definitions[d.name].block===d.block);
 const core=files["reference/Checked/OneTenEightSeventeenNinePhase.lean"],first=D(G,"same_one_eight_low111_first_exit");
 ok("checked-recursor-held",core.includes("induction fuel using Nat.strongRecOn with")&&core.includes("| ind fuel ih =>"));
 ok("remaining-width-descent",first.body.includes("induction fuel using Nat.strongRecOn with")&&first.body.includes("W-(j+1)<fuel"));
 ok("same-next-state",first.body.includes("⟨nextBoundary,step.2.2.1,nextFuture⟩"));
 ok("q-reflected-carry-transport",first.body.includes("kept.2.trans")&&first.body.includes("using nineStep.2"));
 ok("same-future-arguments",first.body.includes("hcU hcT hcR hcQ hcB hcC hsmall state.2.1 state.1 state.2.2"));
 ok("zero-one-four-exits",files[G].includes("u=0 ∨ u=1 ∨ u=4"));
 ok("zero-family-free-bits",c.definitions.OneLow111Rows.body.includes("u=0 ∧ t=1+a ∧ r=3+2*a+b ∧ q=7+4*a+2*b+c"));
 ok("one-family-free-bits",c.definitions.OneLow111Rows.body.includes("u=1 ∧ a=0 ∧ t=3 ∧ r=7+b ∧ q=15+2*b+c"));
 ok("two-matched-phases",c.definitions.OneEightMatchedSwap.body.includes("Matched P W i 1 ∧ Matched P W (i+1) 8")&&c.definitions.OneEightMatchedSwap.body.includes("Matched P W i 8 ∧ Matched P W (i+1) 1"));
 const step=D(G,"same_one_eight_low111_complete_step");
 ok("width-derived",step.body.includes("EightSeventeenFourteenInterior.same_low111_width_extension"));
 ok("future-derived",telescope(step.header).args.length===31&&step.body.includes("future_nine_zero_next_low_support"));
 for(const[p,n]of[[G,"same_complete_phase_b_one_eight_first_exit"],[A,"same_u26_one_phase_b_one_eight_first_exit"]]){
  const b=D(p,n).body;
  ok("same-j-application:"+n,b.includes("obtain ⟨j,witness⟩ := previous.2")&&b.includes("refine ⟨j,witness,?_⟩"));
  ok("existing-terminal-exclusion:"+n,b.includes("have interior := witness.2 phaseB exitFourteen nextFourteen"));
  ok("future-at-j3:"+n,b.includes("have secondSupport := returnData.2")&&b.includes("have thirdSupport :=")&&b.includes("have entryFuture : FutureBoundary"));
  ok("ancestor-at-j3:"+n,b.includes("ancestorAfter")&&b.includes("have phaseAtTwo :=")&&b.includes("have phaseAtThree :="));
  ok("full-first-exit-call:"+n,b.includes("A P U V W L (j+3) hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0"));
 }
 const ab=D(A,"same_u26_one_phase_b_one_eight_first_exit").body;
 ok("head-derived-internally",!an.args.includes("hP0")&&ab.includes("folded_emission_overflow A V 0 hA.1 hGrowA")&&ab.includes("have hP0 : P 0=10 := by"));
 ok("generic-import",files[G].startsWith("import EightSeventeenFourteenInterior\n"));
 ok("actual-imports",files[A].startsWith("import SeventeenOneU26OneFourteenInterior\nimport OneEightLow111Corridor\n"));
 const rr=J("reference/Return/ROOT_SOURCE_REVIEW.json"),ir=J("reference/ParentPeer/ROOT_SOURCE_REVIEW.json"),rs=J("reference/Return/REVIEW_READBACK.json"),is=J("reference/ParentPeer/REVIEW_READBACK.json");
 ok("return-peer-current",rr.source.commit===dep.reviewed_return_source.candidate.commit);
 ok("interior-peer-current",ir.source.commit===dep.parent_source.candidate.commit);
 ok("return-peer-readback",eq(rs.files["ROOT_SOURCE_REVIEW.json"],F("reference/Return/ROOT_SOURCE_REVIEW.json")));
 ok("interior-peer-readback",eq(is.files["ROOT_SOURCE_REVIEW.json"],F("reference/ParentPeer/ROOT_SOURCE_REVIEW.json")));
 ok("return-peer-immutable",rs.candidate.commit===dep.root_peers.return_review.commit);
 ok("interior-peer-immutable",is.candidate.commit===dep.root_peers.interior_review.commit);
 ok("parent-author-readback",eq(F("reference/Parent/SOURCE_READBACK.json"),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,dep.parent_source.readback[k]]))));
 const cr=J("reference/Checked/Core_LEAN_VERIFICATION.json"),fr=J("reference/Checked/FullPhase_LEAN_VERIFICATION.json");
 ok("core-native-source",eq(cr.sources.source.binding,F("reference/Checked/OneTenEightSeventeenNinePhase.lean")));
 ok("full-phase-native-source",eq(fr.sources.generic_source.binding,F("reference/Checked/OneTenEightSeventeenFullPhase.lean")));
 ok("saved-core-three-pass",cr.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&cr.stages.length===3&&cr.stages.every(x=>x.returncode===0));
 ok("saved-full-six-pass",fr.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&fr.stages.length===6&&fr.stages.every(x=>x.returncode===0));
 ok("saved-stages-not-rerun",dep.old_suite_runs===0&&s.official_replay===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-one-eight-low111-current-data-v1",status:failed.length?"FAIL_CURRENT_STRUCTURAL_DATA":"PASS_CURRENT_STRUCTURAL_DATA_SOURCE_ONLY",checks,passed:checks.length-failed.length,failed:failed.length,total:checks.length,native_runs:0,historical_suite_runs:0,finite_enumeration_runs:0,proof_acceptance:false};
}
