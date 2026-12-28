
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
function leadingGuards(s,n){let depth=0,count=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="→"&&depth===0){count++;if(count===n)return{prefix:s.slice(0,i+1),body:s.slice(i+1).trim()};}}throw Error("guard count "+n);}
function extendExists(s,extra){s=stripSplit.strip(s);if(!/^∃ j,/.test(s))throw Error("expected exact j");return s+" ∧\n      ("+extra+")";}

function verifyLow111LowerReturnPacket(files,H){
 const checks=[];const ok=(id,pass,details={})=>checks.push({id,pass:!!pass,...details});
 const eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const scope=JSON.parse(files["SOURCE_SCOPE.json"]),types=JSON.parse(files["PUBLIC_TYPES.json"]),reuse=JSON.parse(files["EXACT_REUSE_RECORDS.json"]),deps=JSON.parse(files["DEPENDENCY_BINDINGS.json"]),hist=JSON.parse(files["CONSTRUCTION_HISTORY.json"]),w=JSON.parse(files["SAME_WITNESS_BINDINGS.json"]);
 for(const[p,b]of Object.entries(scope.source_files))ok("current-source:"+p,eq(fp(files[p]),b));
 for(const[p,b]of Object.entries(deps.reference_files))ok("whole-reference:"+p,eq(fp(files[p]),b));
 const g=files["draft/OneEightLow111LowerReturn.lean"],a=files["draft/SeventeenOneU26OneLow111LowerReturn.lean"];
 const ga=files["draft/OneEightLow111LowerReturnAudit.lean"],aa=files["draft/SeventeenOneU26OneLow111LowerReturnAudit.lean"];
 const pg=files["reference/Parent/OneEightLow111Corridor.lean"],pa=files["reference/Parent/SeventeenOneU26OneLow111Corridor.lean"];
 const pga=files["reference/Parent/OneEightLow111CorridorAudit.lean"],paa=files["reference/Parent/SeventeenOneU26OneLow111CorridorAudit.lean"];
 const gd=decls(g),ad=decls(a),gpub=gd.filter(d=>!d.private&&d.kind==="theorem"),apub=ad.filter(d=>!d.private&&d.kind==="theorem"),pub=[...gpub,...apub];
 ok("public-arities",eq(pub.map(d=>telescope(d.header).args.length),[10,11,31,50]));
 ok("public-count",pub.length===4&&types.types.length===4);
 for(const t of types.types){const s=decls(files[t.source_file]).find(d=>d.name===t.name),l=decls(files[t.audit_file]).find(d=>d.name==="literal_"+t.name);
 ok("source-header:"+t.name,s.header===t.complete_source_header);
 ok("source-telescope:"+t.name,telescope(s.header).telescope===t.complete_source_telescope);
 ok("source-result:"+t.name,telescope(s.header).result===t.complete_source_result);
 ok("source-body:"+t.name,eq(fp(s.body),t.source_proof_binding));
 ok("literal-header:"+t.name,l.header===t.complete_literal_header);
 ok("literal-telescope:"+t.name,telescope(l.header).telescope===t.complete_literal_telescope);
 ok("literal-result:"+t.name,telescope(l.header).result===t.complete_literal_result);
 ok("literal-arity:"+t.name,telescope(l.header).args.length===t.arity);
 ok("literal-no-unexpanded-research-predicates:"+t.name,!/\b(?:LowerHeadTenReturn|Matched|LowerMismatch|UpperMismatch|AncestorPhase|FutureBoundary|OneEightLow111ExitPorts|OneEightLow111CompleteState|OneEightLow111Boundary|OneEightLow111NineStep|OneEightMatchedSwap|OneLow111AncestorRows|OneLow111Rows|NineBoundary|TripleNine|PhaseSwap)\b/.test(l.header));
 ok("literal-direct-current-application:"+t.name,l.body.includes("."+t.name+" "+telescope(s.header).args.join(" ")));
 }
 for(const tag of ["generic","actual"]){const z=w[tag],current=decls(tag==="generic"?g:a).find(d=>d.name===z.child_name),parent=decls(tag==="generic"?pg:pa).find(d=>d.name===z.parent_name);
 const ct=telescope(current.header),pt=telescope(parent.header);
 ok("unchanged-caller-telescope:"+tag,ct.telescope===pt.telescope&&ct.telescope===z.exact_telescope);
 ok("unchanged-caller-arguments:"+tag,eq(ct.args,pt.args)&&eq(ct.args,z.args));
 ok("complete-current-proof:"+tag,current.body.trim()===z.proof);
 let cr=ct.result,pr=pt.result;if(tag==="actual"){const cg=leadingGuards(cr,12),pg=leadingGuards(pr,12);ok("actual-all-twelve-guards-exact",cg.prefix===pg.prefix);cr=cg.body;pr=pg.body;}
 const cs=split(cr);ok("whole-parent-conclusion:"+tag,strip(cs[0])===strip(pr));
 const cl=decls(tag==="generic"?ga:aa).find(d=>d.name==="literal_"+z.child_name),pl=decls(tag==="generic"?pga:paa).find(d=>d.name==="literal_"+z.parent_name);
 const clt=telescope(cl.header),plt=telescope(pl.header);ok("whole-parent-literal-telescope:"+tag,clt.telescope===plt.telescope);
 let clr=clt.result,plr=plt.result;if(tag==="actual"){const cg=leadingGuards(clr,12),pg=leadingGuards(plr,12);ok("actual-literal-twelve-guards-exact",cg.prefix===pg.prefix);clr=cg.body;plr=pg.body;}
 ok("whole-parent-expanded-literal-result:"+tag,strip(split(clr)[0])===strip(plr));
 const tail=tag==="actual"?leadingGuards(strip(cs[1]),5):{prefix:"",body:strip(cs[1])};
 const parentLast=split(pr)[1],ptail=tag==="actual"?leadingGuards(strip(parentLast),5):{prefix:"",body:strip(parentLast)};
 ok("later-five-guards-exact:"+tag,tail.prefix===ptail.prefix);
 ok("same-j-existential:"+tag,strip(tail.body).startsWith("∃ j,")&&strip(ptail.body).startsWith("∃ j,"));
 const jw=strip(tail.body).slice(4).trim(),pjw=strip(ptail.body).slice(4).trim();ok("whole-same-j-parent-witness:"+tag,strip(split(jw)[0])===strip(pjw));
 const extra=leadingGuards(strip(split(jw)[1]),3),oldExtra=leadingGuards(strip(split(pjw)[1]),3);
 ok("same-three-returned-branch-guards:"+tag,extra.prefix===oldExtra.prefix);
 const e=strip(extra.body),pe=strip(oldExtra.body);ok("same-exit-quantifier:"+tag,e.startsWith("∃ exit,")&&pe.startsWith("∃ exit,"));
 ok("whole-same-exit-ports:"+tag,strip(split(e.slice(7).trim())[0])===strip(pe.slice(7).trim()));
 ok("zero-consequence-only:"+tag,strip(split(e.slice(7).trim())[1])==="U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1)");
 ok("same-j-from-parent-proof:"+tag,current.body.includes("obtain ⟨j,witness⟩ := previous.2"));
 ok("same-exit-from-parent-proof:"+tag,current.body.includes("obtain ⟨exit,exitData⟩ := witness.2 phaseB firstFourteen secondFourteen"));
 ok("exact-existing-port-projection:"+tag,current.body.includes("exitData.2.2.2.2.1 zero"));
 }
 const cp=gd.find(d=>d.name==="room_after_nonhead"),op=decls(pg).find(d=>d.name===cp.name);
 ok("exact-room-helper-copy",cp.block===op.block&&cp.block===reuse.private_whole_copy.complete_block);
 ok("copy-binding",eq(fp(cp.block),reuse.private_whole_copy.binding));
 ok("actual-head-proof-copy",a.includes(reuse.actual_head_derivation.complete_block)&&pa.includes(reuse.actual_head_derivation.complete_block));
 ok("actual-head-proof-binding",eq(fp(reuse.actual_head_derivation.complete_block),reuse.actual_head_derivation.binding));
 const supplier=decls(files[reuse.checked_step.source]).find(d=>d.name===reuse.checked_step.name);
 ok("checked-one-step-interface-exact",supplier.header===reuse.checked_step.complete_header);
 const finite=gd.find(d=>d.name==="same_lower_head_ten_finite_matched_return");
 ok("new-finite-proof-uses-only-existing-step",finite.body.includes("ActualAncestorPhaseClosure.same_lower_ancestor_phase_step"));
 ok("known-recursor",finite.body.includes("induction fuel using Nat.strongRecOn with")&&finite.body.includes("| ind fuel ih =>"));
 ok("known-recursor-held-checked-source",files[reuse.recursor_reuse.source].includes("Nat.strongRecOn"));
 ok("no-bad-recursor",!g.includes("Nat.strong_induction_on"));
 ok("strict-descending-measure",finite.body.includes("W-(j+1)<fuel")&&finite.body.includes("ih (W-(j+1)) smaller (j+1) rfl room nextLower"));
 ok("terminal-head-obstruction-used",finite.body.includes("room_after_nonhead P W j hP inside hP0 nonhead"));
 const rd=gd.find(d=>d.name==="LowerHeadTenReturn");ok("strict-finite-return-definition",rd.body.includes("k<finish ∧ finish<W ∧ base≤8"));
 ok("exact-return-emission",rd.body.includes("Matched P W finish base ∧ U finish=base+10"));
 ok("all-intermediate-lower-nine-ports",rd.body.includes("LowerMismatch P W s ∧ (k<s → U s=9)"));
 const port=gd.find(d=>d.name==="same_low111_zero_exit_lower_return"),zh=gd.find(d=>d.name==="zero_exit_is_lower");
 ok("zero-to-lower-existing-row-projection",zh.body.includes("ports.2.2.1.2.2.1"));
 ok("zero-case-no-free-bit-elimination",zh.body.includes("zero.symm.trans one")&&zh.body.includes("zero.symm.trans four")&&zh.body.includes("zero.symm.trans nine"));
 ok("room-derived-existing-ports",port.body.includes("ports.2.2.1.1"));
 ok("zero-return-hypotheses-derived",port.body.includes("P U W (i+1) hP hGrowP hPU hP0 room"));
 for(const[s,base,ns]of[[ga,gpub,"P196.Research.OneEightLow111LowerReturn"],[aa,apub,"P196.Research.SeventeenOneU26OneLow111LowerReturn"]]){
 for(const d of base){ok("source-query:"+d.name,s.includes("#check "+ns+"."+d.name)&&s.includes("#print axioms "+ns+"."+d.name));ok("literal-query:"+d.name,s.includes("#check "+ns+"Literal.literal_"+d.name)&&s.includes("#print axioms "+ns+"Literal.literal_"+d.name));}}
 ok("no-proof-shortcut",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(g+a));
 ok("no-added-caller-premises",scope.new_caller_premises===0&&types.new_caller_premises===0);
 ok("pending-native-explicit",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.parent_native_pending&&scope.native_runs===0&&scope.new_object===null);
 ok("no-historical-rerun",scope.accepted_supplier_replays===0&&scope.old_suite_runs===0&&scope.finite_enumerations===0);
 ok("all-surviving-nonzero-exits-open",scope.surviving_states.includes("U=1/U=4 remain open"));
 ok("parent-identity",scope.parent.commit==="63f36f1f716dd51ed1d3395b5552f3e0d855c40b");
 const peer=JSON.parse(files["reference/Parent/ROOT_SOURCE_REVIEW.json"]);
 ok("parent-genuine-peer",peer.status==="PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING");
 ok("recorded-latest-failure",scope.latest_dependency_phase.current_column_seconds==="1313.9144862089926");
 ok("separate-phaseb-cost",scope.latest_dependency_phase.separate_phase_b_seconds==="191.541972642");
 ok("unpublished-audit-history-retained",eq(fp(files["history/first_draft/OneEightLow111LowerReturnAudit.lean"]),hist.before)&&eq(fp(files["history/first_current_data/OneEightLow111LowerReturnAudit.lean"]),hist.after));
 ok("unpublished-audit-change-only",hist.mathematical_sources_unchanged&&hist.actual_audit_unchanged&&hist.native_runs===0);

 const wc=JSON.parse(files["WHITESPACE_BOUNDARY_CORRECTION.json"]);
 for(const [path,b]of Object.entries(wc.before)){let oldText=files["history/first_current_data/"+path.slice(6)];ok("before-whitespace-pin:"+path,eq(fp(oldText),b));let forward=oldText;for(const e of wc.edits.filter(e=>e.file===path)){ok("unique-boundary:"+e.name,forward.split(e.before).length===2);forward=forward.replace(e.before,e.after);}ok("exact-whitespace-forward:"+path,forward===files[path]);ok("whitespace-current-pin:"+path,eq(fp(files[path]),wc.after[path]));const od=decls(oldText),nd=decls(files[path]);ok("whitespace-keeps-all-proofs:"+path,od.length===nd.length&&od.every((d,i)=>d.body===nd[i].body));}
 ok("only-six-single-space-corrections",wc.edits.length===6&&wc.edits.every(e=>e.before.length===e.after.length+1));
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-low111-lower-return-current-data-v1",status:failures.length?"FAIL":"PASS",checks,total:checks.length,passed:checks.length-failures.length,failed:failures.length,native_runs:0,old_suite_runs:0,finite_enumerations:0};
}