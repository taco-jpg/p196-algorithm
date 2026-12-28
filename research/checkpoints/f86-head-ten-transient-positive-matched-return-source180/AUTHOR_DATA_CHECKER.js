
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

function verifyHeadTenTransientPacket(files,H){
 const checks=[];const ok=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const scope=JSON.parse(files["SOURCE_SCOPE.json"]),types=JSON.parse(files["PUBLIC_TYPES.json"]),composition=JSON.parse(files["PROOF_COMPOSITION.json"]),deps=JSON.parse(files["DEPENDENCY_BINDINGS.json"]),history=JSON.parse(files["CONSTRUCTION_HISTORY.json"]);
 for(const [p,b]of Object.entries(scope.source_files))ok("current-source:"+p,eq(fp(files[p]),b));
 for(const [p,b]of Object.entries(deps.references))ok("complete-reference:"+p,eq(fp(files[p]),b));
 const g=files["draft/HeadTenTransientPositiveReturn.lean"],a=files["draft/SeventeenOneU26OneTransientPositiveReturn.lean"],ga=files["draft/HeadTenTransientPositiveReturnAudit.lean"],aa=files["draft/SeventeenOneU26OneTransientPositiveReturnAudit.lean"];
 const pg=files["reference/Parent/OneEightLow111LowerReturn.lean"],pa=files["reference/Parent/SeventeenOneU26OneLow111LowerReturn.lean"],pga=files["reference/Parent/OneEightLow111LowerReturnAudit.lean"],paa=files["reference/Parent/SeventeenOneU26OneLow111LowerReturnAudit.lean"];
 const gd=decls(g),ad=decls(a),pub=[...gd,...ad].filter(d=>!d.private&&d.kind==="theorem");
 ok("public-arities",eq(pub.map(d=>telescope(d.header).args.length),[10,10,11,31,50]));
 ok("exact-public-count",pub.length===5&&types.types.length===5);
 const forbiddenAlias=/\b(?:HeadTenTransient|HeadTenTransientStep|HeadTenPositiveExit|HeadTenPositiveFirstExit|LowerHeadTenReturn|Matched|LowerMismatch|UpperMismatch|AncestorPhase|FutureBoundary|OneEightLow111ExitPorts|OneEightLow111CompleteState|OneEightLow111Boundary|OneEightLow111NineStep|OneEightMatchedSwap|OneLow111AncestorRows|OneLow111Rows|NineBoundary|TripleNine|PhaseSwap)\b/;
 for(const t of types.types){const d=decls(files[t.source_file]).find(d=>d.name===t.name),l=decls(files[t.audit_file]).find(d=>d.name==="literal_"+t.name),st=telescope(d.header),lt=telescope(l.header);
 ok("complete-source-header:"+t.name,d.header===t.source_header);
 ok("complete-source-type:"+t.name,st.telescope===t.source_telescope&&st.result===t.source_result);
 ok("complete-source-proof:"+t.name,eq(fp(d.body),t.proof));
 ok("complete-literal-header:"+t.name,l.header===t.literal_header);
 ok("complete-literal-type:"+t.name,lt.telescope===t.literal_telescope&&lt.result===t.literal_result);
 ok("literal-arity:"+t.name,lt.args.length===t.arity);
 ok("fully-expanded-literal:"+t.name,!forbiddenAlias.test(l.header));
 ok("literal-direct-application:"+t.name,l.body.includes("."+t.name+" "+st.args.join(" ")));
 const ns=t.source_file.includes("Seventeen")?"P196.Research.SeventeenOneU26OneTransientPositiveReturn":"P196.Research.HeadTenTransientPositiveReturn";
 ok("source-query-pair:"+t.name,files[t.audit_file].includes("#check "+ns+"."+t.name)&&files[t.audit_file].includes("#print axioms "+ns+"."+t.name));
 ok("literal-query-pair:"+t.name,files[t.audit_file].includes("#check "+ns+"Literal.literal_"+t.name)&&files[t.audit_file].includes("#print axioms "+ns+"Literal.literal_"+t.name));
 }
 for(const tag of ["generic","actual"]){const c=composition[tag],d=decls(tag==="generic"?g:a).find(d=>d.name===c.name),p=decls(tag==="generic"?pg:pa).find(d=>d.name===c.parent),dt=telescope(d.header),pt=telescope(p.header);
 ok("exact-telescope:"+tag,dt.telescope===pt.telescope&&dt.telescope===c.telescope);
 ok("exact-caller-arguments:"+tag,eq(dt.args,pt.args)&&eq(dt.args,c.args));
 ok("exact-attachment-proof:"+tag,d.body.trim()===c.proof);
 let dr=dt.result,pr=pt.result;if(tag==="actual"){const x=leadingGuards(dr,12),y=leadingGuards(pr,12);ok("twelve-source-guards",x.prefix===y.prefix);dr=x.body;pr=y.body;}
 const parts=split(dr);ok("whole-source-parent:"+tag,strip(parts[0])===strip(pr));
 const l=decls(tag==="generic"?ga:aa).find(d=>d.name==="literal_"+c.name),pl=decls(tag==="generic"?pga:paa).find(d=>d.name==="literal_"+c.parent),lt=telescope(l.header),plt=telescope(pl.header);
 ok("exact-parent-literal-telescope:"+tag,lt.telescope===plt.telescope);
 let lr=lt.result,plr=plt.result;if(tag==="actual"){const x=leadingGuards(lr,12),y=leadingGuards(plr,12);ok("twelve-literal-guards",x.prefix===y.prefix);lr=x.body;plr=y.body;}
 ok("whole-expanded-parent:"+tag,strip(split(lr)[0])===strip(plr));
 const last=tag==="actual"?leadingGuards(strip(parts[1]),5):{prefix:"",body:strip(parts[1])},oldLast=tag==="actual"?leadingGuards(strip(split(pr)[1]),5):{prefix:"",body:strip(split(pr)[1])};
 ok("five-late-guards:"+tag,last.prefix===oldLast.prefix);
 const jw=strip(last.body).slice(4).trim(),oldJw=strip(oldLast.body).slice(4).trim();ok("same-j-quantifier:"+tag,strip(last.body).startsWith("∃ j,")&&strip(oldLast.body).startsWith("∃ j,"));
 ok("whole-same-j-witness:"+tag,strip(split(jw)[0])===strip(oldJw));
 const branch=leadingGuards(strip(split(jw)[1]),3),oldBranch=leadingGuards(strip(split(oldJw)[1]),3);ok("three-returned-guards:"+tag,branch.prefix===oldBranch.prefix);
 const e=strip(branch.body),pe=strip(oldBranch.body);ok("same-outer-exit:"+tag,e.startsWith("∃ exit,")&&pe.startsWith("∃ exit,"));
 const ebody=split(e.slice(7).trim());ok("whole-exit-parent:"+tag,strip(ebody[0])===strip(pe.slice(7).trim()));
 ok("zero-one-consequence-only:"+tag,strip(ebody[1])==="(U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1)");
 ok("same-witness-projections:"+tag,d.body.includes("obtain ⟨j,witness⟩ := previous.2")&&d.body.includes("obtain ⟨exit,exitData⟩ := witness.2 phaseB firstFourteen secondFourteen"));
 ok("exact-parent-port-projection:"+tag,d.body.includes("exitData.1.2.2.2.2.1 value"));
 ok("free-exit-not-captured:"+tag,l.header.includes("∃ finishIndex, (exit+1)≤finishIndex"));
 }
 const room=gd.find(d=>d.name==="room_after_nonhead"),parentRoom=decls(pg).find(d=>d.name==="room_after_nonhead");
 ok("room-exact-whole-reuse",room.block===parentRoom.block&&room.block===composition.exact_copied_room);
 ok("actual-head-exact-reuse",a.includes(composition.exact_copied_head)&&pa.includes(composition.exact_copied_head));
 const step=gd.find(d=>d.name==="same_head_ten_transient_step"),finite=gd.find(d=>d.name==="same_head_ten_transient_finite_positive_exit"),entry=gd.find(d=>d.name==="same_low111_zero_one_finite_positive_return");
 for(const name of composition.steps){ok("existing-public-step:"+name,decls(files["reference/Checked/ActualAncestorPhaseClosure.lean"]).some(d=>d.name===name&&!d.private));ok("current-exact-step-call:"+name,step.body.includes("ActualAncestorPhaseClosure."+name));}
 ok("checked-matched-base-zero-interface",step.body.includes("P U W i 0 hP room hGrowP hPU (by decide) matched"));
 ok("known-strong-recursion",finite.body.includes("induction fuel using Nat.strongRecOn with")&&finite.body.includes("| ind fuel ih =>")&&!g.includes("Nat.strong_induction_on"));
 ok("strict-width-derived",step.body.includes("room_after_nonhead P W i hP hi hP0"));
 ok("strict-decreasing-measure",finite.body.includes("W-(j+1)<fuel")&&finite.body.includes("ih (W-(j+1)) smaller (j+1) rfl room next"));
 ok("every-transient-state-retained",finite.body.includes("states s (by omega) upper"));
 ok("every-internal-edge-retained",finite.body.includes("steps s (by omega) upper"));
 ok("five-internal-edges",gd.find(d=>d.name==="HeadTenTransientStep").body.split(" ∨").length===5);
 ok("positive-base-required",gd.find(d=>d.name==="HeadTenPositiveExit").body.includes("1≤base ∧ base≤9"));
 ok("all-three-exit-equations",gd.find(d=>d.name==="HeadTenPositiveExit").body.includes("U (i+1)=base+10")&&gd.find(d=>d.name==="HeadTenPositiveExit").body.includes("U (i+1)=base)")&&gd.find(d=>d.name==="HeadTenPositiveExit").body.includes("U (i+1)+1=base"));
 ok("first-finite-return-width",gd.find(d=>d.name==="HeadTenPositiveFirstExit").body.includes("finishIndex+1<W"));
 ok("zero-one-existing-entry",entry.body.includes("zero_or_one_exit_is_transient")&&entry.body.includes("ports.2.2.1.1"));
 ok("definitions-complete",composition.definitions===["HeadTenTransient","HeadTenTransientStep","HeadTenPositiveExit","HeadTenPositiveFirstExit"].map(n=>gd.find(d=>d.name===n).block).join("\n\n"));
 ok("alpha-preimage-preserved",files["history/definitions_before_bound_alpha.lean.txt"].includes(history.before)&&composition.definitions.includes(history.after));
 ok("alpha-change-no-native",history.native_runs===0&&history.author_checks_before_change===0&&history.mathematical_statement_alpha_equivalent);
 ok("no-proof-shortcuts",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(g+a));
 ok("same-guard-scope",scope.guards.leading===12&&scope.guards.later===5&&scope.new_caller_premises===0);
 ok("source-only-pending",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.parent_native_pending&&scope.parent_peer_pending&&scope.native_runs===0);
 ok("current-parent",scope.parent.commit==="0b9f118514d5930984417a8272cfee66ec0df8da");
 ok("no-history-reset",scope.current_column_history==="1313.9144862089926"&&scope.separate_phase_b_history==="191.541972642"&&!scope.history_reset);
 ok("no-reruns",scope.supplier_replays===0&&scope.old_suite_runs===0&&scope.finite_enumerations===0);
 ok("no-future-frame-inference",scope.not_claimed.includes("No future Q boundary or U/T/R row orientation"));
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-head-ten-transient-current-data-v1",status:failures.length?"FAIL":"PASS",checks,total:checks.length,passed:checks.length-failures.length,failed:failures.length,native_runs:0,old_suite_runs:0,finite_enumerations:0};
}