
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

function verifyZeroNineFutureEntry(files,H){
 const checks=[];const check=(name,pass)=>checks.push({name,pass:pass===true});
 const J=p=>JSON.parse(files[p]),fp=s=>H.fingerprint(s),eq=(a,b)=>H.canon(a)===H.canon(b);
 const bound=(s,b)=>{const a=fp(s);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);};
 const scope=J("SOURCE_SCOPE.json"),parent=J("PARENT_FILE_BINDINGS.json");
 check("exact-immediate-parent",parent.candidate.commit==="f476ece6c180a35f08fb9cb623285194cfc9bebb"&&scope.parent.commit===parent.candidate.commit);
 check("exact-parent-readback",parent.readback.commit==="c4fc7aaca81922fd17c1aed98d7c42f14cc05b19"&&scope.parent_readback.commit===parent.readback.commit);
 check("complete-parent-count",parent.files.length===37);
 for(const b of parent.files)check("parent-whole:"+b.file,bound(files[b.file],b));
 const sourcePaths=["draft/OneEightLow111ZeroNineFutureEntry.lean","draft/SeventeenOneU26OneZeroNineFutureEntry.lean"];
 const auditPaths=["draft/OneEightLow111ZeroNineFutureEntryAudit.lean","draft/SeventeenOneU26OneZeroNineFutureEntryAudit.lean"];
 const G=decls(files[sourcePaths[0]]),A=decls(files[sourcePaths[1]]),GL=decls(files[auditPaths[0]]),AL=decls(files[auditPaths[1]]);
 const sd=[...G,...A].filter(x=>x.kind==="theorem"&&!x.private),ld=[...GL,...AL].filter(x=>x.kind==="theorem"&&!x.private);
 check("current-public-inventory",sd.length===5&&ld.length===5&&eq(sd.map(x=>telescope(x.header).args.length),[15,15,26,31,50]));
 check("current-private-and-definition-count",G.filter(x=>x.private).length===6&&G.filter(x=>x.kind==="def").length===3&&A.length===1);
 const current=J("PUBLIC_INTERFACES.json").interfaces;
 for(let i=0;i<5;i++){
   const d=sd[i],l=ld[i],t=telescope(d.header),lt=telescope(l.header),r=current[i];
   check("whole-public-interface:"+d.name,d.name===r.name&&l.name===r.literal_name&&eq(t.args,r.args)&&eq(t.args,lt.args)&&t.args.length===r.arity&&bound(d.header,r.source_header)&&bound(l.header,r.literal_header)&&bound(d.body.trim(),r.source_proof));
   check("literal-direct-application:"+d.name,compact(l.body).includes(d.name+" "+t.args.join(" ")));
   check("balanced-headers:"+d.name,balanced(d.header)&&balanced(l.header));
 }
 for(const p of [...sourcePaths,...auditPaths]){
   check("current-source-pin:"+p,bound(files[p],scope.source_files[p]));
   check("balanced-current-source:"+p,balanced(files[p]));
   check("no-proof-hole:"+p,!/^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|sorryAx|native_decide)\b/m.test(files[p]));
 }
 const copies=J("EXACT_HELPER_REUSES.json").copies;
 check("six-whole-copies",copies.length===6);
 for(const c of copies){
   const original=decls(files[c.origin]).find(x=>x.name===c.name),current=G.find(x=>x.name===c.name);
   check("whole-helper:"+c.name,!!original&&!!current&&current.block===original.block&&current.block===c.whole_block&&bound(current.block,c.binding));
 }
 const definitionBindings=J("LITERAL_DEFINITION_BINDINGS.json").definitions,templates={};
 for(const[name,b]of Object.entries(definitionBindings)){
   const d=decls(files[b.file]).find(x=>x.kind==="def"&&x.name===name),t=telescope(d.header);
   check("whole-definition:"+name,bound(d.block,b.whole_declaration)&&eq(t.args,b.args)&&d.body.trim()===b.body);
   templates[name]={args:t.args,body:d.body.trim()};
 }
 const expand=s=>{for(let i=0;i<Object.keys(templates).length+2;i++){const n=expandAliases(s,templates);if(n===s)return n;s=n;}throw Error("new literal expansion did not settle");};
 for(let i=0;i<3;i++){
   const a=telescope(sd[i].header),b=telescope(ld[i].header);
   check("new-literal-telescope:"+sd[i].name,compact(expand(a.telescope))===compact(b.telescope));
   check("new-literal-result:"+sd[i].name,compact(strip(expand(a.result)))===compact(strip(b.result)));
 }
 const oldPaths=["parent/draft/HeadTenTransientReflectedCarries.lean","parent/draft/SeventeenOneU26OneTransientReflectedCarries.lean","parent/draft/HeadTenTransientReflectedCarriesAudit.lean","parent/draft/SeventeenOneU26OneTransientReflectedCarriesAudit.lean"];
 const next=[sd[3],sd[4],ld[3],ld[4]],operations=J("SOURCE_COMPOSITION.json").operations;
 for(let i=0;i<4;i++){
   const op=operations[i],old=decls(files[oldPaths[i]]).find(x=>x.name===op.old_name),a=telescope(old.header),b=telescope(next[i].header);
   check("whole-parent-telescope:"+i,a.telescope===b.telescope&&eq(a.args,b.args)&&bound(a.telescope,op.old_telescope)&&bound(b.telescope,op.new_telescope));
   check("one-selected-tail:"+i,a.result.split(op.before).length===2&&b.result.split(op.after).length===2&&a.result.indexOf(op.before)===op.offset_characters);
   check("complete-parent-forward:"+i,a.result.replace(op.before,op.after)===b.result);
   check("complete-parent-inverse:"+i,b.result.replace(op.after,op.before)===a.result);
   check("old-reflected-tail-retained:"+i,strip(split(op.after)[0])===strip(op.before));
 }
 for(let i=0;i<2;i++)check("full-new-literal-tail:"+i,compact(expand(split(operations[i].after)[1]))===compact(split(operations[i+2].after)[1]));
 const qs=sd[0],join=sd[1],entry=sd[2],full=sd[3],actual=sd[4];
 check("q13-exact-two-step-conclusion",telescope(qs.header).result==="q (i+2)≠18");
 check("q13-existing-future-premises",telescope(qs.header).args.length===15&&qs.header.includes("(h13 : q (i+1)=13)")&&qs.header.includes("(hBl : carry (nextColumns q L) (i+1)=0)")&&qs.header.includes("(hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0)"));
 check("q13-no-finite-enumeration",!/\binterval_cases\b|\bfin_cases\b/.test(qs.body));
 check("q13-retained-B4-C-low0-mechanism",qs.body.includes("have b1 : B (i+1)=4")&&qs.body.includes("have cl2 : carry C (i+2)=0")&&qs.body.includes("have b2 : B (i+2)=13")&&qs.body.includes("have small := hsmall (i+2)"));
 check("q13-aliases-explicit",qs.body.includes("change carry C (L+1)=0 at hC0")&&qs.body.includes("change carry B (i+1)=0 at hBl")&&qs.body.includes("change carry C (i+1)=0 at hCl"));
 check("noncanonical-entry-kept",join.header.includes("nextColumns q L i=4+carry q (L-i)")&&join.header.includes("carry (nextColumns (nextColumns q L) (L+1)) i=1"));
 check("future-canonical-only-conditional",telescope(join.header).result.includes("(q (i+1)=9 →")&&telescope(join.header).result.includes("(9+carry q (L-i))%10"));
 check("future-reflected-bit-free",!telescope(join.header).telescope.includes("carry q (L-i)=0")&&!telescope(join.header).telescope.includes("carry q (L-i)=1"));
 check("future-smallD-excludes-C8",join.body.includes("have cNotEight : C i≠8")&&join.body.includes("have small := hsmall i")&&join.body.includes("have clNext : carry C (i+1)=1"));
 check("exact-existing-zero-row-call",compact(entry.body).includes("same_low111_zero_reflected_rows P U W L i hP hU hLW hGrowP hPU hP0 ports zero"));
 check("zero-row-three-cases-reused",entry.body.includes("rcases rows with ⟨_rFive,_qEleven,b0,c0⟩ |")&&entry.body.includes("⟨_rSix,q13,b1,c0⟩ | ⟨_rSix,q14,b1,c1⟩"));
 check("same-lower-next-ancestor-call",compact(entry.body).includes("same_lower_ancestor_phase_step P U W (i+1) hP (by omega) hGrowP hPU lower"));
 check("strict-room-derived-from-head",entry.body.includes("have afterRoom : i+3<W")&&compact(entry.body).includes("room_after_nonhead P W (i+2) hP room hP0"));
 check("Q11-R-high-contradiction",entry.body.includes("have rEighteen : R (i+2)=18")&&entry.body.includes("rw [c0,rEighteen] at rHigh"));
 check("Q13-future-contradiction",compact(entry.body).includes("same_nine_thirteen_next_not_eighteen q L i hQ hB (by omega) hcQ hcB hcC hsmall qi ql bl cl q13"));
 check("Q14-preserves-full-triple-carries",entry.body.includes("exact ⟨q14,rNine,qNine,tBack,rBack⟩")&&entry.body.includes("uBack,tBack,rBack,ql2,bTwo,bl2,cl2"));
 check("exact-noncanonical-B-formula",entry.body.includes("have bTwo : B (i+2)=4+carry q (L-(i+2))"));
 check("exact-same-future-progress-call",compact(entry.body).includes("same_nine_four_back_entry_next_ports q L (i+2) hQ hB (by omega) hcQ hcB hcC hsmall qNine ql2 bTwo bl2 cl2"));
 check("full-entry-result-retained",telescope(entry.header).result.includes("ZeroLowerNineFutureEntry P U W L (i+2) ∧ ZeroFutureProgress U L (i+2)"));
 for(const d of [full,actual]){
   check("same-existing-j-exit:"+d.name,d.body.includes("obtain ⟨j,prior,exits⟩ := previous.2")&&d.body.includes("obtain ⟨exit,data⟩ := exits phaseB firstFourteen secondFourteen"));
   check("whole-selected-data-preserved:"+d.name,d.body.includes("refine ⟨exit,data.1,data.2,?_⟩"));
   check("same-original-final-state:"+d.name,d.body.includes("have original := data.1.1.1")&&d.body.includes("(original.2.2.2.2.2.2.1 exit original.1 (Nat.le_refl exit)).1"));
   check("exact-entry-26-application:"+d.name,compact(d.body).includes("same_low111_zero_followed_by_nine_future_entry P U W L exit hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall original.2.2.2.2.1 finalState.2.2 zero nine"));
   check("same-ancestor-phase-successor:"+d.name,compact(d.body).includes("same_ancestor_phase_successor A P V (exit+1) hA (by omega) hGrowA hAP original.2.2.2.2.2.1"));
   check("guards-only-new-conclusion:"+d.name,d.body.includes("intro zero nine")&&!telescope(d.header).args.includes("zero")&&!telescope(d.header).args.includes("nine"));
 }
 const fullArgs=telescope(full.header).args,actualArgs=telescope(actual.header).args,early=["h28","h29","h31","hP31","h32","hQ32","h33","h35","hQ35","hQ36","hQ37","hQ40"];
 check("generic-complete-parent-application",compact(full.body).includes("same_complete_phase_b_transient_reflected_carries "+fullArgs.join(" ")));
 check("actual-complete-parent-application",compact(actual.body).includes("same_u26_one_phase_b_transient_reflected_carries "+actualArgs.concat(early).join(" ")));
 check("actual-twelve-guards",actual.body.includes("intro "+early.join(" ")));
 check("actual-five-guards",actual.body.includes("intro q4215 q4415 u4 q483 q4910"));
 check("actual-P0-internal",actual.body.includes("have hP0 : P 0=10 := by")&&actual.body.includes("folded_emission_overflow A V 0 hA.1 hGrowA")&&!actualArgs.includes("hP0"));
 check("all-ten-literal-queries",([...files[auditPaths[0]].matchAll(/#print axioms/g)].length+[...files[auditPaths[1]].matchAll(/#print axioms/g)].length)===10);
 check("original-guard-and-witness-scope",scope.new_caller_premises===0&&scope.guards.inherited_leading===12&&scope.guards.inherited_later===5&&eq(scope.guards.new_conclusion_guards,["U(exit+1)=0","U(exit+2)=9"])&&eq(scope.same_witnesses,["A","P","U","V","W","L","j","exit"]));
 check("source-only-no-native",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.new_object===null&&scope.control_approval===false&&scope.native_acceptance===false&&scope.P196==="UNDECIDED");
 return {schema:"p196-zero-nine-future-entry-current-data-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_runs:0,old_suite_runs:0,finite_enumerations:0};
}
