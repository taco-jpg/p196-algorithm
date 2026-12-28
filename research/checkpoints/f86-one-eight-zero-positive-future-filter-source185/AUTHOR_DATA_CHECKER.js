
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

function verifyPositiveReturnFutureFilter(files,H){
 const checks=[];const ck=(id,v)=>checks.push({id,pass:!!v});const eq=(a,b)=>H.canon(a)===H.canon(b),j=p=>JSON.parse(files[p]);
 const scope=j("SOURCE_SCOPE.json"),pub=j("PUBLIC_TYPES.json"),ops=j("SOURCE_COMPOSITION.json").operations,templates=j("LITERAL_EXPANSION_TEMPLATES.json");
 const paths=Object.keys(scope.source_files),sources=paths.map(p=>files[p]),declarations=sources.flatMap(decls);
 const ds=declarations.filter(d=>d.kind==="theorem"&&!d.private&&!d.name.startsWith("literal_")),as=declarations.filter(d=>d.name.startsWith("literal_"));
 function expand(s){for(let i=0;i<50;i++){const n=expandAliases(s,templates);if(n===s)return s;s=n;}throw Error("expansion");}
 for(const p of paths){
  ck("source-whole:"+p,eq(H.fingerprint(files[p]),scope.source_files[p]));
  ck("balanced:"+p,balanced(files[p]));
  ck("no-proof-escape:"+p,!/\b(?:sorry|admit|sorryAx|unsafe|native_decide|by_contra)\b/.test(files[p])&&!/^axiom\s/m.test(files[p]));
 }
 ck("five-public-types",ds.length===5&&pub.interfaces.length===5&&as.length===5);
 ck("public-arities",eq(ds.map(d=>telescope(d.header).args.length),[13,7,14,31,50]));
 for(const r of pub.interfaces){
  const d=ds.find(d=>d.name===r.name),a=as.find(d=>d.name==="literal_"+r.name);
  ck("complete-source-header:"+r.name,d?.header===r.complete_header);
  ck("complete-source-proof:"+r.name,d?.body===r.proof);
  ck("complete-source-binding:"+r.name,eq(H.fingerprint(d.block),r.source_binding));
  ck("complete-literal-header:"+r.name,a?.header===r.complete_literal_header);
  ck("complete-literal-proof:"+r.name,a?.body===r.audit_proof);
  ck("complete-literal-binding:"+r.name,eq(H.fingerprint(a.block),r.audit_binding));
  ck("literal-same-argument-order:"+r.name,eq(telescope(d.header).args,telescope(a.header).args));
  ck("direct-literal-call:"+r.name,a.body.includes("."+r.name+"\n    "+r.arguments.join(" ")));
  ck("literal-no-custom-alias:"+r.name,Object.keys(templates).every(k=>!new RegExp("\\b"+k+"\\b").test(a.header)));
  if([13,7,14].includes(r.arity))ck("complete-new-literal-expansion:"+r.name,expand(d.header.replace("theorem "+r.name,"theorem literal_"+r.name))===a.header);
 }
 const mapping={G:[paths[0],"parent/draft/OneEightLow111ZeroPositiveMatchedReturn.lean"],GL:[paths[1],"parent/draft/OneEightLow111ZeroPositiveMatchedReturnAudit.lean"],A:[paths[2],"parent/draft/SeventeenOneU26OneZeroPositiveMatchedReturn.lean"],AL:[paths[3],"parent/draft/SeventeenOneU26OneZeroPositiveMatchedReturnAudit.lean"]};
 ck("four-parent-operations",ops.length===4);
 for(const o of ops){
  const [now,old]=mapping[o.kind],a=decls(files[old]).find(d=>d.name===o.parent_declaration),b=decls(files[now]).find(d=>d.name===o.current_declaration);
  ck("actual-parent-header:"+o.kind,a.header===o.old_header);
  ck("actual-current-header:"+o.kind,b.header===o.current_header);
  ck("unique-forward:"+o.kind,a.header.split(o.before).length===2);
  ck("unique-inverse:"+o.kind,b.header.split(o.after).length===2);
  ck("whole-parent-inverse:"+o.kind,b.header.replace(o.after,o.before).replace(o.current_declaration,o.parent_declaration)===a.header);
  ck("parent-telescope:"+o.kind,telescope(a.header).telescope===telescope(b.header).telescope);
 }
 const cp=j("COPIED_PROOF_BINDINGS.json"),old=decls(files[cp.source_file]),current=decls(sources[0]);
 ck("four-checked-helper-copies",cp.copies.length===4);
 for(const c of cp.copies){
  ck("helper-origin:"+c.name,old.find(d=>d.name===c.name)?.block===c.complete_declaration);
  ck("helper-current:"+c.name,current.find(d=>d.name===c.name)?.block===c.complete_declaration);
 }
 for(const d of pub.definitions)ck("complete-definition:"+d.name,current.find(x=>x.name===d.name)?.block===d.complete_declaration);
 const formula=ds.find(d=>d.name==="same_canonical_current_future_exclusions"),refine=ds.find(d=>d.name==="same_positive_return_future_filter"),rows=ds.find(d=>d.name==="same_zero_rows_reflected_filter");
 ck("current-C-bit-only-bounded",formula.body.includes("have cl := row_bit C")&&!formula.header.includes("carry (nextColumns (nextColumns q L) (L+1)) k="));
 ck("actual-reflected-Q-bit",formula.body.includes("simpa only [hqh] using row_high q L k hq hi"));
 ck("no-finite-enumeration",!/\bFin\b|\bdecide\b|\binterval_cases\b/.test(sources[0]));
 ck("same-existing-finish-base",refine.body.includes("obtain ⟨finish,base,data⟩ := hReturn")&&refine.body.includes("have retained := data")&&refine.body.includes("refine ⟨finish,base,retained,?_⟩"));
 ck("derived-room",refine.body.includes("hQ hB (by omega) hcB hcC hsmall qback formula blow"));
 ck("three-direct-reflected-obstructions",rows.body.includes("exact notSeventeen q")&&rows.body.includes("exact notThree q")&&rows.body.includes("exact notEight q"));
 for(const name of ["same_complete_phase_b_zero_positive_future_filter","same_u26_one_phase_b_zero_positive_future_filter"]){
  const d=ds.find(x=>x.name===name);
  ck("same-selected-exit:"+name,d.body.includes("obtain ⟨exit,data⟩ := exits")&&d.body.includes("have selected := data.2.2 zero nine"));
  ck("whole-parent-forwarded:"+name,d.body.includes("refine ⟨previous.1,?_⟩")&&d.body.includes("refine ⟨exit,data.1,data.2,?_⟩"));
  ck("derived-fourteen-call:"+name,d.body.includes("A P U V W L exit hQ hB hLW hcB hcC hsmall selected"));
 }
 const a=ds.find(d=>d.name==="same_u26_one_phase_b_zero_positive_future_filter");
 ck("same-twelve-guards",a.body.includes("intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40"));
 ck("same-five-guards",a.body.includes("intro q4215 q4415 u4 q483 q4910"));
 ck("no-new-premise-or-guard",scope.new_caller_premises===0&&scope.guard_counts.new===0);
 const saved=j("parent/CURRENT_DELTA_REPORT.json");ck("saved-parent119-only",saved.passed===119&&saved.failed===0);
 const binding=j("PARENT_FILE_BINDINGS.json");ck("parent21",binding.files===21&&binding.rows.length===21);
 ck("source-only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.new_object===null&&scope.native_acceptance===false&&scope.control_approval===false);
 ck("zero-new-execution",scope.native_runs===0&&scope.official_replays===0&&scope.imported_audit_runs===0&&scope.old_suite_runs===0&&scope.finite_enumerations===0);
 ck("P196-open",scope.P196==="UNDECIDED");
 return {schema:"p196-positive-return-future-filter-current-data-v1",status:checks.every(x=>x.pass)?"PASS_CURRENT_SOURCE_DATA":"FAIL_CURRENT_SOURCE_DATA",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_runs:0,old_suite_runs:0,finite_enumerations:0};
}
