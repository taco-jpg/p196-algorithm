
function decls(s) {
  const starts=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)/gm)];
  return starts.map(m=>{
    let i=m.index+m[0].length,depth=0,assignment=-1;
    for(;i<s.length-1;i++){
      const c=s[i];
      if("([{".includes(c))depth++;
      else if(")]}".includes(c))depth--;
      if(depth===0&&s.slice(i,i+2)===":="){assignment=i;break;}
    }
    if(assignment<0)throw Error("No top-level declaration assignment: "+m[3]);
    const after=s.slice(assignment+2),rel=after.search(/\n(?:(?:private )?(?:theorem|def) |#print|#check|end )/);
    const end=rel<0?s.length:assignment+2+rel;
    return {name:m[3],kind:m[2],private:!!m[1],header:s.slice(m.index,assignment).trimEnd(),body:s.slice(assignment+2,end).trimEnd(),block:s.slice(m.index,end).trimEnd()};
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


function leanTypeAST(s) {
 const tokens=s.match(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-])/g)||[];
 const rest=s.replace(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-]|\s)/g,"");
 if(rest)throw Error("Unsupported type text "+rest.slice(0,50));
 const prec={"→":20,"↔":20,"∨":30,"∧":35,"=":40,"≠":40,"<":40,"≤":40,">":40,"≥":40,"+":65,"-":65,"*":70,"/":70,"%":70};
 const right=new Set(["→","↔","∨","∧"]);let at=0;
 const atomStart=t=>!!t&&(t==="("||t==="∀"||t==="∃"||t==="¬"||/^[A-Za-z_0-9]/.test(t));
 function atom(){
  const t=tokens[at++];
  if(t==="("){const x=expr(0);if(tokens[at++]!==")")throw Error("Missing )");return x;}
  if(t==="∀"||t==="∃"){const bind=[];while(at<tokens.length&&tokens[at]!==",")bind.push(tokens[at++]);if(tokens[at++]!==",")throw Error("Missing quantifier comma");return {op:t,bind,body:expr(0)};}
  if(t==="¬")return {op:"¬",arg:expr(80)};
  if(t&&/^[A-Za-z_0-9]/.test(t))return {atom:t};
  throw Error("Unexpected atom "+t);
 }
 function expr(min){
  let left=atom();
  while(at<tokens.length){
   const t=tokens[at];
   if(atomStart(t)&&100>=min){const value=expr(101);left=left.op==="app"?{op:"app",head:left.head,args:[...left.args,value]}:{op:"app",head:left,args:[value]};continue;}
   const p=prec[t];if(p===undefined||p<min)break;at++;const r=expr(p+(right.has(t)?0:1));left={op:t,left,right:r};
  }
  return left;
 }
 const ast=expr(0);if(at!==tokens.length)throw Error("Unconsumed token "+tokens[at]+" at "+at);return ast;
}

function selectedExitSpan(header) {
 const matches=[...header.matchAll(/∃ exit,\s*/g)];
 if(!matches.length)throw Error("Selected exit binder absent");
 const m=matches.at(-1),start=m.index+m[0].length;
 let depth=0;
 for(let i=0;i<start;i++){if("([{".includes(header[i]))depth++;else if(")]}".includes(header[i]))depth--;}
 const scope=depth;let end=header.length;
 for(let i=start;i<header.length;i++){
   if("([{".includes(header[i]))depth++;
   else if(")]}".includes(header[i])){
     if(depth===scope){end=i;break;}
     depth--;
   }
 }
 return {binder_start:m.index,start,end,body:header.slice(start,end)};
}
function appendSelectedExit(header,guard) {
 const span=selectedExitSpan(header);
 const replacement="("+span.body+") ∧\n          ("+guard+")";
 return {header:header.slice(0,span.start)+replacement+header.slice(span.end),span,replacement};
}

function verifyUpperCanonicalFilterSource(files,H){
 const r=[],ck=(name,pass)=>r.push({name,pass:!!pass}),j=p=>JSON.parse(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b);
 const recipe=j("AUTHOR_DATA_INPUT_RECIPE.json");
 for(const x of recipe.ordered_inputs)ck("whole:"+x.file,typeof files[x.file]==="string"&&eq(H.fingerprint(files[x.file]),x.fingerprint));
 const gs="draft/OneEightLow111UpperCanonicalFilter.lean",ga="draft/OneEightLow111UpperCanonicalFilterAudit.lean",as="draft/SeventeenOneU26OneUpperCanonicalFilter.lean",aa="draft/SeventeenOneU26OneUpperCanonicalFilterAudit.lean";
 const names=[gs,ga,as,aa],ds=Object.fromEntries(names.map(p=>[p,decls(files[p])])),types=j("PUBLIC_TYPES.json"),templates=j("LITERAL_DEFINITION_TEMPLATES.json");
 const expand=s=>{for(let n=0;n<16;n++){const t=expandAliases(s,templates);if(t===s)return s;s=t;}throw Error("Unstable alias expansion");};
 for(const p of names){ck("balanced:"+p,balanced(files[p]));ck("no-forbidden:"+p,!/\b(?:sorry|admit|axiom|by_contra|native_decide)\b/.test(files[p]));ck("namespace-end:"+p,/\nend P196\.Research\.[A-Za-z0-9]+\n$/.test(files[p]));}
 ck("generic-import",eq([...files[gs].matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111UpperFourCanonicalReturn"]));
 ck("actual-imports",eq([...files[as].matchAll(/^import (.+)$/gm)].map(x=>x[1]),["SeventeenOneU26OneUpperFourCanonicalReturn","OneEightLow111UpperCanonicalFilter"]));
 ck("five-exact-arities",eq(types.map(t=>t.arity),[20,15,16,31,50]));
 for(const t of types){
  const d=ds[t.file].find(x=>x.name===t.name),a=ds[t.audit_file].find(x=>x.name==="literal_"+t.name);
  ck("source-header:"+t.name,d.header===t.complete_header);ck("source-proof:"+t.name,d.body===t.complete_proof);
  ck("literal-header:"+t.name,a.header===t.complete_literal_header);ck("literal-proof:"+t.name,a.body===t.complete_literal_proof);
  ck("arguments:"+t.name,eq(telescope(d.header).args,t.arguments)&&t.arguments.length===t.arity);
  ck("literal-arguments:"+t.name,eq(telescope(a.header).args,t.arguments));
  ck("literal-no-alias:"+t.name,!Object.keys(templates).some(n=>new RegExp("\\b"+n+"\\b").test(a.header)));
  ck("query-pair:"+t.name,files[t.audit_file].includes("#check literal_"+t.name+"\n#print axioms literal_"+t.name));
  if(t.arity<31)ck("literal-expansion:"+t.name,expand(d.header).replace("theorem "+t.name,"theorem literal_"+t.name)===a.header);
 }
 for(const p of [gs,as])ck("zero-source-queries:"+p,!/^#(?:check|print axioms)/m.test(files[p]));
 const inv=j("WHOLE_PARENT_INVERSES.json").operations,prior=j("reference/Parent_PUBLIC_TYPES.json");
 ck("four-full-inverses",inv.length===4);
 for(const x of inv){
  const t=types.find(t=>t.arity===x.arity),o=prior.find(t=>t.arity===x.arity),h=x.literal?t.complete_literal_header:t.complete_header,old=x.literal?o.complete_literal_header:o.complete_header,k=x.which+":"+x.literal;
  ck("current-header:"+k,h===x.current_complete_header);ck("prior-header:"+k,old===x.retained_complete_header);
  ck("unique-span:"+k,h.split(x.new_selected_body).length===2);
  ck("whole-inverse:"+k,h.replace(x.new_selected_body,x.retained_selected_body).replace(x.current_name,x.old_name)===old);
  ck("same-telescope:"+k,telescope(h).telescope===telescope(old).telescope);
  if(!x.literal){const ast=leanTypeAST(selectedExitSpan(h).body);ck("whole-same-exit:"+k,ast.op==="∧"&&eq(ast.left,leanTypeAST(x.retained_selected_body)));ck("same-data-tuple:"+k,t.complete_proof.includes("refine ⟨exit,data,?_⟩")&&t.complete_proof.includes("(data.2.2 zero nine)"));}
 }
 const reuse=j("EXACT_REUSE.json"),parent=decls(files["reference/Parent_Generic.lean"]);
 for(const x of reuse.private_declarations){ck("exact-private:"+x.name,ds[gs].find(d=>d.name===x.name).block===parent.find(d=>d.name===x.name).block&&x.complete_block===parent.find(d=>d.name===x.name).block);ck("private-pin:"+x.name,eq(H.fingerprint(x.complete_block),x.fingerprint));}
 const api=decls(files[reuse.ancestor_api.source_file]).find(x=>x.name===reuse.ancestor_api.name);
 ck("exact-api11",api.block===reuse.ancestor_api.complete_block&&telescope(api.header).args.length===11);
 ck("api-source-pin",eq(H.fingerprint(files[reuse.ancestor_api.source_file]),reuse.ancestor_api.source_pin));
 const oldRows=parent.find(d=>d.name==="UpperResolvedRows").body.trim(),newRows=ds[gs].find(d=>d.name==="UpperCanonicalSurvivingRows").body.trim();
 ck("exact-two-surviving-families",newRows===oldRows.slice(oldRows.indexOf("\n  ((∃ base, (base=2")).trim()));
 ck("recorded-survivors",newRows===reuse.current_surviving_definition&&oldRows===reuse.surviving_family_original);
 const get=n=>ds[gs].find(d=>d.name===n),ob=get("same_matched_large_zero_low_two_high_zero_impossible"),filter=get("same_resolved_rows_canonical_filter");
 ck("same-next-column",ob.body.includes("row_high U L (k+1)")&&ob.body.includes("row_high T L (k+1)"));
 ck("derived-ancestor-lower-bound",ob.body.includes("P U W k base hP room hGrowP hPU baseUpper matched")&&ob.body.includes("base≤U (k+1)+1"));
 ck("explicit-remainder-normalization",ob.body.includes("Nat.mod_eq_of_lt uSmall")&&ob.body.includes("Nat.mod_eq_of_lt small"));
 ck("no-head-premise",!/\bhP0\b/.test(ob.header));
 ck("retained-all-rows",filter.body.includes("refine ⟨rows,?_⟩"));
 ck("old-row-branches-only",filter.body.includes("rcases upperRows with r4 | r6 | r7 | r8 | r9")&&!/\b(?:interval_cases|decide|native_decide)\b/.test(filter.body));
 ck("upper8-derived-low",filter.body.includes("rw [row_low U k,uEight,ul]"));
 ck("direct-lower-kept",filter.body.includes("exact Or.inl direct")&&filter.body.includes("exact Or.inr lower"));
 ck("same-resolved-witness",get("resolved_exit_canonical_filter").body.includes("refine ⟨resolved,data,?_⟩"));
 ck("same-upper-witness",get("upper_return_canonical_filter").body.includes("refine ⟨finish,base,data,?_⟩"));
 ck("same-lower-witness",get("same_lower_resolved_return_canonical_filter").body.includes("refine ⟨finish,base,data,?_⟩"));
 const deps=j("DEPENDENCY_BINDINGS.json"),scope=j("SOURCE_SCOPE.json");
 for(const x of deps.parent_files)ck("parent-pin:"+x.file,eq(H.fingerprint(files[x.file]),{bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode}));
 ck("parent-handoff",eq(H.fingerprint(files["reference/PARENT_OFFLINE_HANDOFF.json"]),deps.parent_handoff));
 ck("parent-readback",eq(H.fingerprint(files["reference/PARENT_SOURCE_READBACK.json"]),deps.parent_readback));
 ck("peer-custody-qualified",deps.reported_parent_peer.qualification.includes("not a complete peer-body publication"));
 ck("source-only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.new_object===null);
 ck("no-new-premises",scope.caller_premises_added===0&&eq(scope.original_actual_guards,[12,5]));
 ck("zero-native-replays-old-suites",scope.native_runs===0&&scope.parent_native_replays===0&&scope.old_suite_runs===0&&scope.finite_enumeration_runs===0);
 ck("no-closure",scope.no_closure_claim===true);
 return{schema:"p196-upper-canonical-filter-current-data-report-v1",status:r.every(x=>x.pass)?"PASS":"FAIL",checks:r.length,passed:r.filter(x=>x.pass).length,failures:r.filter(x=>!x.pass),records:r,native_executions:0,old_suite_reruns:0};
}