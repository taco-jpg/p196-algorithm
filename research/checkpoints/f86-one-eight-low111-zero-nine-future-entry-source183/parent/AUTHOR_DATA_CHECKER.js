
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


function verifyTransientReflectedPacket(files,H){
 const checks=[];
 const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const J=n=>JSON.parse(files[n]);
 const scope=J("SOURCE_SCOPE.json"),pub=J("PUBLIC_TYPES.json"),comp=J("PROOF_COMPOSITION.json"),deps=J("DEPENDENCY_BINDINGS.json"),recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
 for(const path of recipe.inputs)check("whole input "+path,typeof files[path]==="string");
 const paths=Object.keys(scope.source_files);
 for(const path of paths){const s=files[path];check("source binding "+path,eq(H.fingerprint(s),scope.source_files[path]));check("balanced source "+path,balanced(s));check("no admitted proof "+path,!/\b(?:sorry|admit|axiom)\b|\bunsafe\b|\bimplemented_by\b/.test(s));check("fixed source settings "+path,s.includes("set_option autoImplicit false")&&!s.includes("set_option linter.unusedVariables false"));}
 for(const r of deps.references)check("exact reference "+r.path,eq(H.fingerprint(files[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));
 const G=files[paths[0]],GL=files[paths[1]],A=files[paths[2]],AL=files[paths[3]];
 const gd=decls(G),ad=decls(A),gl=decls(GL),al=decls(AL);
 const publics=gd.filter(d=>!d.private&&d.kind==="theorem").concat(ad.filter(d=>!d.private&&d.kind==="theorem"));
 check("six public interfaces",publics.length===6);
 check("public arities",eq(publics.map(d=>telescope(d.header).args.length),[13,13,12,13,31,50]));
 check("five generic private helpers",gd.filter(d=>d.private).length===5);
 check("two current predicates",gd.filter(d=>d.kind==="def").length===2);
 check("one actual endpoint",ad.length===1);
 const templates=J("LITERAL_EXPANSION_TEMPLATES.json").templates;
 const full=s=>{for(let i=0;i<Object.keys(templates).length+3;i++){const n=expandAliases(s,templates);if(n===s)return n;s=n;}throw Error("alias cycle");};
 for(const t of pub.types){
  const source=publics.find(d=>d.name===t.name),lit=(t.module==="HeadTenTransientReflectedCarries"?gl:al).find(d=>d.name==="literal_"+t.name);
  check("source header "+t.name,source?.header===t.complete_source_header);
  check("source type "+t.name,source&&telescope(source.header).telescope+":"+telescope(source.header).result===t.complete_source_type);
  check("literal header "+t.name,lit?.header===t.complete_literal_header);
  check("literal type "+t.name,lit&&telescope(lit.header).telescope+":"+telescope(lit.header).result===t.complete_literal_type);
  check("arguments "+t.name,source&&eq(telescope(source.header).args,t.arguments)&&t.arguments.length===t.arity);
  check("proof binding "+t.name,source?.body===t.source_proof&&lit?.body===t.literal_application);
  const aq=t.module==="HeadTenTransientReflectedCarries"?GL:AL;
  check("endpoint and literal queries "+t.name,aq.includes("#check P196.Research."+t.module+"."+t.name)&&aq.includes("#print axioms P196.Research."+t.module+"."+t.name)&&aq.includes("#check P196.Research."+t.module+"Literal.literal_"+t.name)&&aq.includes("#print axioms P196.Research."+t.module+"Literal.literal_"+t.name));
  check("direct literal application "+t.name,compact(lit?.body||"")==="by exact P196.Research."+t.module+"."+t.name+" "+t.arguments.join(" "));
  check("no predicate aliases in literal "+t.name,!Object.keys(templates).some(k=>new RegExp("\\b"+k+"\\b").test(t.complete_literal_type)));
  if(t.arity<31)check("complete current literal expansion "+t.name,compact(full(t.complete_source_type))===compact(t.complete_literal_type));
 }
 for(const cp of comp.exact_private_copies){
  const now=gd.find(d=>d.name===cp.name),before=decls(files[cp.origin.file]).find(d=>d.name===cp.name);
  check("whole helper copy "+cp.name,now?.block===before?.block&&now?.block===cp.body);
  check("helper fingerprint "+cp.name,eq(H.fingerprint(now?.block||""),{bytes:cp.bytes,sha256:cp.sha256,git_blob_sha1:cp.git_blob_sha1,mode:cp.mode}));
 }
 for(const q of comp.new_proofs){const now=gd.concat(ad).find(d=>d.name===q.name);check("new whole proof "+q.name,now?.header===q.header&&now?.body===q.proof);check("new declaration fingerprint "+q.name,eq(H.fingerprint(now?.block||""),{bytes:q.bytes,sha256:q.sha256,git_blob_sha1:q.git_blob_sha1,mode:q.mode}));}
 const pG=decls(files["reference/Parent/HeadTenTransientPositiveReturn.lean"]).find(d=>d.name===comp.parent_source_generic.name);
 const pA=decls(files["reference/Parent/SeventeenOneU26OneTransientPositiveReturn.lean"]).find(d=>d.name===comp.parent_source_actual.name);
 const pGL=decls(files["reference/Parent/HeadTenTransientPositiveReturnAudit.lean"]).find(d=>d.name==="literal_"+comp.parent_source_generic.name);
 const pAL=decls(files["reference/Parent/SeventeenOneU26OneTransientPositiveReturnAudit.lean"]).find(d=>d.name==="literal_"+comp.parent_source_actual.name);
 const cg=publics[4],ca=publics[5],cgl=gl.find(d=>d.name==="literal_"+cg.name),cal=al.find(d=>d.name==="literal_"+ca.name);
 for(const [tag,old,now,actual]of [["generic",pG,cg,false],["actual",pA,ca,true],["generic literal",pGL,cgl,false],["actual literal",pAL,cal,true]]){
  const ot=telescope(old.header),nt=telescope(now.header);
  check("same telescope "+tag,ot.telescope===nt.telescope);
  const ob=actual?leadingGuards(ot.result,12):{prefix:"",body:ot.result},nb=actual?leadingGuards(nt.result,12):{prefix:"",body:nt.result};
  check("same leading guards "+tag,ob.prefix===nb.prefix);
  check("entire parent result "+tag,strip(split(nb.body)[0])===strip(ob.body));
  const oldLate=actual?leadingGuards(strip(split(ob.body)[1]),5):{prefix:"",body:split(ob.body)[1]};
  const newLate=actual?leadingGuards(strip(split(nb.body)[1]),5):{prefix:"",body:split(nb.body)[1]};
  check("same late guards "+tag,oldLate.prefix===newLate.prefix);
  const oj=strip(oldLate.body),nj=strip(newLate.body);
  check("same existential j "+tag,oj.startsWith("∃ j,")&&nj.startsWith("∃ j,")&&strip(split(nj.slice(4))[0])===strip(oj.slice(4)));
  const previousExit=leadingGuards(strip(split(oj.slice(4))[1]),3),currentExit=leadingGuards(strip(split(nj.slice(4))[1]),3);
  check("same returned three guards "+tag,previousExit.prefix===currentExit.prefix);
  const oldEx=strip(previousExit.body),newEx=strip(currentExit.body);
  check("same existential exit "+tag,oldEx.startsWith("∃ exit,")&&newEx.startsWith("∃ exit,")&&strip(split(newEx.slice(7))[0])===strip(oldEx.slice(7)));
  check("exact current appended tail "+tag,strip(split(newEx.slice(7))[1])===strip(tag.includes("literal")?comp.new_literal_tail:comp.new_tail));
  if(!tag.includes("literal")){let selected=oldEx.slice(7);for(const n of "1122221")selected=split(selected)[Number(n)-1];check("exact old ports projection "+tag,compact(strip(selected))==="OneEightLow111ExitPorts P U W L exit");}
 }
 check("literal tail complete",compact(full(comp.new_tail))===compact(comp.new_literal_tail));
 check("same prior head derivation",ca.body.includes(comp.head_derivation.trimEnd()));
 check("same j and exit proof generic",cg.body.includes("obtain ⟨j,witness⟩ := previous.2")&&cg.body.includes("obtain ⟨exit,exitData⟩ := witness.2 phaseB firstFourteen secondFourteen"));
 check("same j and exit proof actual",ca.body.includes("obtain ⟨j,witness⟩ := previous.2 q4215 q4415 u4 q483 q4910")&&ca.body.includes("obtain ⟨exit,exitData⟩ := witness.2 phaseB firstFourteen secondFourteen"));
 check("lower finite return application",gd.find(d=>d.name==="same_head_ten_lower_reflected_one").body.includes("same_head_ten_transient_finite_positive_exit")&&gd.find(d=>d.name==="same_head_ten_lower_reflected_one").body.includes("rw [nextLower.2.1,nextLower.2.2] at balance"));
 check("upper finite return application",gd.find(d=>d.name==="same_head_ten_upper_reflected_zero").body.includes("same_head_ten_transient_finite_positive_exit")&&gd.find(d=>d.name==="same_head_ten_upper_reflected_zero").body.includes("rw [nextUpper.2.1,nextUpper.2.2] at balance"));
 check("two bounded index inductions",G.split("induction n with").length-1===2);
 check("strict remaining width kept",G.includes("finishRoom")&&G.includes("i+1<W ∧ LowerMismatch")&&G.includes("i+1<W ∧ UpperMismatch"));
 check("zero result retains U",G.includes("U k=0 ∧ LowerMismatch P W k"));
 check("zero rows retain all three alternatives",eq(scope.outputs.zero_rows.map(r=>[r.U,r.T,r.R,r.Q,r.reflected_U,r.reflected_T,r.reflected_R]),[[0,2,5,11,1,0,0],[0,2,6,13,1,1,0],[0,2,6,14,1,1,1]]));
 check("only existing Q12 exclusion used",gd.find(d=>d.name==="same_low111_zero_reflected_rows").body.includes("qNotTwelve"));
 check("retained lows000",eq(scope.outputs.zero_low_after,[0,0,0]));
 check("source-only pending immediate parent",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.parent_peer_pending&&scope.parent_native_pending);
 check("zero new caller premises",scope.new_caller_premises===0&&pub.new_caller_premises===0);
 check("same witnesses",eq(scope.same_witnesses,["A","P","U","V","W","L","j","exit"]));
 check("zero execution",scope.native_runs===0&&scope.supplier_replays===0&&scope.old_suite_runs===0&&scope.finite_enumerations===0&&scope.new_object===null&&scope.control_approval===false);
 check("no closure claim",scope.P196==="UNDECIDED"&&scope.qualifications.some(q=>q.includes("No branch exclusion")));
 check("history preserved",scope.history.parent_frozen_column==="1313.9144862089926"&&scope.history.last_reported_column==="1434.1115850089926"&&scope.history.separate_phase_b==="191.541972642"&&scope.history.reset===false);
 check("parent exact descriptor",J("reference/Parent/PUBLICATION_COMPLETE.json").candidate.commit===scope.parent.commit&&J("reference/Parent/PUBLICATION_COMPLETE.json").readback.commit===scope.parent_readback.commit);
 check("parent saved DATA not reexecuted",J("reference/Parent/AUTHOR_DATA_REPORT.json").failed===0||J("reference/Parent/AUTHOR_DATA_REPORT.json").summary?.failed===0);
 check("parent native qualification preserved",J("reference/Parent/SOURCE_SCOPE.json").native_runs===0&&J("reference/Parent/SOURCE_SCOPE.json").parent_native_pending===true);
 check("construction corrections explicit",!!J("CONSTRUCTION_HISTORY.json").parser&&!!J("CONSTRUCTION_HISTORY.json").audit_generator&&J("CONSTRUCTION_HISTORY.json").native_runs===0);
 return{schema:"p196-transient-reflected-carries-current-data-report-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_DATA":"FAIL_SOURCE_ONLY_DATA",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_runs:0,old_suite_runs:0,scope:"Current complete text/interface/identity checks only. No Lean proof validation or native acceptance is inferred."};
}
