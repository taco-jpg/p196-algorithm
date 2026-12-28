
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

function verifyZeroReturnCaseLiteralRepair(files,H){
 const checks=[];const ck=(id,value)=>checks.push({id,pass:!!value});const eq=(a,b)=>H.canon(a)===H.canon(b);
 const delta=JSON.parse(files["PROOF_DELTA.json"]),scope=JSON.parse(files["SOURCE_SCOPE.json"]),expansion=JSON.parse(files["LITERAL_BINDER_EXPANSION.json"]);
 ck("exact-two-operations",delta.operations.length===2);
 for(const o of delta.operations){
  const old=files[o.before_file],now=files[o.file];
  ck(o.name+":unique-before",old.split(o.before).length===2);
  ck(o.name+":unique-after",now.split(o.after).length===2);
  ck(o.name+":whole-forward",old.replace(o.before,o.after)===now);
  ck(o.name+":whole-inverse",now.replace(o.after,o.before)===old);
  ck(o.name+":before-binding",eq(H.fingerprint(old),o.whole_before));
  ck(o.name+":after-binding",eq(H.fingerprint(now),o.whole_after));
 }
 const old=decls(files["reference/BEFORE.lean.txt"]),now=decls(files[delta.operations[0].file]);
 ck("generic-declaration-count",old.length===now.length);
 for(let i=0;i<old.length;i++){
  ck("source-header:"+old[i].name,old[i].header===now[i]?.header);
  if(old[i].name!=="same_lower_nine_first_positive_matched_return")ck("source-other-body:"+old[i].name,old[i].block===now[i]?.block);
 }
 ck("unavailable-token-removed",!/\bby_contra\b/.test(files[delta.operations[0].file]));
 ck("explicit-success-branch",delta.operations[0].after.includes("by_cases afterEntry : n<finish")&&delta.operations[0].after.includes("· exact afterEntry"));
 ck("same-equality-emission-contradiction",delta.operations[0].after.includes("have same : finish=n := by omega")&&delta.operations[0].after.includes("have emitted : U finish=9 := by simpa only [same] using uNine"));
 const oa=decls(files["reference/BEFORE_AUDIT.lean.txt"]),na=decls(files[delta.operations[1].file]);
 ck("literal-declaration-count",oa.length===na.length);
 for(let i=0;i<oa.length;i++){
  ck("literal-proof:"+oa[i].name,oa[i].body===na[i]?.body);
  if(oa[i].name!=="literal_same_lower_nine_first_positive_matched_return")ck("literal-other-header:"+oa[i].name,oa[i].header===na[i]?.header);
 }
 let expanded=expansion.before;
 for(let i=0;i<12;i++){const next=expandAliases(expanded,expansion.definitions);if(next===expanded)break;expanded=next;}
 ck("exact-expanded-binder",expanded===expansion.after);
 ck("binder-aliases-fully-expanded",!/\b(?:LowerHeadTenReturn|Matched|LowerMismatch)\b/.test(expansion.after));
 for(const [p,fp]of Object.entries(scope.source_files)){
  ck("current-source:"+p,eq(H.fingerprint(files[p]),fp));
  if(!delta.operations.some(o=>o.file===p))ck("whole-other-file:"+p,eq(fp,scope.before_source_files[p]));
 }
 const prior=JSON.parse(files["reference/BEFORE_PUBLIC_TYPES.json"]),pub=JSON.parse(files["PUBLIC_TYPES.json"]);
 ck("five-public-interfaces",pub.interfaces.length===5);
 for(let i=0;i<5;i++){
  const p=prior.interfaces[i],c=pub.interfaces[i];
  for(const k of ["name","arity","arguments","complete_header","complete_telescope","complete_type"])ck("public-interface:"+p.name+":"+k,eq(p[k],c[k]));
  if(p.name!=="same_lower_nine_first_positive_matched_return")ck("other-complete-public-record:"+p.name,eq(p,c));
 }
 ck("all-definitions-exact",eq(prior.definitions,pub.definitions));
 const n=now.find(x=>x.name==="same_lower_nine_first_positive_matched_return"),a=na.find(x=>x.name==="literal_"+n.name),r=pub.interfaces.find(x=>x.name===n.name);
 ck("current-complete-source-proof",r.proof===n.body&&eq(r.source_binding,H.fingerprint(n.block)));
 ck("current-complete-literal-record",r.complete_literal_header===a.header&&r.complete_literal_type===telescope(a.header).result&&eq(r.audit_binding,H.fingerprint(a.block)));
 ck("literal-binder-order",eq(telescope(oa.find(x=>x.name===a.name).header).args,telescope(a.header).args));
 ck("finite-literal-conclusion-unchanged",telescope(oa.find(x=>x.name===a.name).header).result===telescope(a.header).result);
 ck("no-new-caller-premise",scope.new_caller_premises===0);
 ck("source-only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.new_object===null&&scope.native_acceptance===false);
 ck("P196-open",scope.P196==="UNDECIDED");
 return {schema:"p196-zero-return-case-literal-current-delta-v1",status:checks.every(c=>c.pass)?"PASS_CURRENT_SOURCE_DELTA":"FAIL_CURRENT_SOURCE_DELTA",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,native_runs:0,old_suite_runs:0};
}
