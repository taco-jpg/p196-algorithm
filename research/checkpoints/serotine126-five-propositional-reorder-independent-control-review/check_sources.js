function checkPreparedSourceContracts(rows,H){
 const checks=[],add=(id,b)=>checks.push({id,status:b?"PASS":"FAIL"});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 function args(raw){let p=0;const out=[];while(p<raw.length){while(/\s/.test(raw[p]||""))p++;if(raw[p]!=="(")break;const st=++p;let n=1;while(p<raw.length&&n){if(raw[p]==="(")n++;if(raw[p]===")")n--;p++;}if(n)throw Error("Caller delimiter");out.push(...raw.slice(st,p-1).split(":")[0].trim().split(/\s+/));}return out;}
 function balanced(s){const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s){if("([{⟨".includes(c))stack.push(c);else if(pairs[c]&&stack.pop()!==pairs[c])return false;}return stack.length===0;}
 const extracted=[];
 for(const row of rows){
  const C=row.report,S=row.source,A=row.audit,id=row.role;
  add(id+" current source-review schema",C.schema==="p196-independent-source-api-review-v1");
  add(id+" actual source-only status",C.status==="SOURCE_API_PASS_NATIVE_PENDING"&&C.native_acceptance===false&&C.checks_failed===0&&eq(C.blockers,[]));
  add(id+" same paired origins",C.source.commit===C.audit.commit&&C.reviewed_commit===C.source.commit);
  for(const role of ["source","audit"]){const q=H(row[role]),r=C[role];add(id+" "+role+" full hash aliases",q.bytes===r.bytes&&q.sha256===r.sha256&&q.git_blob===r.git_blob_sha1&&(!r.git_blob||q.git_blob===r.git_blob));}
  const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  add(id+" exact permitted imports",eq(imports,row.expected_imports));
  add(id+" audit sole module import",eq([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[C.module]));
  add(id+" standalone audit owns full namespace opens",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(A));
  add(id+" standalone audit owns both strict options",/^set_option autoImplicit false$/m.test(A)&&/^set_option Elab.async false$/m.test(A));
  add(id+" exact selected current source/audit origin",C.source.commit===row.expected_source_commit&&C.audit.commit===row.expected_source_commit);
  for(const field of ["direct_imports","imports"])if(C[field]!==undefined)add(id+" supplied "+field+" exact",eq(C[field],imports));
  const pub=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:C.module+"."+m[1],raw:S.slice(m.index+m[0].length,S.indexOf(":=",m.index+m[0].length))}));
  const aud=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+m[0].length,A.indexOf(":=",m.index+m[0].length)));
  add(id+" complete ordered endpoints",eq(pub.map(x=>x.name),C.endpoints));
  add(id+" full audit count",aud.length===pub.length&&(!C.explicit_imported_types||C.explicit_imported_types===pub.length));
  add(id+" full source type map exact",eq(Object.fromEntries(pub.map(x=>[x.name,x.raw.trim()])),C.full_public_types));
  add(id+" full audit type map exact",eq(Object.fromEntries(pub.map((x,i)=>[x.name,aud[i].trim()])),C.full_expanded_types));
  add(id+" required full byte equality flag",C.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const sc=[...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ac=[...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  add(id+" source command resolution",eq(sc.map(x=>x.includes(".")?x:C.module+"."+x),C.endpoints));
  add(id+" full qualified audit commands",eq(ac,C.endpoints));
  add(id+" sole source namespace",eq([...S.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[C.module])&&eq([...S.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[C.module]));
  const types=[];
  for(let i=0;i<pub.length;i++){
   const d=pub[i],call=args(d.raw),literalField=C.literal_pre_colon_public_types?.[d.name],auditLiteralField=C.literal_pre_colon_audit_types?.[d.name];
   add(d.name+" exact actual raw audit",d.raw===aud[i]);
   add(d.name+" balanced whole raw header",balanced(d.raw));
   add(d.name+" all ordered caller names",eq(call,Array.isArray(C.argument_order)&&pub.length===1?C.argument_order:C.argument_order[d.name])&&C.explicit_argument_counts[d.name]===call.length);
   const direct=C.raw_public_types?.[d.name]===d.raw&&C.raw_expanded_types?.[d.name]===aud[i];
   const qualified=literalField===d.raw&&auditLiteralField===aud[i]&&C.raw_type_convention?.literal_pre_colon_interval_bytes===H(d.raw).bytes;
   add(d.name+" raw report map or explicit interval qualification",direct||qualified);
   types.push({endpoint:d.name,raw_public_type:d.raw,raw_audit_type:aud[i],full_public_type:d.raw.trim(),full_expanded_type:aud[i].trim(),arguments:call,raw_pin:H(d.raw),trimmed_pin:H(d.raw.trim()),raw_report_interval_qualification:direct?null:C.raw_type_convention});
  }
  extracted.push({role:id,module:C.module,source:C.source,audit:C.audit,imports,source_axiom_commands:sc,audit_axiom_commands:ac,endpoints:C.endpoints,explicit_imported_types:types.length,types});
 }
 add("five actual target modules",rows.length===5&&new Set(extracted.map(x=>x.module)).size===5);
 add("five full endpoint types",extracted.reduce((n,x)=>n+x.types.length,0)===5);
 add("exact five full1 partition",eq(extracted.map(x=>x.types.length),[1,1,1,1,1]));
 add("complete actual caller inventory",eq(extracted.flatMap(x=>x.types.map(t=>t.arguments.length)),[5,9,9,13,13]));
 return{schema:"p196-preparatory-source-contract-checks-v1",status:"SOURCE_CONTRACTS_CHECKED_CURRENT_CONTROL_CORE_PENDING",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,failed_checks:checks.filter(x=>x.status==="FAIL"),extracted,current_control_approval:false,scope:"Actual source/audit/report contracts only. No mathematical proof re-review, parser, compiler, scalar diagnostic, native, original, binary, intake or ref operation."};
}

