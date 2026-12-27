function deriveAuditNames(files,records,priorPlan,P,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),targets=[];
 const beforePlan=new Map(priorPlan.targets.map(x=>[x.module,x]));
 for(const [index,r]of records.entries()){
  const source=files[r.source_file],facts=P.sourceFacts(source),pin=H.id(source),scopes=[],decls=[],audits=[],namespaceEvents=[];
  ck("source identity "+r.module,pin.bytes===r.source_bytes&&pin.sha256===r.source_sha256&&pin.git_blob===r.source_git_blob);
  ck("body count "+r.module,facts.bodies.length===r.theorem_body_count);
  ck("imports "+r.module,JSON.stringify(facts.imports)===JSON.stringify(r.direct_imports));
  const events=[...facts.clean.matchAll(/^(namespace\s+[^\n]+|section(?:\s+[^\n]+)?|end(?:\s+[^\n]+)?|#print\s+axioms\s+[^\n]+)\s*$/gm)].map(m=>({offset:m.index,line:m[1]}));
  events.push(...facts.declarations.map(d=>({offset:d.start,decl:d})));events.sort((a,b)=>a.offset-b.offset);
  const current=()=>scopes.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
  for(const ev of events){
   if(ev.decl){const d=ev.decl;decls.push({...d,namespace:current(),full_name:[current(),d.name].filter(Boolean).join(".")});continue;}
   let m;
   if((m=/^namespace\s+([A-Za-z_][\w.']*)\s*$/.exec(ev.line))){scopes.push({kind:"namespace",name:m[1]});namespaceEvents.push({offset:ev.offset,command:ev.line,namespace_after:current()});continue;}
   if((m=/^section(?:\s+([A-Za-z_][\w.']*))?\s*$/.exec(ev.line))){scopes.push({kind:"section",name:m[1]||""});continue;}
   if((m=/^end(?:\s+([A-Za-z_][\w.']*))?\s*$/.exec(ev.line))){const popped=scopes.pop();ck("matched end "+r.module+" "+ev.offset,!!popped&&(!m[1]||popped.name===m[1]));namespaceEvents.push({offset:ev.offset,command:ev.line,namespace_after:current()});continue;}
   if((m=/^#print\s+axioms\s+([A-Za-z_][\w.']*)\s*$/.exec(ev.line))){
    const selector=m[1],ns=current(),parts=ns?ns.split("."):[];let candidates=[];
    for(let n=parts.length;n>=0;n--){const full=[...parts.slice(0,n),selector].join(".");const matches=decls.filter(x=>x.full_name===full);if(matches.length){candidates=matches;break;}}
    ck("unique actual local selector "+r.module+" "+selector,candidates.length===1);
    if(candidates.length!==1)throw Error("Unresolved or ambiguous local selector: "+r.module+" "+selector);
    const d=candidates[0];ck("public theorem selector "+r.module+" "+selector,!d.private&&["theorem","lemma"].includes(d.kind));
    audits.push({selector,print_namespace:ns,print_offset:ev.offset,declaration_namespace:d.namespace,qualified_name:d.full_name,declaration_name:d.name,declaration_kind:d.kind,declaration_private:d.private,declaration_offset:d.start,full_header:d.header});
    continue;
   }
   throw Error("Unsupported scope command "+ev.line);
  }
  ck("complete namespace closure "+r.module,scopes.length===0);
  ck("selector sequence "+r.module,JSON.stringify(audits.map(x=>x.selector))===JSON.stringify(facts.audits));
  ck("audit cardinality "+r.module,audits.length===r.expected_audits.length);
  const after=audits.map(x=>x.qualified_name),before=beforePlan.get(r.module);
  if(before)ck("literal executed643 qualified audits "+r.module,JSON.stringify(before.expected_audits)===JSON.stringify(after));
  targets.push({position:index+1,module:r.module,source_file:r.source_file,source_pin:pin,namespace_events:namespaceEvents,expected_audits_before:r.expected_audits,expected_audits_after:after,in_executed643:!!before,audit_mapping:audits.map((x,i)=>({...x,expected_before:r.expected_audits[i],changed:r.expected_audits[i]!==x.qualified_name})),changed:r.expected_audits.some((x,i)=>x!==after[i])});
 }
 const all=targets.flatMap(t=>t.audit_mapping),corrected=records.map((r,i)=>({...r,expected_audits:targets[i].expected_audits_after}));
 ck("exact37 target count",targets.length===37);ck("exact224 audit count",all.length===224);ck("unique224 global names",new Set(all.map(x=>x.qualified_name)).size===224);
 ck("exact37 changed audit labels",all.filter(x=>x.changed).length===37);ck("exact7 changed targets",targets.filter(x=>x.changed).length===7);
 ck("fixed361 bodies",records.reduce((n,r)=>n+r.theorem_body_count,0)===361);
 ck("fixed785327 source bytes",records.reduce((n,r)=>n+r.source_bytes,0)===785327);
 return{schema:"p196-native644-qualified-audit-name-derivation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{targets:37,audits:224,changed_names:37,unchanged_names:187,changed_targets:7,private_selectors:all.filter(x=>x.declaration_private).length,executed643_targets:targets.filter(x=>x.in_executed643).length},targets,corrected_records:corrected,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass)};
}
