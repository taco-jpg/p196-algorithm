function reviewScalarRepairSource(a,d,t,c,s,cl,sourceRaw,driverRaw,providers,pins,H,pending){
 const checks=[],findings=[];
 const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push({check:name});};
 const eq=(name,x,y)=>check(name,H.equal(x,y));
 const norm=x=>x.replace(/\s+/g," ").trim();
 const imports=x=>[...x.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
 eq("whole source pin",H.textPin(sourceRaw),a.subject.source);
 eq("whole driver pin",H.textPin(driverRaw),a.subject.driver);
 eq("API whole source",a.subject.full_source_utf8,sourceRaw);
 eq("API whole driver",a.complete_public_type_driver.full_source_utf8,driverRaw);
 eq("type packet full driver",t.full_driver_utf8,driverRaw);
 eq("declaration document",a.complete_declarations.document,pins.declarations);
 eq("type document",a.full_type_packet.document,pins.types);
 eq("contract document",a.used_defining_contracts.document,pins.contracts);
 eq("SDK document",a.standard_library_contracts.document,pins.sdk);
 eq("closure document",a.dependency_closure.document,pins.closure);
 eq("current providers",a.current_authority.providers,pins.providers);
 eq("ten declarations",d.declarations.length,10);
 eq("five complete public types",t.types.length,5);
 eq("public declarations exactly enumerated",d.declarations.filter(x=>!x.private).map(x=>x.qualified_name),t.types.map(x=>x.qualified_name));
 eq("source declaration order",[...sourceRaw.matchAll(/^(?:private )?(?:theorem|def|structure|inductive) ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),d.declarations.map(x=>x.name));
 for(const x of d.declarations){
  const n=x.qualified_name;
  eq("source declaration range "+n,sourceRaw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);
  check("full header prefix "+n,x.full_declaration.startsWith(x.full_header));
  eq("header pin "+n,H.textPin(x.full_header),x.header_identity);
  eq("declaration pin "+n,H.textPin(x.full_declaration),x.declaration_identity);
  eq("declaration source "+n,x.source,a.subject.source);
 }
 for(const x of t.types){
  const n=x.qualified_name,z=d.declarations.find(y=>y.qualified_name===n);
  eq("complete source type "+n,x.complete_source_type,z.full_header);
  check("complete imported example "+n,driverRaw.includes(x.complete_imported_example));
  eq("example pin "+n,H.textPin(x.complete_imported_example),x.example_identity);
  eq("imported type pin "+n,H.textPin(x.complete_imported_type),x.type_identity);
  let header=z.full_header.slice((z.kind+" "+z.name+" ").length),depth=0,at=-1;
  for(let i=0;i<header.length;i++){const ch=header[i];if("({[".includes(ch))depth++;else if(")}]".includes(ch))depth--;else if(ch===":"&&depth===0){at=i;break;}}
  check("public type top-level separator "+n,at>=0);
  eq("every binder and conclusion in imported type "+n,norm(header.slice(0,at).trim() ? "∀ "+header.slice(0,at).trimEnd()+","+header.slice(at+1) : header.slice(at+1)),norm(x.complete_imported_type));
 }
 const audits=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("source ordered audits",audits(sourceRaw),a.ordered_axiom_audits);
 eq("driver ordered audits",audits(driverRaw),a.ordered_axiom_audits);
 eq("type packet ordered audits",t.ordered_axiom_audits,a.ordered_axiom_audits);
 check("no proof placeholders or alternate execution",!/(?:^|\s)(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque)\b|^\s*#(?:eval|reduce)\b/m.test(sourceRaw+"\n"+driverRaw));
 const supplier=new Map();
 for(const x of c.whole_suppliers){eq("whole defining supplier "+x.module,H.textPin(x.full_source_utf8),x.source);supplier.set(x.source.git_blob,x.full_source_utf8);const r=providers.providers.find(y=>y.module===x.module),p=pending[x.module];check("supplier is qualified or exact selected parent "+x.module,!!r||!!p);if(r)eq("qualified supplier source "+x.module,r.source,x.source);else if(p)eq("selected parent supplier source "+x.module,p.source,x.source);}
 for(const x of c.contracts){const raw=supplier.get(x.source.git_blob),n=x.qualified_name;check("contract whole owner "+n,typeof raw==="string");if(typeof raw==="string"){eq("contract exact range "+n,raw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);eq("contract UTF8 start "+n,H.utf8(raw.slice(0,x.source_start_utf16)).length,x.source_start_byte);eq("contract UTF8 end "+n,H.utf8(raw.slice(0,x.source_end_utf16)).length,x.source_end_byte);}eq("contract header identity "+n,H.textPin(x.full_header),x.header_identity);eq("contract declaration identity "+n,H.textPin(x.full_declaration),x.declaration_identity);check("contract complete header "+n,x.full_declaration.startsWith(x.full_header));}
 const sdk=new Map();
 for(const x of s.whole_sources){eq("whole official SDK "+x.module,H.textPin(x.full_source_utf8),x.source);check("official pinned release "+x.module,/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(x.official_url));sdk.set(x.source.git_blob,x.full_source_utf8);}
 for(const x of s.contracts){const raw=sdk.get(x.source.git_blob),n=x.qualified_name;check("SDK whole owner "+n,typeof raw==="string");if(typeof raw==="string"){eq("SDK exact range "+n,raw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);eq("SDK byte start "+n,H.utf8(raw.slice(0,x.source_start_utf16)).length,x.source_start_byte);eq("SDK byte end "+n,H.utf8(raw.slice(0,x.source_end_utf16)).length,x.source_end_byte);}eq("SDK header pin "+n,H.textPin(x.full_header),x.header_identity);eq("SDK declaration pin "+n,H.textPin(x.full_declaration),x.declaration_identity);check("SDK literal header "+n,x.full_declaration.startsWith(x.full_header));}
 for(const x of s.generated_bindings){const raw=sdk.get(x.source.git_blob);check("generated binding whole SDK "+x.qualified_name,typeof raw==="string");if(typeof raw==="string")eq("generated binding command "+x.qualified_name,raw.slice(x.source_start_utf16,x.source_end_utf16),x.complete_generation_command);eq("generated command pin "+x.qualified_name,H.textPin(x.complete_generation_command),x.generation_identity);let ref=s;for(const k of x.structure.contract_path)ref=ref[k];eq("generated structure source "+x.qualified_name,ref.source,x.structure.source);eq("generated structure module "+x.qualified_name,ref.module,x.structure.module);}

 const nodes=new Map(cl.nodes.map(x=>[x.module,x])),byModule=new Map(providers.providers.map(x=>[x.module,x]));
 eq("16 retained qualified parents",cl.nodes.filter(x=>x.status==="EXACT_ADOPTED153_PROVIDER").length,16);
 for(const x of cl.nodes){
  eq("whole closure source "+x.module,H.textPin(x.full_source_utf8),x.source);
  eq("literal closure imports "+x.module,imports(x.full_source_utf8),x.imports);
  for(const im of x.imports||[])check("project import closure "+x.module+" -> "+im,!im.startsWith("P196.")||nodes.has(im));
  if(x.module===a.subject.module){eq("own source closure",x.source,a.subject.source);eq("own import list",x.imports,imports(sourceRaw));eq("own uncompiled",x.status,"OWN_SOURCE_ONLY_UNCOMPILED");continue;}
  const actual=byModule.get(x.module);check("current qualified module "+x.module,!!actual);
  eq("retained exact authority "+x.module,x.qualification.authority,pins.providers);
  let row=providers;for(const k of x.qualification.path||[])row=row?.[k];
  eq("exact qualified row locator "+x.module,row,actual);
  eq("entire preserved original scope "+x.module,x.qualification.complete_original_scope,actual);
  eq("qualified source "+x.module,x.source,actual?.source);eq("qualified object "+x.module,x.object,actual?.object);eq("qualified imports "+x.module,x.imports,actual?.imports);
 }
 eq("public API type table",a.public_types,t.types);
 eq("public API declaration table",a.own_declarations,d.declarations);
 return{checks,findings,comparisons:checks.length};
}
function reviewScalarRepairDetails(A,D,T,I,oldA,oldD,oldT,diag,providers,current,H){
 const checks=[],findings=[],ck=(name,v)=>{checks.push({name,pass:!!v});if(!v)findings.push({check:name});},eq=(n,a,b)=>ck(n,H.equal(a,b));
 const before=I.before.whole_source_utf8,after=I.after.whole_source_utf8;
 eq("exact complete old source",H.textPin(before),oldA.subject.source);eq("exact complete repaired source",H.textPin(after),A.subject.source);
 eq("inverse old source literal",before,oldA.subject.full_source_utf8);eq("inverse new source literal",after,A.subject.full_source_utf8);eq("exact two measured repairs",I.edits.length,2);
 let restored=after;for(const e of [...I.edits].reverse()){eq("repair after range "+e.name,restored.slice(e.after_start_utf16,e.after_end_utf16),e.after);restored=restored.slice(0,e.after_start_utf16)+e.before+restored.slice(e.after_end_utf16);}eq("whole repair inverse reconstructs old source",restored,before);
 for(const e of I.edits){eq("repair before range "+e.name,before.slice(e.before_start_utf16,e.before_end_utf16),e.before);ck("ordinary closed arithmetic witness "+e.name,e.after.includes(" := by decide")&&e.after.includes("rw [hc] at hp"));ck("failed fragment removed "+e.name,!e.after.includes("change 1 ="));}
 eq("exact unchanged driver",A.subject.driver,oldA.subject.driver);eq("literal complete imported driver",A.subject.full_driver_utf8,oldA.subject.full_driver_utf8);
 eq("all original declaration names",D.declarations.map(x=>x.name),oldD.declarations.map(x=>x.name));
 for(const x of D.declarations){const p=oldD.declarations.find(y=>y.name===x.name);eq("unchanged full header "+x.name,x.full_header,p.full_header);if(!I.edits.some(y=>y.name===x.name))eq("unchanged complete body "+x.name,x.full_declaration,p.full_declaration);}
 eq("five public types unchanged",T.types.map(x=>x.complete_imported_type),oldT.types.map(x=>x.complete_imported_type));eq("source audit order unchanged",A.ordered_axiom_audits,oldA.ordered_axiom_audits);
 ck("diagnostic is exact two observed errors",(diag.match(/error: 'change' tactic failed/g)||[]).length===2&&diag.includes(":55:2:")&&diag.includes(":69:2:"));
 ck("rejected original is consumed",current.excluded_source_ids.includes(oldA.subject.source.git_blob));ck("corrected source is fresh",!current.excluded_source_ids.includes(A.subject.source.git_blob));
 ck("rejected source has no provider",!providers.providers.some(x=>x.source.git_blob===oldA.subject.source.git_blob));
 ck("no theorem premise or conclusion weakened",D.declarations.every(x=>x.full_header===oldD.declarations.find(y=>y.name===x.name).full_header));
 return{checks,findings,comparisons:checks.length};
}