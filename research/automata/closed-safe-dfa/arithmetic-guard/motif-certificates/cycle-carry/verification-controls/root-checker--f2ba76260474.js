function reviewSixClockSource(a,d,t,c,s,cl,sourceRaw,driverRaw,providers,pins,H,pending){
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
 eq("eleven declarations",d.declarations.length,11);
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
 const nodes=new Map(cl.nodes.map(x=>[x.module,x]));
 eq("15 retained qualified parents",cl.nodes.filter(x=>x.status==="EXACT_CURRENT143_QUALIFIED_PROVIDER").length,15);
 for(const x of cl.nodes){
  for(const im of x.imports||[])check("project import closure "+x.module+" -> "+im,!im.startsWith("P196.")||nodes.has(im));
  if(x.module===a.subject.module){eq("own source closure",x.source,a.subject.source);eq("own import list",x.imports,imports(sourceRaw));eq("own uncompiled",x.status,"OWN_SOURCE_UNCOMPILED");continue;}
  const pp=pending[x.module];if(pp){eq("exact selected parent source "+x.module,x.source,pp.source);eq("exact selected parent API "+x.module,x.API,pp.API);eq("exact selected parent peer "+x.module,x.peer,pp.peer);check("selected parent no inferred object "+x.module,!x.object);continue;}check("qualified retained authority "+x.module,H.equal(x.qualification.document,pins.providers)||H.equal(x.qualification.document,pins.legacyProviders));
  let row=providers;for(const k of x.qualification.path)row=row[k];
  eq("literal provider row "+x.module,x.original_qualification_row,row);
  eq("qualified source "+x.module,x.source,row.source);eq("qualified object "+x.module,x.object,row.object);eq("qualified imports "+x.module,x.imports,row.imports);
 }
 eq("public API type table",a.public_types,t.types);
 eq("public API declaration table",a.own_declarations,d.declarations);
 return{checks,findings,comparisons:checks.length};
}

function reviewMeasuredRepair(kind,base,oldA,A,inv,source,driver,pins,H){
 const checks=base.checks.slice(),findings=base.findings.slice();
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 const cycle=kind==="cycle",before=cycle?inv.old_full_source_utf8:inv.whole_before_utf8,after=cycle?inv.new_full_source_utf8:inv.whole_after_utf8;
 eq("inverse whole original source",H.textPin(before),oldA.subject.source);
 eq("inverse whole repaired source",H.textPin(after),A.subject.source);
 eq("exact source after inverse",after,source);
 eq("unchanged whole driver pin",A.subject.driver,oldA.subject.driver);
 const regions=cycle?inv.regions:inv.ordered_edits;
 eq("exactly one measured repair region",regions.length,1);
 let fwd=before,rev=after,shift=0;
 for(const r of regions){
  const n=cycle?r.start_utf16:r.character_offset,old=cycle?r.before_utf8:r.before,fresh=cycle?r.after_utf8:r.after;
  eq("original source repair slice",before.slice(n,n+old.length),old);
  eq("repaired source repair slice",after.slice(n,n+fresh.length),fresh);
  fwd=fwd.slice(0,n+shift)+fresh+fwd.slice(n+shift+old.length);shift+=fresh.length-old.length;
  rev=rev.slice(0,n)+old+rev.slice(n+fresh.length);
 }
 eq("forward whole inverse",fwd,after);eq("backward whole inverse",rev,before);
 eq("all original declaration headers",A.own_declarations.map(x=>x.full_header),oldA.own_declarations.map(x=>x.full_header));
 const changed=A.own_declarations.filter((x,i)=>x.full_declaration!==oldA.own_declarations[i].full_declaration);
 eq("one changed complete declaration",changed.length,1);
 eq("exact changed theorem",changed.map(x=>x.name),[cycle?"zero_defect_return_requires_negative_probe":"centralDefect_zero_iff_commutation"]);
 eq("all public type statements unchanged",A.public_types.map(x=>x.full_type||x.full_header||x.type),oldA.public_types.map(x=>x.full_type||x.full_header||x.type));
 ck("no proof placeholder or custom axiom",!/\b(?:sorry|admit|native_decide|sorryAx)\b|^\s*(?:axiom|opaque)\s/m.test(source));
 if(cycle){
  ck("expanded scale before zero-trace rewrite",source.includes("change 0 < weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p at hp\n  rw [hz] at hp\n  omega"));
 }else{
  ck("explicit same-local-center coefficient equality",source.includes("have hv : coefficientValue (f.motif ++ M) =\n        coefficientValue (M ++ f.motif.reverse) :=\n      congrArg coefficientValue hs"));
  ck("exact value-defect subtraction rewrite",source.includes("rw [hdef, hv, Int.sub_self]"));
 }
 return{comparisons:checks.length,checks,findings,measured_changed_theorem:changed.map(x=>x.name)};
}
