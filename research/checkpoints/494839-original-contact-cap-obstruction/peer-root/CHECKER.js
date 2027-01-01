function reviewContactCap(input,H){
 const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass});
 const a=input.api,s=input.source,d=input.driver,c=input.closure,C=input.contracts.contracts;
 ck("exact source bytes",H.equal(H.textPin(s),a.subject.source));ck("exact driver bytes",H.equal(H.textPin(d),a.subject.driver));
 ck("complete embedded source",a.whole_source_utf8===s);ck("complete embedded driver",a.complete_public_type_driver.whole_utf8===d);
 const ds=[...s.matchAll(/^(?:(private)\s+)?(?:(noncomputable)\s+)?(def|theorem|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 ck("two public declarations no copies",ds.length===2&&a.own_declarations.length===2&&ds.every(x=>!x[1]&&x[3]==="theorem"));
 for(let i=0;i<a.own_declarations.length;i++){const x=a.own_declarations[i];
  ck("exact full declaration "+x.name,s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration&&ds[i].index===x.source_start_utf16);
  ck("exact complete header "+x.name,x.full_declaration.startsWith(x.full_header)&&H.equal(H.textPin(x.full_header),x.header_identity));
  ck("exact declaration identity "+x.name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
  ck("original source binding "+x.name,H.equal(x.source,a.subject.source));
 }
 ck("two public type entries",a.public_types.length===2);
 for(const p of a.public_types){const x=a.own_declarations[p.source_declaration_index],ex=d.slice(p.driver_example_start_utf16,p.driver_example_end_utf16);
  ck("complete type "+p.name,p.complete_source_header===x.full_header);
  ck("complete imported example "+p.name,ex===p.complete_imported_example&&H.equal(H.textPin(ex),p.imported_example_identity));
  ck("whole imported type "+p.name,ex.slice(0,ex.indexOf(":=")).trimEnd()==="example"+x.full_header.slice(("theorem "+x.name).length));
  ck("type pins "+p.name,H.equal(p.source,a.subject.source)&&H.equal(p.driver,a.subject.driver));
 }
 ck("source audits exact",H.equal([...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>a.subject.namespace+"."+x[1]),a.ordered_audits));
 ck("driver audits exact",H.equal([...d.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),a.ordered_audits));
 ck("one unchanged direct import",H.equal([...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]),["P196.CarrySwitchOriginalContactCandidate"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no holes custom axioms unsafe or native proof",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 const pool=new Map(input.pool.providers.map(x=>[x.module,x])),mods=new Map(c.modules.map(x=>[x.module,x])),ord=new Map(c.topological_order.map((x,i)=>[x,i]));
 ck("64 unique modules and topology",mods.size===64&&c.modules.length===64&&ord.size===64&&c.topological_order.length===64);
 let providers=0,bytes=0;
 for(const m of c.modules){ck("topology member "+m.module,ord.has(m.module));
  for(const im of m.imports){if(im==="Std")continue;ck("topological import "+m.module+" <- "+im,mods.has(im)&&ord.get(im)<ord.get(m.module));}
  if(m.module===a.subject.module){ck("own source unchanged and uncompiled",H.equal(m.source,a.subject.source)&&m.object===null);continue;}
  const p=pool.get(m.module);providers++;bytes+=m.object?.bytes||0;
  ck("current original source "+m.module,p&&H.equal(p.source,m.source));
  ck("current original object "+m.module,p&&H.equal(p.object,m.object));
  ck("current original imports "+m.module,p&&H.equal(p.imports,m.imports));
 }
 ck("63 exact qualified suppliers",providers===63&&bytes===43264552);
 ck("33 complete contracts",C.length===33);
 for(const x of C){const r=input.suppliers[x.source.git_blob],m=mods.get(x.module);
  ck("whole donor identity "+x.qualified_name,typeof r==="string"&&H.equal(H.textPin(r),x.source));
  ck("whole exact donor declaration "+x.qualified_name,r?.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  ck("whole exact donor header "+x.qualified_name,x.full_declaration.startsWith(x.full_header)&&H.equal(H.textPin(x.full_header),x.header_identity));
  ck("donor declaration identity "+x.qualified_name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
  ck("current donor owner "+x.qualified_name,m&&H.equal(m.source,x.source));
 }
 ck("current37 adoption",H.equal(a.current_authority.adoption37,input.adoptionPin));
 ck("actual77 pool",H.equal(a.current_authority.actual77,input.poolPin));
 ck("current980 context",H.equal(a.current_authority.current980,input.contextPin));
 ck("API qualification source immutable",H.equal(input.join.source,a.subject.source)&&H.equal(input.join.driver,a.subject.driver));
 ck("all qualification joins passed",input.join.findings.length===0&&input.join.checks.every(x=>x.ok===true));
 ck("same positive backward row literal",a.own_declarations[0].full_header.includes("(hs : 0<s) (hsQ : s≤Q)")&&a.own_declarations[0].full_header.includes("K (n+(t-p*s))"));
 ck("every original contact witness retained",a.own_declarations[1].full_header.includes("∀ H T Q K : Nat, ∃ n t : Nat,")&&a.own_declarations[1].full_header.includes("Realizes q L threshold (contactCandidate c r profile) K (n+t)"));
 ck("all reserves excluded only earlier rows",a.own_declarations[1].full_header.includes("∀ s : Nat, 0<s → s≤Q → ∀ R : Nat,"));
 return{schema:"P196_CONTACT_CAP_ROOT_PEER_CHECKS_V1",comparisons:out.length,checks:out,findings:out.filter(x=>!x.pass),providers,provider_object_bytes:bytes};
}