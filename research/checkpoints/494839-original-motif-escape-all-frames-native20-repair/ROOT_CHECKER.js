function reviewAllFramesRepairSource(a,d,t,c,s,cl,sourceRaw,driverRaw,providers,pins,H,pending){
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
 eq("one complete public type",t.types.length,1);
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
  eq("every explicit Frame and exponent binder "+n,norm(x.complete_source_type),norm("theorem escape_word_zero_defect_no_outgoing (a b : Frame) (k : Nat) (hNonempty : a.motif ≠ []) (hWord : a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word)) (hZero : centralDefect a = 0) : ¬ Nonempty (MotifEdge a b)"));
  eq("complete imported type with all three hypotheses "+n,norm(x.complete_imported_type),norm("∀ (a b : Frame) (k : Nat), a.motif ≠ [] → a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word) → centralDefect a = 0 → ¬ Nonempty (MotifEdge a b)"));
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
 for(const x of (s.generated_bindings||[])){const raw=sdk.get(x.source.git_blob);check("generated binding whole SDK "+x.qualified_name,typeof raw==="string");if(typeof raw==="string")eq("generated binding command "+x.qualified_name,raw.slice(x.source_start_utf16,x.source_end_utf16),x.complete_generation_command);eq("generated command pin "+x.qualified_name,H.textPin(x.complete_generation_command),x.generation_identity);let ref=s;for(const k of x.structure.contract_path)ref=ref[k];eq("generated structure source "+x.qualified_name,ref.source,x.structure.source);eq("generated structure module "+x.qualified_name,ref.module,x.structure.module);}

 const nodes=new Map(cl.nodes.map(x=>[x.module,x])),byModule=new Map(providers.providers.map(x=>[x.module,x]));
 eq("16 retained qualified parents",cl.nodes.filter(x=>x.status==="ACTUAL155_QUALIFIED_SOURCE_IMPORTED_TYPE_AND_OBJECT").length,16);
 for(const x of cl.nodes){
  eq("whole closure source "+x.module,H.textPin(x.full_source_utf8),x.source);
  eq("literal closure imports "+x.module,imports(x.full_source_utf8),x.imports);
  for(const im of x.imports||[])check("project import closure "+x.module+" -> "+im,!im.startsWith("P196.")||nodes.has(im));
  if(x.module===a.subject.module){eq("own source closure",x.source,a.subject.source);eq("own import list",x.imports,imports(sourceRaw));check("own uncompiled",x.status==="OWN_MEASURED_REPAIR_SOURCE_ONLY_NATIVE_PENDING"&&x.object==null);continue;}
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
function reviewAllFramesRepairDetails(A,D,R,I,Add,H){
 const checks=[],findings=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};
 const eq=(n,a,b)=>ck(n,H.equal(a,b));
 const s=A.subject.full_source_utf8,d=A.subject.full_driver_utf8;
 eq("empty whole-source addition",Add.before,{source_utf8:"",driver_utf8:""});
 eq("whole added source",Add.after.source_utf8,s);eq("whole added driver",Add.after.driver_utf8,d);

 eq("measured source before pin",H.textPin(I.before_full_utf8),I.before);
 eq("repaired source after pin",H.textPin(I.after_full_utf8),I.after);
 eq("current exact repair source",I.after,A.subject.source);
 eq("exact rejected source",I.before.git_blob,"9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c");
 eq("one measured edit",I.regions.length,1);
 const region=I.regions[0];
 eq("exact old failing rewrite",region.before,"      rw [hleft, hmotif, hright, hcenter]");
 eq("exact projection normalization repair",region.after,"      change center = none at hcenter\n      rw [hleft, hmotif, hright, hcenter]");
 eq("unique original region",I.before_full_utf8.split(region.before).length,2);
 eq("whole repair forward",I.before_full_utf8.replace(region.before,region.after),s);
 eq("whole repair reverse",s.replace(region.after,region.before),I.before_full_utf8);
 for(const x of D.declarations){ck("unchanged public or private header "+x.name,I.before_full_utf8.includes(x.full_header));if(x.name!=="frame_reconstruct")ck("other body literal "+x.name,I.before_full_utf8.includes(x.full_declaration));}
 const donors=new Map(R.complete_donor_sources.map(x=>[x.source.git_blob,x]));
 for(const x of donors.values())eq("whole literal donor "+x.module,H.textPin(x.full_source_utf8),x.source);
 for(const x of R.adapters){
  const own=D.declarations.find(y=>y.name===x.name),donor=donors.get(x.donor_source.git_blob);
  eq("literal own adapter "+x.name,x.own,own);
  eq("literal donor range "+x.name,donor.full_source_utf8.slice(x.donor.source_start_utf16,x.donor.source_end_utf16),x.donor.full_declaration);
  eq("unchanged adapter "+x.name,x.own.full_declaration,x.donor.full_declaration);
  eq("adapter does not import private provider "+x.name,x.compiled_dependency,false);
 }
 const full=n=>D.declarations.find(x=>x.name===n).full_declaration;
 ck("literal six-letter escape",full("escapePairs").includes("[17,9,9,10,9,8]"));
 ck("literal true absent center",full("escapeWord").includes("⟨escapePairs, none⟩"));
 for(const term of ["escapePairs.take l","(escapePairs.drop l).take m","escapePairs.drop (l + m * (k + 1))","none"])ck("complete cut-frame field "+term,full("cutFrame").includes(term));
 for(const term of ["congrArg Word.pairs hWord","congrArg Word.center hWord","List.take_left","List.drop_left","hleft, hmotif, hright, hcenter"])ck("literal reconstruction interface "+term,full("frame_reconstruct").includes(term));
 for(const term of ["a.left.length < 7","a.motif.length < 7","k < 7","List.length_pos_iff.mpr hNonempty","Nat.mul_le_mul_left","Nat.mul_le_mul_right"])ck("bounded complete cut indices "+term,full("cut_bounds").includes(term));
 for(const term of ["∀ l m k : Fin 7",".motif ≠ []",".word k.val = escapeWord","centralDefect (cutFrame l.val m.val k.val) = 0","lowCarry (lowCarry 0"," := by\n  decide"])ck("kernel finite proposition retains "+term,full("finite_cut_obstruction").includes(term));
 for(const term of ["path_low e.prefixPath","path_low e.loop","cut_bounds a k hNonempty hWord","← frame_reconstruct a k hWord","htest hNonempty hWord hZero hclosed"])ck("full edge contradiction interface "+term,full("escape_word_zero_defect_no_outgoing").includes(term));
 eq("one original import",s.match(/^import .+$/gm),["import P196.OriginalMotifZeroDefectEntry"]);
 eq("nine private declarations",D.declarations.filter(x=>x.private).length,9);
 return{checks,findings,comparisons:checks.length};
}

function reviewAllFramesRepairRoot(A,D,T,C,S,L,providers,pins,H,R,I,Add,current,diagnostic){
 const a={...A,full_type_packet:{document:A.full_type_packet},complete_public_type_driver:{full_source_utf8:A.complete_public_type_driver}},t={...T,full_driver_utf8:T.whole_driver_utf8},c={...C,whole_suppliers:C.whole_sources};
 const r=reviewAllFramesRepairSource(a,D,t,c,S,L,A.subject.full_source_utf8,A.subject.full_driver_utf8,providers,pins,H,{});
 const add={before:{source_utf8:Add.source_before,driver_utf8:Add.driver_before},after:{source_utf8:Add.source_after,driver_utf8:Add.driver_after}};
 const q=reviewAllFramesRepairDetails(A,D,R,I,add,H);r.checks.push(...q.checks);
 r.checks.push({name:"exact measured diagnostic pin",pass:H.equal(I.measured_stdout,H.textPin(diagnostic))});
 r.checks.push({name:"exact failed record-projection diagnostic",pass:diagnostic.includes("OriginalMotifEscapeAllFrames.lean:88:33")&&diagnostic.includes("tactic 'rewrite' failed")&&diagnostic.includes("hcenter")});
 r.checks.push({name:"fresh repaired source unconsumed",pass:!current.excluded_source_ids.includes(A.subject.source.git_blob)});
 r.schema="P196_ALLFRAMES_REPAIR_ROOT_COMPLETE_PEER_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);return r;
}
