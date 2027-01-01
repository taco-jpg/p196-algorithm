function checkCofinalCapPeer(input,H){
const checks=[];function ck(label,ok,detail=null){checks.push({label,pass:!!ok,detail});}
const a=input.api,s=input.source,d=input.driver,cs=input.closure,contracts=input.contracts.contracts;
ck("whole source identity",H.equal(H.textPin(s),a.subject.source));
ck("whole driver identity",H.equal(H.textPin(d),a.subject.driver));
ck("API embeds whole source",a.whole_source_utf8===s);
ck("API embeds whole driver",a.complete_public_type_driver.whole_utf8===d);
ck("source is original target",a.subject.module==="P196.CarrySwitchOriginalCofinalCapOrbit");
const starts=[...s.matchAll(/^(?:(private)\s+)?(?:(noncomputable)\s+)?(def|theorem|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
ck("all ten declarations accounted",starts.length===10&&a.own_declarations.length===10);
for(let i=0;i<a.own_declarations.length;i++){
const x=a.own_declarations[i],m=starts[i];
ck("declaration start "+x.name,m?.index===x.source_start_utf16&&m?.[4]===x.name);
ck("declaration full span "+x.name,s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
ck("declaration full identity "+x.name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
ck("declaration complete header "+x.name,x.full_declaration.startsWith(x.full_header)&&H.equal(H.textPin(x.full_header),x.header_identity));
ck("declaration visibility "+x.name,(m?.[1]==="private") === (x.visibility==="private"));
ck("declaration source pin "+x.name,H.equal(x.source,a.subject.source));
}
ck("eight private two public",a.own_declarations.filter(x=>x.visibility==="private").length===8&&a.public_types.length===2);
const sourceAudits=[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>a.subject.namespace+"."+m[1]);
const driverAudits=[...d.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
ck("source ordered audits",H.equal(sourceAudits,a.ordered_audits));
ck("driver ordered audits",H.equal(driverAudits,a.ordered_audits));
ck("two full examples only",[...d.matchAll(/^example\b/gm)].length===2);
for(const p of a.public_types){
 const x=a.own_declarations[p.source_declaration_index],ex=d.slice(p.driver_example_start_utf16,p.driver_example_end_utf16);
 ck("public full header "+p.name,x.full_header===p.complete_source_header&&p.complete_source_type===p.complete_source_header);
 ck("public driver full span "+p.name,ex===p.complete_imported_example&&H.equal(H.textPin(ex),p.imported_example_identity));
 const expected="example"+p.complete_source_header.slice(("theorem "+p.name).length);
 ck("complete independent imported type "+p.name,ex.slice(0,ex.indexOf(":=")).trimEnd()===expected);
 ck("public visibility "+p.name,x.visibility==="public"&&x.kind==="theorem");
 ck("public audit "+p.name,p.ordered_qualified_audit===p.qualified_name);
 ck("public source driver pins "+p.name,H.equal(p.source,a.subject.source)&&H.equal(p.driver,a.subject.driver));
}
const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ck("no proof holes custom axioms or native shortcut",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(code));
ck("one exact own import",H.equal([...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalPersistentCapOrbit"]));
ck("driver exact subject import",H.equal([...d.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),[a.subject.module]));
const current=new Map(input.actual59.providers.map(p=>[p.module,p])),mods=new Map(cs.modules.map(m=>[m.module,m]));
ck("47 unique modules",mods.size===47&&cs.modules.length===47);
ck("47 unique topology entries",cs.topological_order.length===47&&new Set(cs.topological_order).size===47);
const order=new Map(cs.topological_order.map((m,i)=>[m,i]));let qualified=0,pending=0,objectBytes=0;
for(const m of cs.modules){
 ck("topology member "+m.module,order.has(m.module));
 for(const im of m.imports){if(im==="Std")continue;ck("dependency precedes "+m.module+" <- "+im,mods.has(im)&&order.get(im)<order.get(m.module));}
 if(m.status==="QUALIFIED_SAVED_PROVIDER"){
 const p=current.get(m.module);qualified++;objectBytes+=m.object.bytes;
 ck("qualified source "+m.module,p&&H.equal(m.source,p.source));
 ck("qualified object "+m.module,p&&H.equal(m.object,p.object));
 ck("qualified imports "+m.module,p&&H.equal(m.imports,p.imports));
 }else{pending++;ck("pending has no object "+m.module,m.object===null);}
}
ck("44 qualified and three pending including self",qualified===44&&pending===3);
ck("qualified object sum",objectBytes===a.counts.qualified_provider_object_bytes);
ck("25 complete defining contracts",contracts.length===25);
for(const x of contracts){
 const raw=input.suppliers[x.source.git_blob],owner=mods.get(x.module);
 ck("whole supplier pin "+x.qualified_name,typeof raw==="string"&&H.equal(H.textPin(raw),x.source));
 ck("contract exact full span "+x.qualified_name,raw?.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
 ck("contract header identity "+x.qualified_name,x.full_declaration.startsWith(x.full_header)&&H.equal(H.textPin(x.full_header),x.header_identity));
 ck("contract declaration identity "+x.qualified_name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
 ck("contract current owner "+x.qualified_name,owner&&H.equal(owner.source,x.source));
}
const credit=contracts.find(x=>x.qualified_name.endsWith(".cluster_finite_run_cap"));
const local=a.own_declarations.find(x=>x.name==="cluster_finite_run_cap");
ck("credited cap helper literal whole copy",credit?.full_declaration===local?.full_declaration&&credit.visibility==="private");
ck("positive-time fallback",a.own_declarations[0].full_declaration.includes("then Classical.choose h else 1"));
ck("original deterministic successor",a.own_declarations[1].full_declaration.includes("iterate profileSuccessor (positiveCapReturnTime k v c) c"));
ck("strict clock exposed",a.public_types[0].complete_source_header.includes("r<s → times r<times s"));
ck("exact original orbit exposed",a.public_types[0].complete_source_header.includes("iterate profileSuccessor (times s) d"));
ck("same selected cap exposed",a.public_types[0].complete_source_header.includes("FiniteRunCap (iterate G s (iterate profileSuccessor a d)) k v"));
ck("explicit cofinal return premise",a.public_types[1].complete_source_header.includes("(hReturns : ∀ K : Nat, ∃ j : Nat, K≤j ∧"));
ck("explicit same cap maximum",a.public_types[1].complete_source_header.includes("FiniteRunCap u k v → rank u≤rank d"));
for(const f of input.inverse.files){
 ck("addition before absent "+f.path,f.before===null);
 ck("addition full identity "+f.path,H.equal(H.textPin(f.whole_after_utf8),f.after));
 ck("addition is literal subject "+f.path,f.whole_after_utf8===s||f.whole_after_utf8===d);
}
ck("exactly two new subject files",input.inverse.files.length===2);
return{schema:"P196_COFINAL_CAP_ROOT_DISTINCT_CHECKS_V1",checks,total:checks.length,failures:checks.filter(x=>!x.pass),qualified_modules:qualified,pending_modules:pending,object_bytes:objectBytes};
}