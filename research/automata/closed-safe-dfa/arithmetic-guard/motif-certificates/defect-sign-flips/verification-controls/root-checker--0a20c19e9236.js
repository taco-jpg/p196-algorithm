function checkDefectSignFlip(d,H){
const results=[],ok=(name,condition)=>results.push({name,ok:!!condition}),eq=(a,b)=>H.equal(a,b),compact=s=>s.replace(/\s+/g,"");
const pin=(name,raw,p)=>ok(name,eq(H.textPin(raw),p));
pin("source identity",d.source.raw,d.source.pin);pin("driver identity",d.driver.raw,d.driver.pin);
ok("one direct import",eq([...d.source.raw.matchAll(/^import (\S+)/gm)].map(x=>x[1]),["P196.OriginalMotifCarryCoefficient"]));
ok("own declaration counts",d.declarations.length===7&&d.declarations.filter(x=>!x.private).length===1);
for(const r of d.declarations){ok(r.name+" exact declaration",d.source.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);pin(r.name+" header",r.full_header,r.header_identity);pin(r.name+" body",r.full_declaration,r.declaration_identity);ok(r.name+" header is literal prefix",r.full_declaration.startsWith(r.full_header));}
const pub=d.declarations.find(x=>!x.private),ty=d.types[0];
ok("one complete type",d.types.length===1);ok("full imported type matches source",compact(pub.full_header.slice(pub.full_header.indexOf(":")+1))===compact(ty.complete_imported_type));
ok("complete driver example",d.driver.raw.slice(ty.driver_start_utf16,ty.driver_end_utf16)===ty.complete_imported_example);pin("driver example hash",ty.complete_imported_example,ty.example_identity);
const aud=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
ok("one ordered source audit",eq(aud(d.source.raw),[ty.qualified_name]));ok("one ordered driver audit",eq(aud(d.driver.raw),[ty.qualified_name]));
ok("Ready and stepWord namespace explicitly opened",d.source.raw.includes("open Agent104.DFASafety.FinitePrefixCertificate\n")&&d.driver.raw.includes("open Agent104.DFASafety.FinitePrefixCertificate\n"));
for(const ch of d.inverse.changes){pin(ch.kind+" before identity",ch.full_before_utf8,ch.before);pin(ch.kind+" after identity",ch.full_after_utf8,ch.after);ok(ch.kind+" complete inverse",ch.full_after_utf8.replace(ch.inverse.old_text,ch.inverse.new_text)===ch.full_before_utf8);}
const nodes=d.closure.nodes,modules=new Set(nodes.map(x=>x.module));
ok("closure exact size",nodes.length===17&&modules.size===17);ok("one own uncompiled node",nodes.filter(x=>x.status==="OWN_SOURCE_ONLY_UNCOMPILED").length===1);
for(const n of nodes){pin(n.module+" full source",n.full_source_utf8,n.source);ok(n.module+" exact imports",eq([...n.full_source_utf8.matchAll(/^import (\S+)/gm)].map(x=>x[1]),n.imports));
if(n.qualification){const p=n.qualification.path;ok(n.module+" nonnegative row",p[0]==="providers"&&Number.isInteger(p[1])&&p[1]>=0);const r=d.providers.providers[p[1]];ok(n.module+" current module",r?.module===n.module);ok(n.module+" exact current source",eq(r?.source,n.source));ok(n.module+" exact current object",eq(r?.object,n.object));ok(n.module+" correct authority",eq(n.qualification.authority,d.authority.providers));}
else ok(n.module+" own source",n.source.git_blob===d.source.pin.git_blob&&n.object===null);
}
for(const e of d.closure.edges){ok(e.from+" -> "+e.to+" imported",nodes.find(x=>x.module===e.from)?.imports.includes(e.to));ok(e.from+" -> "+e.to+" topological",d.closure.topological_order.indexOf(e.to)<d.closure.topological_order.indexOf(e.from));}
for(const w of d.contracts.whole_sources){pin(w.module+" whole contract owner",w.full_source_utf8,w.source);const p=w.current_qualification.path;ok(w.module+" owner locator",p[1]>=0&&d.providers.providers[p[1]]?.module===w.module&&eq(d.providers.providers[p[1]]?.source,w.source));}
for(const r of d.contracts.contracts){const w=d.contracts.whole_sources.find(x=>x.module===r.module);ok(r.qualified_name+" declaration slice",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);pin(r.qualified_name+" header identity",r.full_header,r.header_identity);pin(r.qualified_name+" body identity",r.full_declaration,r.declaration_identity);ok(r.qualified_name+" exact qualification",eq(r.current_qualification,w.current_qualification));ok(r.qualified_name+" public import",r.private===false);}
for(const w of d.sdk.whole_sources)pin(w.module+" official whole source",w.full_source_utf8,w.source);
for(const r of d.sdk.contracts){const w=d.sdk.whole_sources.find(x=>x.source.git_blob===r.source.git_blob);ok(r.qualified_name+" SDK declaration slice",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);pin(r.qualified_name+" SDK header identity",r.full_header,r.header_identity);pin(r.qualified_name+" SDK body identity",r.full_declaration,r.declaration_identity);}
ok("required complete concrete edge fields",["overflow := 0","port := port","finish := finish","prefixPath := hp","loop := hl","suffix := hs","change Terminal finish (some 0)","left_layout := rfl","bridge_layout := rfl","right_layout := rfl","center_layout := rfl"].every(x=>d.source.raw.includes(x)));
ok("all exponent theorem uses original public soundness",d.source.raw.includes("motif_edge_sound edge k"));
ok("no proof bypass tokens",!/(^|\n)\s*(axiom|sorry|admit)\b|native_decide|unsafe/.test(d.source.raw));
return{schema:"P196_DEFECT_SIGN_FLIP_STATIC_CHECKS_V1",comparisons:results.length,findings:results.filter(x=>!x.ok),results,source_execution:false,driver_execution:false,arithmetic_grid_execution:false};
}

function rootReviewDefectSignFlip(d,H){
 const r=checkDefectSignFlip(d,H),ok=(name,condition)=>r.results.push({name:"ROOT "+name,ok:!!condition}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 for(const [name,w]of Object.entries(d.payloads))eq("whole payload "+name,H.textPin(w.raw),w.pin);
 eq("complete API source",d.API.subject.source,d.source.pin);eq("complete API driver",d.API.subject.driver,d.driver.pin);
 eq("all own declarations",d.API.own_declarations,d.declarations);eq("all full public types",d.API.public_types,d.types);
 eq("exact one public type",d.types.length,1);eq("complete driver in type packet",d.payloads["FULL_TYPES.json"].data.whole_driver_utf8,d.driver.raw);
 ok("unconsumed fresh source",!d.current.excluded_source_ids.includes(d.source.pin.git_blob));
 const edge=d.declarations.find(x=>x.name==="edge").full_declaration;
 for(const field of ["overflow","port","finish","outLeft","outMotif","outRight","bridge","added","leftAdded","rightAdded","added_split","start_valid","prefixPath","loop","suffix","terminal","left_layout","bridge_layout","right_layout","center_layout"])ok("complete original edge field "+field,new RegExp("\\b"+field+"\\s*:=").test(edge));
 const expected={input:"⟨[2,10], [6,12], [7,2], some 0⟩",output:"⟨[5,0], [14,4], [15,4], some 0⟩",port:"⟨0,1,0,-1,true⟩",middle:"⟨0,0,1,-1,true⟩",finish:"⟨0,0,0,-1,true⟩"};
 for(const[n,v]of Object.entries(expected))ok("exact concrete "+n,d.declarations.find(x=>x.name===n).full_declaration.endsWith(":= "+v));
 ok("six supplied transitions",edge.match(/: Transition /g).length===6);
 ok("six exact emitted coefficients",edge.match(/: emit /g).length===6);
 ok("closed arithmetic decisions only ordinary decide",!d.source.raw.includes("native_decide")&&!d.driver.raw.includes("native_decide"));
 ok("all-exponent semantic conclusion retained",d.types[0].complete_imported_type.includes("∀ k : Nat, Ready (a.word k) ∧ stepWord (a.word k) = b.word k"));
 ok("both exact signed defects retained",d.types[0].complete_imported_type.includes("centralDefect a = -69201 ∧ centralDefect b = 851499"));
 ok("qualified original soundness direct",d.source.raw.includes("motif_edge_sound edge k"));
 ok("no return or actual-entry premise inserted",!d.types[0].complete_imported_type.includes("orbit196")&&!d.types[0].complete_imported_type.includes("hreturn"));
 r.comparisons=r.results.length;r.findings=r.results.filter(x=>!x.ok);r.schema="P196_DEFECT_SIGN_FLIP_ROOT_STATIC_REVIEW_V1";return r;
}