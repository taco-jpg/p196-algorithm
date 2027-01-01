function checkActualPositive(I,H){
const checks=[];const check=(name,ok)=>{checks.push({name,ok:!!ok});};
const p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const eq=(a,b)=>!!a&&!!b&&H.equal(p(a),p(b)), api=I.api, s=I.source,d=I.driver;
check("source pin",eq(H.textPin(s),api.subject.source));
check("driver pin",eq(H.textPin(d),api.subject.driver));
check("complete source",s===api.whole_source_utf8);
check("complete driver",d===api.complete_public_type_driver.whole_utf8);
check("two own declarations",api.own_declarations.length===2);
check("one full public type",api.public_types.length===1);
check("one source audit",(s.match(/^#print axioms /gm)||[]).length===1);
check("one imported audit",(d.match(/^#print axioms /gm)||[]).length===1);
check("no proof placeholders",!/\b(?:axiom|sorry|admit|native_decide)\b/.test(s+"\n"+d));
for(const x of api.own_declarations){
check(x.name+" full body",s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
check(x.name+" full header",s.slice(x.source_header_start_utf16,x.source_header_end_utf16)===x.full_header);
check(x.name+" body pin",eq(H.textPin(x.full_declaration),x.declaration_identity));
check(x.name+" header pin",eq(H.textPin(x.full_header),x.header_identity));
}
for(const x of api.public_types){
check(x.name+" imported complete example",d.slice(x.driver_start_utf16,x.driver_end_utf16)===x.full_imported_example);
check(x.name+" type pin",eq(H.textPin(x.full_type),x.type_identity));
check(x.name+" example pin",eq(H.textPin(x.full_imported_example),x.example_identity));
check(x.name+" explicit binders",H.equal(x.explicit_arguments,["q","L","threshold","ha","c","hc"]));
check(x.name+" exact theorem application",x.full_imported_example.endsWith("@"+x.qualified_name));
check(x.name+" no extra LowBound or greatest premise",!/\b(?:LowBound|GreatestActual)\b/.test(x.full_type));
}
for(const x of api.direct_defining_contracts.contracts){
const f=I.suppliers.find(z=>z.source.git_blob===x.source.git_blob);
check(x.qualified_name+" owner file",!!f&&eq(H.textPin(f.raw),x.source));
check(x.qualified_name+" full defining declaration",!!f&&f.raw.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
check(x.qualified_name+" full header",!!f&&f.raw.slice(x.source_header_start_utf16,x.source_header_end_utf16)===x.full_header);
check(x.qualified_name+" body identity",eq(H.textPin(x.full_declaration),x.declaration_identity));
check(x.qualified_name+" header identity",eq(H.textPin(x.full_header),x.header_identity));
}
const oldStock=api.direct_defining_contracts.contracts.find(x=>x.name==="stockLengths"),cur=I.qualification.stockLengths_current_contract;
check("same stockLengths body on fresh lineage",oldStock.full_declaration===cur.full_declaration);
check("fresh lineage exact defining body",I.currentLineage.slice(cur.source_start_utf16,cur.source_end_utf16)===cur.full_declaration);
check("fresh lineage source identity",eq(H.textPin(I.currentLineage),cur.source));
const cone=I.qualification.source_closure,mods=cone.modules,by=new Map(mods.map(x=>[x.module,x])),order=cone.topological_order;
check("48 unique cone modules",mods.length===48&&by.size===48);
check("topological cone coverage",order.length===48&&new Set(order).size===48&&order.every(m=>by.has(m)));
let qualified=0,pending=0,own=0;
for(const m of mods){
const row=I.providers.find(x=>x.module===m.module);
if(row){qualified++;check(m.module+" actual provider identity",eq(m.source,row.source)&&eq(m.object,row.object));}
else if(m.module===api.subject.module){own++;check("own cone identity",eq(m.source,api.subject.source)&&m.object===null);}
else {pending++;check(m.module+" selected pending identity",m.object===null&&((m.module==="P196.CarrySwitchStockLineage"&&eq(m.source,cur.source))||(m.module==="P196.CarrySwitchOriginalStockMass"&&m.source.git_blob==="1a9297c9c1cb988cff13c18b2649de3e1b1bf42f")));}
for(const imp of m.imports)check(m.module+" import "+imp,imp==="Std"||(by.has(imp)&&order.indexOf(imp)<order.indexOf(m.module)));
const f=I.suppliers.find(x=>x.source.git_blob===m.source.git_blob);
if(f)check(m.module+" literal project imports",H.equal((f.raw.match(/^import\s+\S+/gm)||[]).map(x=>x.replace(/^import\s+/,"")),m.imports));
}
check("current cone qualification totals",qualified===45&&pending===2&&own===1);
check("actual50 provider union",I.providers.length===50&&new Set(I.providers.map(x=>x.module)).size===50);
check("private none case definitional contradiction",s.includes("change 1 + N152CarrySeparation.CarrySwitchProfileFragments.rank ps = 0 at hz\n          omega"));
check("constant finite total from same markedPattern",s.includes("let finiteTotal := fixedFiniteTotal (markedPattern c.1.1 c.2)"));
check("late witness reserve is8F+9",s.includes("obtain ⟨n,hn,hControl,hCoordinates⟩ := hc (8*finiteTotal+9)"));
check("same original stock mass call",s.includes("q L threshold c (8*finiteTotal+9) n hReal"));
check("correct global width lower bound",s.includes("DecimalWidthGrowth.width_lower_bound q L n ha")&&!s.includes("FoldedDecimal.DecimalWidthGrowth"));
check("exact original lower bound normalization",s.includes("change n+4*L ≤ 4*fullWidth q L n+4 at hWidth"));
return{schema:"P196_ROOT_ACTUAL_POSITIVE_STATIC_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(x=>!x.ok)};
}