function verifyUpperSeventh(input,texts,G,H){
const checks=[];const check=(name,ok,details)=>checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});
const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
for(const r of input.payloads){const p=G.textPin(texts[r.role]);check("complete body "+r.role,same(p,r.pin));}
const s=texts.source,a=JSON.parse(texts.api),d=JSON.parse(texts.dependencies),pa=JSON.parse(texts.parent_api),pd=JSON.parse(texts.parent_dependencies),map=JSON.parse(texts.actual625_map),req=JSON.parse(texts.required105);
check("single direct import",s.split("\n").filter(x=>/^import /.test(x)).join("\n")==="import P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile");
check("exact module",a.module===input.module&&d.target===input.module);
check("source exact",same(a.source,input.payloads.find(x=>x.role==="source").pin)&&same(d.source,a.source));
check("source only status",a.status==="SOURCE_ONLY_UNCOMPILED_PENDING_SEVENTH"&&a.native.accepted===false&&a.native.compile===null);
check("own declaration count",a.own_declarations.length===16);check("public endpoints two",a.public_endpoints.length===2);
for(const x of a.own_declarations){check("own exact span "+x.name,s.slice(x.start_utf16,x.end_utf16)===x.text);check("own header "+x.name,s.slice(x.start_utf16,x.type_end_utf16).trimEnd()===x.header);check("own complete hash "+x.name,same(G.textPin(x.text),x.pin));check("own header hash "+x.name,same(G.textPin(x.header),x.header_pin));}
for(const p of a.complete_provider_sources){const body=texts["provider_"+p.key];check("full provider "+p.key,!!body&&same(G.textPin(body),p.pin));}
for(const x of a.supplier_spans){const body=texts["provider_"+x.provider_key];check("supplier exact complete "+x.provider_key+"."+x.name,body.slice(x.start_utf16,x.end_utf16)===x.text);check("supplier header "+x.provider_key+"."+x.name,body.slice(x.start_utf16,x.type_end_utf16).trimEnd()===x.header);check("supplier hash "+x.provider_key+"."+x.name,same(G.textPin(x.text),x.pin));}
check("complete inherited suppliers",same(a.supplier_spans.slice(8),pa.supplier_spans));
check("complete inherited private bindings",same(a.inherited_complete_private_macro_bindings,pa.complete_private_macro_bindings));
for(const b of a.private_macro_bindings){const own=a.own_declarations.find(x=>x.name===b.macro),target=pa.own_declarations.find(x=>x.name===(b.projection?"SeventhTrace":b.qualified_declaration.split(".").pop()));check("private target "+b.macro,!!target&&target.private&&same(b.declaration.pin,target.pin));check("private source name "+b.macro,own.text.includes("\x60"+b.module)&&own.text.includes("\x60"+(b.projection?b.projection.private_base_name:b.qualified_declaration))&&(!b.projection||own.text.includes('.str "'+b.projection.field+'"')));}
for(const b of a.private_macro_bindings.filter(x=>x.projection)){const f=b.projection,provider=texts.provider_pending_Seventh;check("complete generated projection type "+f.field,provider.slice(f.start_utf16,f.end_utf16)===f.text&&same(G.textPin(f.text),f.pin));check("generated projection name "+f.field,b.qualified_declaration===f.private_base_name+"."+f.field&&f.generated_projection_name===b.qualified_declaration&&b.declaration.name==="SeventhTrace"&&b.declaration.private===true);}
check("six generated projection aliases",a.private_macro_bindings.filter(x=>x.projection).length===6&&a.private_macro_bindings.length===12);
check("no imported private dot projection",!(/\btr\.(low_bound|high_bound|low|high|odd9|even10)\b/.test(s)));
const prior=JSON.parse(texts.source01_api);for(const d of prior.own_declarations.filter(x=>x.kind==="theorem"))check("unchanged theorem statement "+d.name,a.own_declarations.find(x=>x.name===d.name)?.header===d.header);
check("same actual index contract",same(a.actual_index_contract,pa.actual_index_contract));
check("accepted625 map count",Object.keys(map).length===625);check("required105 count",Object.keys(d.complete_required105_records).length===105&&req.count===105);
for(const [name,record] of Object.entries(d.complete_required105_records)){check("required parent record "+name,same(record,pd.complete_required105_records[name]));check("actual625 record "+name,same(record,map[name]));check("required source record "+name,same(record,req.records[name]));}
check("no fabricated successor",d.pending_provider.compiled_object===null&&d.pending_provider.actual_input_map_containing_provider===null&&d.pending_provider.actual_native_acceptance===null);
check("logical107",d.logical_counts.accepted_base===105&&d.logical_counts.pending_Seventh===1&&d.logical_counts.new_target===1&&d.logical_counts.total===107);
const clean=s.replace(/\/\*[\s\S]*?\*\//g,"").replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no proof holes or unsafe declaration",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean)));
check("no unprovided tactic by_contra",!(/\bby_contra\b/.test(clean)));
for(const ep of a.public_endpoints){const hd=ep.header;check("same k R returning history "+ep.name,hd.includes("(hk : 0<k)")&&hd.includes("ReturningRightCaps (304*k) R"));check("width and actual suffix "+ep.name,["7≤(R 0).length","capCell k R 9 4=6","capCell k R 9 3=10","capCell k R 9 2=10","capCell k R 9 1=6","capCell k R 9 5=10"].every(x=>hd.includes(x)));check("axiom endpoint requested "+ep.name,s.includes("#print axioms "+ep.name));}
const scalar=JSON.parse(texts.scalar_result),weak=JSON.parse(texts.weak14_result);
check("original scalar full enumeration",scalar.assignments===1216||scalar.rows?.length===1216);
check("weaker fourteen full enumeration",weak.assignments===152&&weak.rows.length===152&&weak.failures.length===0&&weak.selected===40);
check("weaker fourteen no fifth premise",JSON.parse(texts.weak14_input).no_fifth_cell_assumption===true);
return{schema:"p196.e8.upper-seventh-source-static-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_STATIC_UNCOMPILED":"FAIL",source:a.source,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,proof_status:"No Lean run performed; direct Seventh provider remains uncompiled."};
}
