function(){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
const h=load("RootLeftSuccessorSourceHandoff"),p=load("RootLeftSuccessorSourcePacket"),a=load("RootLeftSuccessorAPI"),d=load("RootLeftSuccessorDependencies"),m=load("RootLeftSuccessorCropMap"),rt=load("RootLeftSuccessorRuntime"),iv=load("RootLeftSuccessorInverses"),bag=load("RootLeftPairInputBag"),checks=[],notes=[];
const eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));
const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
const pin=(text,q,name)=>ck(name,eq(G.textPin(text),{git_blob:q.git_blob,sha256:q.sha256,bytes:q.bytes}));
ck("two exact targets/six endpoints",eq(a.target_order,h.sources.map(s=>s.module))&&eq(a.endpoint_counts,[3,3])&&a.endpoint_count===6&&p.target_count===2);
ck("103 logical modules",d.logical_module_count===103&&d.logical_order.length===103&&new Set(d.logical_order).size===103);
ck("100 complete original records",Object.keys(d.complete_accepted_original_records).length===100);
ck("623 admitted Crop records preserved",Object.keys(m).length===623);
for(const[n,v]of Object.entries(d.complete_accepted_original_records))ck("original record "+n,eq(v,m[n]));
ck("LEFT input only",d.left_predecessor.source.git_blob==="462427e9b1f1f8bb34810521ed97169e464eb67e"&&d.left_predecessor.selected_as_compile_target===false&&d.left_predecessor.compile_requested===false&&d.left_predecessor.replay_requested===false);
ck("LEFT no invented object",d.left_predecessor.accepted_object===null&&d.left_predecessor.root_native_acceptance===null);
ck("ordered source imports",eq(h.sources[0].imports,[d.left_predecessor.module])&&eq(h.sources[1].imports,[h.sources[0].module]));
let own=0,pub=0,supp=0,aliases=0;
for(let i=0;i<2;i++){
 const md=a.modules[i],s=bag[h.sources[i].source.git_blob].text;
 ck("complete component API "+md.module,eq(md,JSON.parse(bag[h.current_module_APIs[i].git_blob].text)));
 pin(s,h.sources[i].source,"source pin "+md.module);
 ck("no placeholders or new axioms "+md.module,!/\b(?:sorry|admit)\b|^\s*(?:axiom|opaque)\s/m.test(s));
 for(const v of md.declarations){
  own++;ck("own definition "+md.module+"."+v.name,s.slice(v.start_utf16,v.end_utf16).trimEnd()===v.definition);
  ck("own header "+md.module+"."+v.name,s.slice(v.start_utf16,v.start_utf16+v.header.length)===v.header);
  pin(v.definition,v.definition_pin,"own definition hash "+v.name);pin(v.header,v.header_pin,"own header hash "+v.name);
  if(v.type_end_utf16!==v.start_utf16+v.header.length)notes.push({module:md.module,name:v.name,recorded_end:v.type_end_utf16,exact_end:v.start_utf16+v.header.length,trailing:s.slice(v.start_utf16+v.header.length,v.type_end_utf16)});
 }
 for(const t of md.public_types){pub++;const v=md.declarations.find(v=>md.namespace+"."+v.name===t.name);ck("public type "+t.name,!!v&&!v.private&&v.header===t.type);pin(t.type,t.type_pin,"public type hash "+t.name);ck("same return premise "+t.name,t.type.includes("(hk : 0<k)")&&t.type.includes("EightBulkMass.ReturningRightCaps (304*k) R"));}
 for(const v of md.complete_supplier_declarations){supp++;const s=bag[v.source.git_blob]?.text;ck("supplier body "+v.qualified_name,typeof s==="string"&&s.slice(v.start_utf16,v.end_utf16).trimEnd()===v.definition);ck("supplier header "+v.qualified_name,s.slice(v.start_utf16,v.start_utf16+v.header.length)===v.header);pin(v.definition,v.definition_pin,"supplier body hash "+v.qualified_name);pin(v.header,v.header_pin,"supplier header hash "+v.qualified_name);}
 for(const v of md.private_aliases){aliases++;ck("alias literal block "+v.token,s.slice(v.start_utf16,v.end_utf16).trimEnd()===v.definition);ck("alias complete supplier "+v.token,md.complete_supplier_declarations.some(x=>x.qualified_name===v.target&&x.source.git_blob===v.source.git_blob&&x.definition_pin.git_blob===v.complete_definition_pin.git_blob));}
}
ck("12/6/89/14 exact counts",own===12&&pub===6&&supp===89&&aliases===14);
for(const t of iv.json_transforms){
 const before=JSON.parse(bag[t.before_pin.git_blob].text),after=JSON.parse(bag[t.after_pin.git_blob].text),f=JSON.parse(JSON.stringify(before)),b=JSON.parse(JSON.stringify(after));
 ck("unique inverse roots "+t.label,new Set(t.groups.map(x=>x.root)).size===t.groups.length);
 for(const g of t.groups){ck("exact old root "+t.label+"/"+g.root,Object.hasOwn(before,g.root)===g.before_exists&&(!g.before_exists||eq(before[g.root],g.before)));ck("exact new root "+t.label+"/"+g.root,Object.hasOwn(after,g.root)===g.after_exists&&(!g.after_exists||eq(after[g.root],g.after)));if(g.after_exists)f[g.root]=g.after;else delete f[g.root];if(g.before_exists)b[g.root]=g.before;else delete b[g.root];}
 ck("forward complete "+t.label,eq(f,after));ck("reverse complete "+t.label,eq(b,before));
 const order=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
 pin(JSON.stringify(order(f,t.after_root_order),null,2)+"\n",t.after_pin,"forward bytes "+t.label);
 pin(JSON.stringify(order(b,t.before_root_order),null,2)+"\n",t.before_pin,"reverse bytes "+t.label);
}
for(const k of ["LEFT_root_native_acceptance","LEFT_original_passed_target_receipt","LEFT_original_object","LEFT_complete_accepted_record","compatible_input_admission","compatible_input_map","compatible_input_intake","compatible_input_plan","compatible_input_transport_manifest","compatible_input_physical_paths","new_source_plan","new_preparer_controls","new_actual_source_freeze","new_native_result"])ck("runtime null "+k,rt[k]===null);
ck("zero runtime actions",Object.values(a.actions).every(x=>x===0));
ck("no new accepted result",a.current_native_result===null&&p.newly_accepted_endpoints===0&&p.accepted_object_union_created===false);
ck("fresh full closure",load("RootLeftSuccessorFreshWhole").failures.length===0&&load("RootLeftSuccessorFreshWhole").additions.length===63);
return{schema:"p196.e8.left-successor-pair.root-independent-checks.v1",status:"PASS",checks,check_count:checks.length,failures:[],counts:{own,pub,supp,aliases,original_records:100},span_qualifications:notes,source_edits:0,native_calls:0,accepted_reproof:0};
}
