function verifyHead46Source(I,H,G){
const checks=[],ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const A=I.api.json,P=I.packet.json,D=I.dependencies.json,S=I.source.text;
const pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
for(const[name,x]of Object.entries(I))if(x?.pin&&x?.text)ck("complete-text:"+name,eq(G.textPin(x.text),x.pin),x.pin);
ck("selected-source",eq(A.source,I.source.pin)&&eq(P.sources[0].source,I.source.pin)&&P.target_count===1&&P.public_endpoint_count===2);
const imports=[...S.matchAll(/^import (P196\.\S+)$/gm)].map(m=>m[1]);
ck("direct-imports",eq(imports,A.imports)&&eq(imports,P.sources[0].imports)&&imports.length===2);
ck("namespace",S.includes("namespace "+A.namespace)&&S.includes("end "+A.namespace)&&A.namespace===P.sources[0].namespace);
const opts=[...S.matchAll(/^set_option .+$/gm)].map(x=>x[0]);ck("exact-options",eq(opts,P.sources[0].options)&&eq(opts,A.options));
const declared=[...S.matchAll(/^(private )?(theorem|def|abbrev|macro) ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[3],private:!!m[1],kind:m[2],start:m.index}));
ck("complete-four-declarations",declared.length===4&&eq(declared.map(x=>x.name),A.declarations.map(x=>x.name)));
function span(label,x,source){
 ck(label+":source-slice",source.slice(x.start_utf16,x.type_end_utf16)===x.header&&source.slice(x.start_utf16,x.end_utf16)===x.definition);
 ck(label+":type-pin",eq(G.textPin(x.header),x.header_pin));
 ck(label+":body-pin",eq(G.textPin(x.definition),x.definition_pin));
 ck(label+":real-declaration",new RegExp("^(?:private )?"+x.kind+"\\s+"+(x.kind==="macro"?"\\\"":"")+x.name).test(x.header));
}
for(const x of A.declarations){span("own:"+x.name,x,S);ck("own:"+x.name+":independent-start",declared.some(y=>y.name===x.name&&y.start===x.start_utf16&&y.private===x.private&&y.kind===x.kind));ck("own:"+x.name+":complete-proposition-delimiter",S.slice(x.type_end_utf16,x.type_end_utf16+6)===" := by");}
ck("public-two-exact",eq(A.public_endpoints,P.sources[0].endpoints)&&A.declarations.filter(x=>!x.private).length===2);
for(const x of A.public_endpoints){const short=x.name.split(".").pop(),decl=A.declarations.find(d=>d.name===short);ck("public:"+short,!!decl&&!decl.private&&decl.header===x.complete_type&&eq(G.textPin(x.complete_type),x.type_pin));}
const prints=[...S.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);ck("print-order",eq(prints,A.public_endpoints.map(x=>x.name.split(".").pop()))&&prints.length===2);
ck("no-proof-placeholder-or-unjustified-new-axiom",!/^\s*(?:sorry|admit|axiom|opaque)\b/m.test(S)&&!S.includes("native_decide")&&!S.includes("implemented_by"));
for(const x of A.supplier_declarations){const z=I.suppliers[x.source.git_blob];ck("supplier:"+x.module+":"+x.name+":whole-source",!!z&&eq(z.pin,x.source));if(z)span("supplier:"+x.module+":"+x.name,x,z.text);}
ck("supplier-count",A.supplier_declarations.length===21);
for(const x of A.exact_private_alias_bindings){
 const z=I.suppliers[x.definition.source.git_blob],v=I.suppliers[x.provider_source.git_blob];
 ck("alias:"+x.alias+":whole-source",!!z&&!!v&&eq(v.pin,x.provider_source));
 if(z)span("alias:"+x.alias,x.definition,z.text);
 if(v)span("alias-target:"+x.alias,x.complete_provider_declaration,v.text);
 ck("alias:"+x.alias+":exact-private-ident",x.definition.definition.includes("Lean.mkPrivateNameCore")&&x.definition.definition.includes("`"+x.provider_module)&&x.definition.definition.includes("`"+x.qualified_private_name)&&x.complete_provider_declaration.private===true&&x.complete_provider_declaration.module===x.provider_module&&x.complete_provider_declaration.name===x.qualified_private_name.split(".").pop());
}
ck("alias-count",A.exact_private_alias_bindings.length===7&&A.inherited_macro_declarations.length===7);
const iv=I.inverse.json,old=I.draft.text;let cur=old;
for(const [j,e]of iv.edits.entries()){ck("draft-inverse:forward-region:"+j,cur.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);cur=cur.slice(0,e.offset_utf16)+e.after+cur.slice(e.offset_utf16+e.before.length);}
ck("draft-inverse:complete-forward",cur===S);
for(const [j,e]of [...iv.edits].reverse().entries()){ck("draft-inverse:reverse-region:"+j,cur.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);cur=cur.slice(0,e.offset_utf16)+e.before+cur.slice(e.offset_utf16+e.after.length);}
ck("draft-inverse:complete-reverse",cur===old&&iv.edits.length===2);
ck("draft-inverse:exact-source-pins",eq(I.draft.pin,iv.before)&&eq(I.source.pin,iv.after));
const logical=D.logical_modules,order=D.logical_order,seen=new Set(),missing=[];
function walk(n){if(seen.has(n))return;const x=logical[n];if(!x){missing.push(n);return;}seen.add(n);for(const y of x.imports||[])if(y.startsWith("P196."))walk(y);}
walk(A.module);
ck("logical:derived115",seen.size===115&&missing.length===0&&eq([...seen].sort(),order.slice().sort())&&Object.keys(logical).length===115);
const orderIndex=new Map(order.map((n,i)=>[n,i]));
for(const n of order){const x=logical[n];ck("logical:topological:"+n,(x.imports||[]).filter(y=>y.startsWith("P196.")).every(y=>orderIndex.has(y)&&orderIndex.get(y)<orderIndex.get(n)));}
ck("original:exact102",Object.keys(D.original622_records).length===102&&D.original622_count===102&&Object.keys(I.original622.json).length===622);
for(const [n,r]of Object.entries(D.original622_records))ck("original-record:"+n,eq(r,I.original622.json[n]));
for(const x of D.complete_direct_original_source_files){ck("direct-original:"+x.module,eq(x.original_record,D.original622_records[x.module])&&x.original_record.source_sha256===x.source.sha256&&!!I.suppliers[x.source.git_blob]&&eq(I.suppliers[x.source.git_blob].pin,x.source));}
const cm=I.crop_records.json.records,nm=I.native9_map.json,pm=I.phase8_map.json,pr=I.profile_acceptance.json;
for(const x of D.separately_accepted_modules){
 let actual;
 if(x.module.endsWith("LeftBoundaryCropClock"))actual=cm[x.module];
 else if(["OddEighteenPredecessor","EvenNineBalance","EighteenIntervalPullback"].some(y=>x.module.endsWith(y)))actual=nm[x.module];
 else if(x.module.endsWith("NineIntervalExactProfile"))actual=pr.modules.find(y=>y.module===x.module);
 else if(x.module.endsWith("PhaseEightSuffixRestriction"))actual=pm[x.module];
 ck("separate-accepted-record:"+x.module,!!actual&&eq(x.complete_record,actual));
 const z=I.suppliers[x.source.git_blob];ck("separate-accepted-source:"+x.module,!!z&&eq(z.pin,x.source));
}
ck("separate-accepted-count",D.separately_accepted_count===6&&D.separately_accepted_modules.length===6);
for(const x of D.complete_nonoriginal_source_files){const z=I.suppliers[x.source.git_blob];ck("provider-source:"+x.module,!!z&&eq(z.pin,x.source));if(z)ck("provider-imports:"+x.module,eq([...z.text.matchAll(/^import (P196\.\S+)$/gm)].map(m=>m[1]),x.imports));}
for(const x of D.pending_suppliers)ck("pending-preserved:"+x.module,x.native_acceptance===null&&x.same_unit_provider===false&&!!logical[x.module]);
ck("pending-six-explicit",D.pending_suppliers.length===6&&D.pending_provider_count===6&&D.current_source_status_qualification.includes("author-closed"));
for(const x of D.source_review_bindings){const z=I.reviews[x.pin.git_blob];ck("prior-genuine:"+x.role,!!z&&eq(z.pin,x.pin)&&z.json.status===x.status&&x.status.startsWith("PASS")&&D.complete_nonoriginal_source_files.some(y=>y.source.git_blob===x.source.git_blob));}
ck("no-runtime-input-union",D.runtime_input_admission===null&&D.runtime_input_map===null&&D.accepted_object_union_created===false&&D.compiled===false&&P.runtime_input_admission===null&&P.native_result===null&&P.compiled===false);
ck("no-head3-head5-source-borrowing",!order.some(x=>/MarginThreeHeadThree|HeadFive|Head3|Head5/.test(x))&&imports.every(x=>!x.includes("HeadThree")&&!x.includes("HeadFive")));
ck("actual-width-scope",A.indices.local_width_minimum===5&&A.indices.successor_scans.phase7===13&&A.indices.terminal_successor_scan_permitted===true&&A.indices.margin_width_minimum===9);
ck("actual-low-high-row-explicit",S.includes("existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j")&&S.includes("existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j"));
ck("actual-even6-source-indices",S.includes("have even6 (j : Nat) (hj0 : 9≤j) (hj1 : j≤11)")&&S.includes("have crop : (rightFrameAt 6).targetLeft.length=0 := rfl"));
ck("actual-positive-lift-correlation",S.includes("change A 6 11=d+9*H 6 11 at hlift")&&S.includes("(A 6 10) (H 6 11) d (A 7 9) (A 7 10) (A 7 11)"));
ck("actual-right-profile-same-arguments",S.includes("k R hk h 3 n hn hanchor hrun")&&S.includes("rcases profile.2 with ⟨d,hd0,hd1,_parity,lift⟩")&&S.includes("have at_zero := lift 0 (by omega)"));
ck("actual-lift-rewrite-orientation",S.includes("rw [at_zero.1]\n    exact at_zero.2")&&S.includes("k R hk h (by omega) entry output d hd0 hd1 value6 ha"));
return{schema:"p196.head46-independent-source-api-dependency-checks.v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length};
}
