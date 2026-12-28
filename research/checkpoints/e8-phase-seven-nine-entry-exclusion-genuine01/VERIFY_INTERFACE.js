(function verifyHeadsEntryInterface(I, pinText) {
  const checks=[],check=(name,ok,details={})=>checks.push({name,pass:!!ok,...details});
  const norm=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])]));
  const eq=(x,y)=>JSON.stringify(norm(x))===JSON.stringify(norm(y));
  const S=I.source,A=I.api,D=I.dependencies,M=I.actual_map,Q=I.required,T=I.heads_target,R=I.heads_root;
  const txtFor=p=>I.suppliers[p.git_blob];
  check("exact source identity",eq(pinText(S),A.source)&&eq(A.source,D.source));
  const ownFound=[...S.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|inductive|macro)\s+(?:"([^"]+)"|([^\s(:]+))/gm)].map(m=>({kind:m[1],name:m[2]||m[3],start:m.index}));
  check("all 74 declarations inventoried",ownFound.length===74&&A.own_declarations.length===74);
  check("complete declaration sequence",eq(ownFound,A.own_declarations.map(x=>({kind:x.kind,name:x.name,start:x.start_utf16}))));
  for(const x of A.own_declarations){
    check("own full body "+x.name,S.slice(x.start_utf16,x.end_utf16)===x.text&&eq(pinText(x.text),x.complete_body_computed_pin));
    check("own complete header "+x.name,S.slice(x.header_start_utf16,x.header_end_utf16)===x.header&&eq(pinText(x.header),x.complete_header_computed_pin));
    check("own span containment "+x.name,0<=x.start_utf16&&x.start_utf16===x.header_start_utf16&&x.header_end_utf16<=x.end_utf16&&x.end_utf16<=S.length);
  }
  check("sole direct accepted Heads import",eq([...S.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]));
  check("four exact source options",eq([...S.matchAll(/^set_option[^\n]*/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
  check("no introduced unsafe proof escape",!/^(\s*(axiom|opaque|unsafe|sorry|admit)\b)|\b(native_decide|run_tac|run_elab)\b/m.test(S));
  const actualPublic=A.own_declarations.filter(x=>x.kind==="theorem"&&!x.private);
  check("two and only two public theorems",actualPublic.length===2&&A.public_definitions.length===2);
  for(let n=0;n<A.public_definitions.length;n++){
    const p=A.public_definitions[n],decl=actualPublic[n];
    check("complete public type "+n,S.slice(p.start_utf16,p.type_end_utf16)===p.type&&eq(pinText(p.type),p.type_computed_pin)&&p.start_utf16===decl.start_utf16);
    check("public full declaration "+n,p.end_utf16===decl.end_utf16&&eq(pinText(S.slice(p.start_utf16,p.end_utf16)),p.definition_computed_pin));
    check("same return width and actual entry "+n,p.type.includes("(k : Nat) (R : Nat → List Nat) (hk : 0<k)")&&p.type.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)")&&p.type.includes("(hw : 4≤(R 0).length)")&&p.type.includes("(hnine : cell (fullRow k R 7) 11=9)")&&p.type.includes("(hnext : cell (fullRow k R 8) 10=18) : False"));
    check("public inlet qualification "+n,p.type.includes("(hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0)")=== (n===0));
  }
  check("exact print audit order",eq([...S.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),actualPublic.map(x=>x.name)));
  check("all fifteen complete supplier files",A.complete_supplier_files.length===15&&Object.keys(I.suppliers).length===15);
  for(const f of A.complete_supplier_files){
    const b=txtFor(f.pin),record=D.logical_provider_records[f.module];
    check("supplier complete body "+f.role,typeof b==="string"&&eq(pinText(b),f.pin));
    check("supplier accepted source hash "+f.role,record&&record.source_sha256===f.pin.sha256);
    check("supplier exact import list "+f.role,eq([...b.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),f.imports)&&eq(f.imports,record.imports));
  }
  check("58 complete supplier declarations",A.supplier_declarations.length===58);
  for(const x of A.supplier_declarations){
    const b=txtFor(x.source);
    check("supplier body "+x.module+"."+x.name,b.slice(x.start_utf16,x.end_utf16)===x.text&&eq(pinText(x.text),x.complete_body_computed_pin));
    check("supplier header "+x.module+"."+x.name,b.slice(x.header_start_utf16,x.header_end_utf16)===x.header&&eq(pinText(x.header),x.complete_header_computed_pin));
    check("supplier span "+x.module+"."+x.name,x.header_start_utf16===x.start_utf16&&x.header_end_utf16<=x.end_utf16&&x.end_utf16<=b.length);
  }
  check("all eleven private-name aliases",A.private_aliases.length===11);
  for(const x of A.private_aliases){
    const b=x.defining_source.git_blob===A.source.git_blob?S:txtFor(x.defining_source);
    const target=A.supplier_declarations.find(y=>y.module===x.target_module&&y.name===x.target_name.split(".").at(-1));
    check("exact alias body "+x.name,b.slice(x.defining_span.start_utf16,x.defining_span.end_utf16)===x.full_definition&&eq(pinText(x.full_definition),x.computed_pin));
    check("alias resolves exact accepted private supplier "+x.name,!!target&&target.private&&x.target_private_name_scheme==="Lean.mkPrivateNameCore"&&x.full_definition.includes(String.fromCharCode(96)+x.target_module)&&x.full_definition.includes(String.fromCharCode(96)+x.target_name));
  }
  check("actual map remains 625",Object.keys(M).length===625);
  check("exact required102 body binding",eq(Q.actual_map,D.base_actual_input.map)&&Q.record_count===102&&eq(Q.records,D.base_actual_input.complete_records));
  for(const [name,record] of Object.entries(Q.records)){
    check("actual complete parent record "+name,eq(record,M[name]));
    check("logical complete parent record "+name,eq(record,D.logical_provider_records[name]));
  }
  const hn=D.additional_accepted_native_provider.module,hr=D.logical_provider_records[hn],extra=D.additional_accepted_native_provider;
  check("Heads absent from actual parent map",!Object.hasOwn(M,hn));
  check("103 logical prerequisites exactly",D.logical_provider_count===103&&Object.keys(D.logical_provider_records).length===103&&D.logical_topological_order.length===103);
  check("accepted Heads root selects exact source object",R.status==="ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE"&&eq(R.source,extra.source)&&eq(R.object,extra.object)&&eq(R.accepted_input_map,D.base_actual_input.map)&&eq(R.required102,D.base_actual_input.required102));
  check("exact accepted target record",eq(T,extra.complete_target_record)&&T.status==="passed"&&T.source_sha256===hr.source_sha256&&T.object_sha256===hr.object_sha256&&eq(T.endpoints,hr.endpoints));
  check("Heads original-source and object retained",hr.source_sha256===R.source.sha256&&hr.object_sha256===R.object.sha256&&eq(hr.imports,["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"]));
  check("logical provider explicitly not an actual runtime record",hr.provenance.actual_runtime_record===null&&hr.provenance.actual_successor_runtime_map===null&&hr.provenance.kind==="ACCEPTED_NATIVE_PROVIDER_NOT_YET_ADMITTED_TO_SUCCESSOR_RUNTIME_MAP");
  check("runtime maps remain null",R.runtime_successor_map===null&&extra.actual_successor_runtime_map===null&&D.minimal_runtime_prerequisite.compatible_successor_map===null&&A.accepted_provider_route.actual_heads_successor_map===null);
  check("no synthetic runtime union",D.synthetic_runtime_union===false&&A.accepted_provider_route.union_inferred===false);
  const order=D.logical_topological_order,pos=new Map(order.map((m,n)=>[m,n]));
  check("logical ordering is unique and complete",pos.size===103&&Object.keys(D.logical_provider_records).every(k=>pos.has(k)));
  for(const name of order)for(const imp of D.logical_provider_records[name].imports){
    check("dependency ordering "+name+" <- "+imp,pos.has(imp)?pos.get(imp)<pos.get(name):D.external_imports.includes(imp));
  }
  check("source closes logical order only",D.full_source_closure_count===104&&eq(D.full_source_closure_order,order.concat([A.module])));
  check("source object and compile credit absent",D.new_source_object===null&&D.new_source_compiled===false&&D.new_accepted_math_credit===0&&A.compile_executed===false&&A.new_accepted_theorems===0);
  return{schema:"p196.heads-nine-entry.independent-interface-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,failed:checks.filter(x=>!x.pass).length,checks};
})