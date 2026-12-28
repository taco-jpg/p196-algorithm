(function verify(docs,pinText){
 const checks=[],check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 for(const[r,b]of Object.entries(docs))check("complete ordinary bytes "+r,equal(pinText(b.text),b.pin));
 const api=JSON.parse(docs.api.text),dep=JSON.parse(docs.dependencies.text),req=JSON.parse(docs.required102.text),root=JSON.parse(docs.heads_root.text),target=JSON.parse(docs.heads_target.text),parse=eval(docs.parser.text),src=docs.source.text,parsed=parse(src,pinText);
 check("exact source identity",equal(api.source,docs.source.pin)&&equal(dep.source,docs.source.pin));
 check("exact API link",equal(dep.api,docs.api.pin));
 check("exact three pending imports",equal(api.imports,parsed.imports)&&equal(api.imports,dep.direct_imports)&&api.imports.length===3);
 check("fixed ordinary options",equal(parsed.options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
 check("four complete commands",parsed.declarations.length===4&&equal(parsed.declarations,api.own_declarations));
 check("no proof bypass",!/\b(sorry|admit|unsafe|axiom|native_decide|run_tac)\b/.test(parsed.mask));
 for(const d of parsed.declarations){
  check("own header containment "+d.name,d.start_utf16===d.header_start_utf16&&d.header_end_utf16<=d.end_utf16);
  check("own body "+d.name,src.slice(d.start_utf16,d.end_utf16)===d.text&&equal(pinText(d.text),d.complete_body_computed_pin));
  check("own header "+d.name,src.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&equal(pinText(d.header),d.complete_header_computed_pin));
 }
 check("one public theorem",parsed.declarations.filter(x=>x.kind==="theorem"&&!x.private).length===1&&api.public_endpoints.length===1);
 const p=api.public_endpoints[0],type=p.type;
 check("complete public type",src.slice(p.start_utf16,p.type_end_utf16)===type&&equal(pinText(type),p.type_computed_pin));
 check("SAME actual premises",["(hk : 0<k)","(h : EightBulkMass.ReturningRightCaps (304*k) R)","(hw : 4≤(R 0).length)","(hnine : cell (fullRow k R 7) 11=9)"].every(x=>type.includes(x)));
 check("no extra inlet premise",!type.includes("(hlow")&&!type.includes("(hhigh"));
 check("actual third9 conclusion",type.includes("cell (fullRow k R 8) 10=9 ∧"));
 const lo=type.indexOf("((lowAt"),hi=type.indexOf(" ∨\n",lo),lowArm=type.slice(lo,hi),highArm=type.slice(hi);
 check("low1 arm precise",["lowIn 11=1","highIn 12=0","7) 9=6","7) 10=12","8) 8=14","8) 9=4","9≤cell (fullRow k R 8) 11","8) 11≤18"].every(x=>lowArm.includes(x))&&!lowArm.includes("5≤"));
 check("complement arm precise",["lowIn 11=0","highIn 12=1","5≤(R 0).length","7) 9=1","7) 10=6","8) 8=3","8) 9=13","15≤cell (fullRow k R 7) 12","7) 12≤18","10≤cell (fullRow k R 8) 11","8) 11≤17","2*(cell (fullRow k R 7) 12-10)","highIn 13"].every(x=>highArm.includes(x)));
 check("no realization conclusion",!type.includes("∃")&&!type.endsWith(": False"));
 check("namespace-scoped audit",src.includes("#print axioms returning_phase_seven_nine_classification\nend NeutralNineCap.EightBulkPhaseSevenNineClassification"));
 const pending=api.pending_providers;
 check("all three imports explicitly pending",pending.length===3&&pending.every(x=>x.status==="PENDING_SOURCE_ONLY_UNCOMPILED"&&x.object===null&&x.native_acceptance===null));
 for(const p of pending){
  const b=docs["pending_"+p.role],q=parse(b.text,pinText);
  check("pending whole source "+p.role,equal(p.source,b.pin));
  check("pending imports accepted Heads "+p.role,equal(q.imports,["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]));
  check("pending direct graph "+p.role,equal(p.imports,q.imports)&&parsed.imports.includes(p.module));
  for(const s of p.selected_statements){
   const d=q.declarations.find(x=>x.name===s.name);
   check("pending public theorem "+s.name,!!d&&d.private===false&&d.kind==="theorem");
   check("pending complete body "+s.name,b.text.slice(s.start_utf16,s.end_utf16)===s.text&&d.text===s.text&&equal(pinText(s.text),s.complete_body_computed_pin));
   check("pending exact header "+s.name,b.text.slice(s.header_start_utf16,s.header_end_utf16)===s.header&&d.header===s.header&&equal(pinText(s.header),s.complete_header_computed_pin));
  }
 }
 check("five selected pending interfaces",pending.reduce((n,p)=>n+p.selected_statements.length,0)===5);
 for(const f of api.complete_accepted_supplier_files){
  const b=docs["provider_"+f.role];check("accepted supplier whole "+f.role,equal(b.pin,f.pin));
  const record=dep.accepted_base.complete_records[f.module];
  check("accepted supplier source equality "+f.role,record.source_sha256===f.pin.sha256);
 }
 for(const d of api.accepted_supplier_spans){
  const b=docs["provider_"+d.role];check("accepted complete body "+d.name,b.text.slice(d.start_utf16,d.end_utf16)===d.text&&equal(pinText(d.text),d.complete_body_computed_pin));
  check("accepted complete header "+d.name,b.text.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&d.header_end_utf16<=d.end_utf16&&equal(pinText(d.header),d.complete_header_computed_pin));
 }
 check("fourteen accepted interfaces",api.accepted_supplier_spans.length===14&&api.complete_accepted_supplier_files.length===6);
 for(const a of api.private_aliases){
  const s=api.accepted_supplier_spans.find(x=>x.module===a.target_module&&a.target_name.endsWith("."+x.name));
  check("private alias exact target "+a.name,!!s&&s.private===true);
  check("private alias complete "+a.name,equal(pinText(a.full_definition),a.computed_pin));
  const text=a.defined_in===api.module?src:docs.provider_Heads.text;
  check("private alias physical span "+a.name,text.slice(a.defining_span.start_utf16,a.defining_span.end_utf16)===a.full_definition);
 }
 const d=parsed.declarations.find(x=>x.name==="actual_output_and_inlets").text;
 check("actual source11 step with width4",d.includes("existingNineClassificationSevenStep k R hk h 11")&&11<8+4);
 check("actual independent binary scans",d.includes("existingNineClassificationLowBound (fullRow k R 7)")&&d.includes("existingSeamHeadHighBound (fullRow k R 7)")&&d.includes("lowIn 11")&&d.includes("highIn 12"));
 check("zero-zero branch18 exact existing exclusion",d.includes("simpa only [hnine,l0,r0] using edge")&&d.includes("returning_phase_seven_nine_eighteen_impossible k R hk h hw hnine output18"));
 check("one-one branch0 exact existing exclusion",d.includes("simpa only [hnine,l1,r1] using edge")&&d.includes("returning_phase_seven_nine_zero_output_impossible k R hk h hw hnine output0"));
 check("unequal scans actual output9",d.includes("simpa only [hnine,l0,r1] using edge")&&d.includes("simpa only [hnine,l1,r0] using edge"));
 const pub=parsed.declarations.find(x=>x.name==="returning_phase_seven_nine_classification").text;
 check("nonzero full same-trace application",pub.includes("returning_phase_seven_nine_nonzero_low_profile k R hk h hw hnine")&&pub.includes("Or.inl ⟨l1,r0,y,m,first,second,zlow,zbound⟩"));
 check("complement same-trace applications",pub.includes("returning_phase_seven_nine_zero_low_one_high_profile k R hk h hw")&&pub.includes("returning_phase_seven_nine_complement_next_column k R hk h hw")&&pub.includes("⟨l0,r1,width5,y,m,first,second,xlow,xhigh,zlow,zhigh,formula⟩"));
 check("no new finite evaluator or certificate",api.composition.new_finite_enumeration===false&&!src.includes("Fin ")&&!src.includes("earlySurvives")&&!src.includes("lateSurvives"));
 const records=dep.accepted_base.complete_records,order=dep.accepted_base.topological_order,positions=Object.fromEntries(order.map((m,i)=>[m,i]));
 check("accepted base103 unchanged count",Object.keys(records).length===103&&order.length===103&&new Set(order).size===103&&Object.keys(req.records).length===102);
 for(const[m,r]of Object.entries(req.records)){
  check("complete accepted record "+m,equal(r,records[m]));
  for(const parent of r.imports)check("accepted dependency order "+m+" <- "+parent,records[parent]?positions[parent]<positions[m]:dep.external_imports.includes(parent));
 }
 check("separate accepted Heads target exact",equal(dep.accepted_base.accepted_heads.complete_target_record,target)&&root.source.git_blob===docs.provider_Heads.pin.git_blob&&target.status==="passed"&&target.object_sha256===root.object.sha256);
 check("Heads accepted status exact",root.status==="ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE"&&root.accepted_endpoints===3&&root.runtime_successor_map===null);
 check("accepted Heads is final logical provider",positions[root.module]===102&&records[root.module].imports.every(m=>positions[m]<positions[root.module]));
 check("no invented runtime record",records[root.module].provenance.actual_runtime_record===null&&dep.accepted_base.Heads_successor_runtime_map===null&&dep.actual_input_map===null&&!dep.synthetic_union);
 check("three pending records distinct from accepted records",dep.pending_providers.length===3&&dep.pending_providers.every(x=>!records[x.module]&&x.object===null&&x.native_acceptance===null));
 check("full107 logical source order",dep.full_logical_source_count===107&&equal(dep.full_logical_source_order,order.concat(pending.map(x=>x.module),api.module)));
 check("no compile or acceptance claim",api.source_compiled===false&&api.object===null&&dep.compiled===false&&dep.new_mathematical_credit===0);
 return{schema:"p196.e8-nine-classification.author-checks.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,failed:0,checks,new_finite_enumeration:false,source:docs.source.pin,api:docs.api.pin,dependencies:docs.dependencies.pin,pending_imports:3,accepted_logical_prerequisites:103,actual_runtime_map:null};
})
