(function verify(docs,pinText){
 const checks=[],check=(name,ok,details={})=>{checks.push({name,pass:!!ok,...details});if(!ok)throw Error("FAIL "+name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 for(const[role,b]of Object.entries(docs)){const p=pinText(b.text);check("full bytes "+role,equal(p,b.pin));}
 const src=docs.source.text,api=JSON.parse(docs.api.text),dep=JSON.parse(docs.dependencies.text),
  req=JSON.parse(docs.required102.text),root=JSON.parse(docs.heads_root.text),target=JSON.parse(docs.heads_target.text);
 const parse=eval(docs.parser.text),parsed=parse(src,pinText);
 check("source identity",equal(api.source,docs.source.pin)&&equal(dep.source,docs.source.pin));
 check("current API link",equal(dep.api,docs.api.pin));
 check("one accepted import",equal(parsed.imports,["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]));
 check("fixed source options",equal(parsed.options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
 check("74 complete own commands",parsed.declarations.length===74&&equal(api.own_declarations,parsed.declarations));
 check("no bypass commands",!/\b(sorry|admit|unsafe|axiom|native_decide|run_tac)\b/.test(parsed.mask));
 check("only two public endpoints",api.public_definitions.length===2);
 for(const d of api.own_declarations){
  check("own source "+d.name,src.slice(d.start_utf16,d.end_utf16)===d.text);
  check("own header "+d.name,src.slice(d.header_start_utf16,d.header_end_utf16)===d.header);
  check("own span containment "+d.name,d.start_utf16===d.header_start_utf16&&d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16);
  check("own body identity "+d.name,equal(pinText(d.text),d.complete_body_computed_pin));
  check("own header identity "+d.name,equal(pinText(d.header),d.complete_header_computed_pin));
 }
 for(const p of api.public_definitions){
  check("exact public type "+p.name,src.slice(p.start_utf16,p.type_end_utf16)===p.type&&equal(pinText(p.type),p.type_computed_pin));
  check("same witness "+p.name,p.type.includes("(hk : 0<k)")&&p.type.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)")&&p.type.includes("(hw : 4≤(R 0).length)"));
  check("two actual cells "+p.name,p.type.includes("(hnine : cell (fullRow k R 7) 11=9)")&&p.type.includes("(hnext : cell (fullRow k R 8) 10=18)")&&p.type.endsWith(": False"));
  check("no extra target-fourth/parity premise "+p.name,!p.type.includes("8) 11=18")&&!p.type.includes("%2"));
 }
 check("first explicit low / second removes it",api.public_definitions[0].type.includes("(hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0)")&&!api.public_definitions[1].type.includes("(hlow"));
 const names=api.public_definitions.map(x=>x.name.split(".").pop());
 check("namespace-contained audits",src.indexOf("#print axioms "+names[0])<src.indexOf("\nend NeutralNineCap.EightBulkPhaseSevenNineEntryExclusion")&&src.indexOf("#print axioms "+names[1])>0);
 for(const p of api.complete_supplier_files){
  const b=docs["provider_"+p.role];check("provider full identity "+p.role,equal(b.pin,p.pin));
  const q=parse(b.text,pinText);
  check("provider imports "+p.role,equal(q.imports,p.imports));
  const record=p.role==="Heads"?dep.additional_accepted_native_provider:dep.base_actual_input.complete_records[p.module];
  check("provider accepted source "+p.role,p.role==="Heads"?equal(record.source,p.pin):record.source_sha256===p.pin.sha256);
 }
 for(const d of api.supplier_declarations){
  const b=docs["provider_"+d.role];
  check("supplier source "+d.module+"."+d.name,b.text.slice(d.start_utf16,d.end_utf16)===d.text);
  check("supplier header "+d.module+"."+d.name,b.text.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&d.header_end_utf16<=d.end_utf16);
  check("supplier body identity "+d.module+"."+d.name,equal(pinText(d.text),d.complete_body_computed_pin));
  check("supplier header identity "+d.module+"."+d.name,equal(pinText(d.header),d.complete_header_computed_pin));
 }
 for(const a of api.private_aliases){
  const supplier=api.supplier_declarations.find(x=>x.module===a.target_module&&a.target_name.endsWith("."+x.name));
  check("private alias exact provider "+a.name,!!supplier&&supplier.private===true);
  check("private alias complete bytes "+a.name,equal(pinText(a.full_definition),a.computed_pin));
 }
 check("58 supplier spans / 11 aliases / 15 files",api.supplier_declarations.length===58&&api.private_aliases.length===11&&api.complete_supplier_files.length===15);
 const old=parse(docs.generic_provenance.text,pinText);
 for(const name of api.reuse_qualification.byte_exact_sections){
  const a=parsed.declarations.find(x=>x.name===name),b=old.declarations.find(x=>x.name===name);
  check("attributed exact generic proof "+name,a.text===b.text);
 }
 check("pending generic module not imported",!parsed.imports.includes("P196.NeutralNineCap.EightBulkSuppliedEighteenPairCover")&&!src.includes("open NeutralNineCap.EightBulkSuppliedEighteenPairCover"));
 const dname=name=>parsed.declarations.find(x=>x.name===name).text;
 check("early scalar qualified",dname("even_six_gap_certificate").includes("y≤9 → y≤m+1"));
 check("all nine finite certificates",Array.from({length:9},(_,i)=>i+1).every(y=>dname("no_entry_"+y).includes("m.val+("+y+"+1)/10≤9 → "+y+"≤m.val+1")&&dname("no_entry_"+y).endsWith(":= by decide")));
 check("same-row coefficient",dname("coefficient").includes("cell (fullRow k R u) j"));
 check("same-row low",dname("lowScan").includes("lowAt (fullRow k R u) (rightFrameAt u).lowIn j"));
 check("same-row high",dname("highScan").includes("highAt (fullRow k R u) (rightFrameAt u).highIn j"));
 check("zero-inlet removal actual equation",dname(names[1]).includes("existingNineEntrySevenStep")&&dname(names[1]).includes("nine_output_zero")&&dname(names[1]).includes("inlets.1"));
 check("crop15 actual source coordinates",dname("actual_fifteen_step").includes("15 1")&&dname("actual_fifteen_step").includes("actual_cropped_step")&&dname("actual_fifteen_step").includes("highScan k R 15 12"));
 check("terminal22 actual bulk target",dname("actual_twenty_two_guard").includes("coefficient k R 23 7=12")&&dname("actual_twenty_two_guard").includes("coefficient k R 22 7=16")&&dname("actual_twenty_two_guard").includes("actual_cropped_step"));
 check("early fuel reaches15",dname("actual_early_survives").includes("(hend : u+fuel=15)")&&dname("actual_early_survives").includes("actual_late_survives k R hk h hw 6 16"));
 check("late fuel reaches22",dname("actual_late_survives").includes("(hend : u+fuel=22)"));
 check("all width4 indices legal",7>0&&11<8+4&&12===8+4&&10<8+4&&11<=8+4&&8-1<8+4);
 check("full102 base records preserved",equal(dep.base_actual_input.complete_records,req.records)&&Object.keys(req.records).length===102);
 check("base102 saved order preserved",equal(dep.base_actual_input.preserved_order,req.topological_order));
 check("accepted Heads authority exact",root.status==="ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE"&&root.accepted_modules===1&&root.accepted_endpoints===3&&equal(root.source,docs.provider_Heads.pin));
 check("exact complete Heads target record",equal(dep.additional_accepted_native_provider.complete_target_record,target)&&target.status==="passed"&&target.source_sha256===root.source.sha256&&target.object_sha256===root.object.sha256);
 check("same-object accepted proof status",target.build.exit_code===0&&target.replay.exit_code===0&&target.endpoint_audit.exit_code===0&&target.strict_object_and_replayed_object_identical===true&&target.source_unchanged===true);
 const records=dep.logical_provider_records,order=dep.logical_topological_order,positions=Object.fromEntries(order.map((m,i)=>[m,i]));
 check("103 logical providers",Object.keys(records).length===103&&order.length===103&&new Set(order).size===103);
 for(const[m,r]of Object.entries(req.records)){
  check("unchanged record "+m,equal(records[m],r));
  for(const p of r.imports)check("dependency order "+m+" <- "+p,records[p]?positions[p]<positions[m]:dep.external_imports.includes(p));
 }
 check("Heads final dependency order",positions[root.module]===102&&records[root.module].imports.every(m=>positions[m]<positions[root.module]));
 check("no synthetic runtime record",records[root.module].provenance.actual_runtime_record===null&&records[root.module].provenance.actual_successor_runtime_map===null);
 check("runtime prerequisite explicit",dep.minimal_runtime_prerequisite.owner==="Root"&&dep.minimal_runtime_prerequisite.compatible_successor_map===null&&!dep.synthetic_runtime_union&&root.runtime_successor_map===null);
 check("no unaccepted proof supplier",api.accepted_provider_route.logical_provider_count===103&&!api.reuse_qualification.pending_theorem_dependency);
 const fi=JSON.parse(docs.finite_input.text),saved=JSON.parse(docs.finite_output.text);
 const reproduced=eval(docs.finite_evaluator.text)(fi);
 check("full finite output reproduction",equal(saved,reproduced)&&JSON.stringify(reproduced,null,2)+"\n"===docs.finite_output.text);
 check("exact finite counts",saved.entries.length===1710&&saved.eligible_entry_count===1007&&saved.scalar.length===722&&saved.full_model_comparison.length===6859&&saved.failed===0);
 check("finite output identity",equal(api.finite_evidence.output,docs.finite_output.pin));
 const boundaries=saved.boundaries,at=u=>boundaries.find(x=>x.phase===u);
 for(let u=8;u<=14;u++){
  check("phase"+u+" zero crop",at(u).crop===0);
  check("phase"+u+" actual low8",at(u).low[8]===u%2);
  if(u%2===0)check("phase"+u+" even bulk0",at(u).word[7]===0);
  else check("phase"+u+" odd guard constants",at(u).word[7]===10&&at(u).low[7]===0&&at(u+1).word[7]===0);
 }
 check("actual crop15 constants",at(15).crop===1&&at(15).low[8]===1&&at(15).word[7]===10&&at(15).low[7]===0&&at(16).word[6]===0&&at(16).word[7]===16);
 for(let u=16;u<=21;u++){
  check("phase"+u+" zero crop",at(u).crop===0);
  check("phase"+u+" actual low8",at(u).low[8]===1-u%2);
  if(u%2===0)check("phase"+u+" even bulk16",at(u).word[7]===16);
  else check("phase"+u+" odd guard constants",at(u).word[7]===7&&at(u).low[7]===1&&at(u+1).word[7]===16);
 }
 check("actual crop22 constants",at(22).crop===1&&at(22).low[8]===1&&at(22).word[7]===16);
 const even=[0,16,5,8,3,11,14,9],odd=[10,7,12,13,11,5,7,4],r=Math.floor(10*23/76)%8;
 check("actual phase23 target12",odd[(7+r)%8]===12);
 check("finite cases include y9 corner",saved.entries.some(x=>x.y===9&&x.eligible)&&saved.entries.filter(x=>x.y===9&&x.eligible).every(x=>!x.compact&&!x.full.survives));
 check("no finite occurrence assertion",api.result_limits.whole_cap_occurrence_claim===false&&api.result_limits.original196_entry_claim===false);
 check("source status remains uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED"&&dep.new_source_object===null&&dep.new_source_compiled===false&&dep.new_accepted_math_credit===0);
 const corr=JSON.parse(docs.api_span_correction.text);
 check("only preseal type-span metadata corrected",corr.changes.length===2&&corr.source_bytes_changed===false&&corr.types_changed===false&&equal(corr.current_api,docs.api.pin)&&equal(corr.current_dependencies,docs.dependencies.pin));
 return{schema:"p196.e8-nine-entry.author-static-checks.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,failed:0,checks,finite_reproduction:{check_count:saved.check_count,failed:saved.failed,input:docs.finite_input.pin,evaluator:docs.finite_evaluator.pin,output:docs.finite_output.pin,not_lean_execution:true},proof_execution:false,source:docs.source.pin,api:docs.api.pin,dependencies:docs.dependencies.pin};
})
