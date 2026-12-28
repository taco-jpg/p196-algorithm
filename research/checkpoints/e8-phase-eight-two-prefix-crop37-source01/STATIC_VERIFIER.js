(function verify(input,pinText){
 const checks=[],check=(name,ok,details={})=>{checks.push({name,pass:!!ok,...details});if(!ok)throw Error(name);};
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const same=(a,b)=>canon(a)===canon(b),byRole=Object.fromEntries(input.documents.map(d=>[d.role,d])),byPin=Object.fromEntries(input.documents.map(d=>[d.pin.git_blob,d]));
 for(const d of input.documents){const p=pinText(d.text);check("ordinary Git identity "+d.role,p.git_blob===d.pin.git_blob);check("ordinary SHA256 "+d.role,p.sha256===d.pin.sha256);check("ordinary full bytes "+d.role,p.bytes===d.pin.bytes);}
 const tx=byRole.source.text,api=JSON.parse(byRole.api.text),dep=JSON.parse(byRole.dependencies.text),parser=eval(byRole.parser.text),parsed=parser(tx,pinText),req=JSON.parse(byRole.required102.text),ad=JSON.parse(byRole.heads_admission.text),target=JSON.parse(byRole.heads_target.text),old=JSON.parse(byRole.reuse_api.text),finite=JSON.parse(byRole.finite_output.text),fi=JSON.parse(byRole.finite_input.text);
 check("exact sole accepted import",same(parsed.imports,["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]));
 check("current source/API binding",same(pinText(tx),api.source)&&same(api.source,dep.source));
 check("current API/dependency binding",same(pinText(byRole.api.text),dep.api));
 check("no pending proof imported",api.pending_provider_imports.length===0&&dep.pending_provider_imports.length===0&&!dep.pending_complement_theorem_used&&!dep.pending_composition_theorem_used);
 check("source remains uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED"&&!api.compile_executed&&!dep.new_source_compiled&&dep.new_source_object===null);
 check("no hole or unchecked construction",!(/\b(?:axiom|sorry|admit|unsafe|native_decide|run_tac)\b/.test(parsed.mask)));
 check("91 complete own commands",parsed.declarations.length===91&&api.own_declarations.length===91);
 for(let i=0;i<parsed.declarations.length;i++){const a=api.own_declarations[i],b=parsed.declarations[i];check("complete own command "+b.name,same(a,b));check("contained own header "+b.name,b.start_utf16<=b.header_start_utf16&&b.header_start_utf16<b.header_end_utf16&&b.header_end_utf16<=b.end_utf16);check("own body pin "+b.name,same(pinText(tx.slice(b.start_utf16,b.end_utf16)),b.complete_body_computed_pin));}
 check("exact options",same(parsed.options,api.options)&&parsed.options.includes("set_option autoImplicit false")&&parsed.options.includes("set_option Elab.async false"));
 const expected=[
 ["returning_phase_eight_fourteen_four_nine_ten_impossible",[14,4,9,10]],
 ["returning_phase_eight_three_thirteen_nine_fourteen_impossible",[3,13,9,14]]
 ];
 check("two public endpoints only",parsed.declarations.filter(d=>d.kind==="theorem"&&!d.private).length===2&&api.public_definitions.length===2);
 for(const [name,seed]of expected){const d=parsed.declarations.find(x=>x.name===name),a=api.public_definitions.find(x=>x.name.endsWith("."+name));
  check("public statement exists "+name,!!d&&!!a&&!d.private);check("exact public type and body "+name,tx.slice(a.start_utf16,a.type_end_utf16)===a.type&&tx.slice(a.start_utf16,a.end_utf16)===a.definition);
  check("public type pin "+name,same(pinText(a.type),a.type_pin)&&same(pinText(a.definition),a.definition_pin));
  check("same positive304k width4 "+name,a.type.includes("(hk : 0<k)")&&a.type.includes("ReturningRightCaps (304*k) R")&&a.type.includes("(hw : 4≤(R 0).length)")&&a.type.endsWith(": False"));
  check("all four exact actual cells "+name,seed.every((v,j)=>a.type.includes("(h"+j+" : cell (fullRow k R 8) "+(8+j)+"="+v+")")));
  check("no phase7 inlet/existence premise "+name,!/lowAt|highAt|∃|Exists|hnine/.test(a.type));
  check("exact imported axiom print "+name,tx.includes("#print axioms "+name));
 }
 check("complete accepted supplier file count",api.complete_supplier_files.length===15);
 for(const f of api.complete_supplier_files){const d=byPin[f.pin.git_blob];check("full supplier body "+f.role,!!d&&same(pinText(d.text),f.pin));check("supplier exact import list "+f.role,same(parser(d.text,pinText).imports,f.imports));const rec=dep.logical_provider_records[f.module];check("supplier accepted source record "+f.role,!!rec&&rec.source_sha256===f.pin.sha256);}
 for(const s of api.supplier_declarations){const d=byPin[s.source.git_blob];check("complete supplier span "+s.module+"."+s.name,!!d&&d.text.slice(s.start_utf16,s.end_utf16)===s.text);check("supplier contained header "+s.module+"."+s.name,s.start_utf16<=s.header_start_utf16&&s.header_start_utf16<s.header_end_utf16&&s.header_end_utf16<=s.end_utf16&&d.text.slice(s.header_start_utf16,s.header_end_utf16)===s.header);check("supplier span hashes "+s.module+"."+s.name,same(pinText(s.text),s.complete_body_computed_pin)&&same(pinText(s.header),s.complete_header_computed_pin));}
 check("seven exact inherited aliases",api.private_aliases.length===7);
 for(const a of api.private_aliases){const defining=byPin[a.defining_source.git_blob],provider=api.complete_supplier_files.find(f=>f.module===a.target_module),body=provider&&byPin[provider.pin.git_blob];check("alias full definition "+a.name,!!defining&&defining.text.slice(a.defining_span.start_utf16,a.defining_span.end_utf16)===a.full_definition&&same(pinText(a.full_definition),a.computed_pin));check("alias private-name target "+a.name,a.target_private_name_scheme==="Lean.mkPrivateNameCore"&&a.full_definition.includes(a.target_module)&&a.full_definition.includes(a.target_name));check("alias actual target declaration "+a.name,!!body&&parser(body.text,pinText).declarations.some(x=>x.name===a.target_name.split(".").pop()&&x.private));}
 check("47 complete transport source copies",api.source_level_reuse.length===47);
 for(const r of api.source_level_reuse){const a=old.own_declarations.find(d=>d.name===r.name),b=parsed.declarations.find(d=>d.name===r.name);check("exact reused complete proof "+r.name,!!a&&!!b&&a.text===b.text&&byRole.reuse_source.text.slice(r.old_span.start_utf16,r.old_span.end_utf16)===b.text);check("source reuse qualification "+r.name,r.source_status==="SOURCE_ONLY_UNCOMPILED"&&r.theorem_import===false&&r.byte_identical===true);}
 check("actual accepted Heads authority",ad.status==="ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE"&&ad.source.git_blob==="abe7ef02df68ac3becf4b86f21830c40ab33d631"&&ad.object.git_blob==="acd741bd37ca3266bf951a88fc89844bd0ca6251");
 check("original exact Heads target retained",same(dep.additional_accepted_native_provider.complete_target_record,target)&&target.status==="passed"&&target.object_unchanged&&target.strict_object_and_replayed_object_identical);
 check("complete102 original records retained",req.record_count===102&&same(dep.base_actual_input.complete_records,req.records)&&same(dep.base_actual_input.preserved_order,req.topological_order));
 check("exact Heads source/object/import record",dep.logical_provider_records[api.imports[0]].source_sha256===ad.source.sha256&&dep.logical_provider_records[api.imports[0]].object_sha256===ad.object.sha256&&same(dep.logical_provider_records[api.imports[0]].imports,["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"]));
 for(const [m,r]of Object.entries(req.records))check("full old record unchanged "+m,same(r,dep.logical_provider_records[m]));
 const records=dep.logical_provider_records,order=dep.logical_topological_order,visited=new Set(),visiting=new Set(),actual=[],external=new Set();
 function dfs(m){if(!records[m]){external.add(m);return;}if(visited.has(m))return;check("acyclic "+m,!visiting.has(m));visiting.add(m);for(const i of records[m].imports)dfs(i);visiting.delete(m);visited.add(m);actual.push(m);}
 dfs(api.imports[0]);check("full103 actual logical closure",Object.keys(records).length===103&&dep.logical_provider_count===103&&actual.length===103&&same(actual,order));
 for(const m of order)for(const i of records[m].imports)if(records[i])check("dependency before consumer "+i+" -> "+m,order.indexOf(i)<order.indexOf(m));
 check("full104 source order",same(dep.full_source_closure_order,order.concat(api.module))&&dep.full_source_closure_count===104);
 check("no runtime-map union",dep.synthetic_runtime_union===false&&dep.minimal_runtime_prerequisite.compatible_successor_map===null&&api.actual_input_map===null);
 check("actual finite source binding",same(fi.lean.pin,api.source)&&fi.lean.text===tx);
 check("finite complete counts retained",finite.status==="PASS_COMPUTATIONAL_ONLY_UNCOMPILED"&&finite.check_count===1873&&finite.block_checks.check_count===1903&&finite.checks.every(c=>c.pass)&&finite.block_checks.checks.every(c=>c.pass));
 check("finite no old census replay",finite.old_full_seed_tables_repeated===false&&finite.compiler_executed===false);
 check("all four physical crops",same(api.coordinate_system.physical_crops,[15,22,30,37]));
 check("actual tracked widths are not cap widths",same(api.coordinate_system.tracked_prefix_lengths,[4,3,2,1])&&api.coordinate_system.actual_cap_width_not_changed);
 check("both crop target equalities retained",tx.includes("coefficient k R 31 7=13")&&tx.includes("coefficient k R 38 7=3"));
 check("actual final pair uses separate carry cuts",tx.includes("let T : Fin 2 := ⟨highScan k R u 9,by")&&tx.includes("let S : Fin 2 := ⟨highScan k R (u+1) 9,by")&&tx.includes("actual_last_pair k R hk h hw 31")&&tx.includes("actual_last_pair k R hk h hw 33")&&tx.includes("actual_last_pair k R hk h hw 35"));
 check("actual selected tail reused in every block",["highScan k R 15 12","highScan k R 22 11","highScan k R 30 10","highScan k R 37 9"].every(s=>tx.includes(s)));
 const own=JSON.parse(byRole.ownership.text),up=own.owned_update,tagA="<!-- e8-seam-after-left624-intake02-owned:start -->",tagB="<!-- e8-seam-after-left624-intake02-owned:end -->";
 check("fresh ownership558",own.comment_count===558&&own.foreign_text_preserved&&own.comment_id===8123818558);
 const a=up.before_body.indexOf(tagA),b=up.before_body.indexOf(tagB);
 check("only owned block edited",up.after_body===up.before_body.slice(0,a)+up.block+up.before_body.slice(b+tagB.length));
 check("complete comment identities",same(pinText(up.before_body),up.before_pin)&&same(pinText(up.after_body),up.after_pin));
 return{schema:"p196.e8-phase-eight-two-prefix-crop37.author-static-checks.v1",status:"PASS_SOURCE_API_DEPENDENCY_BINDINGS",check_count:checks.length,failed:0,checks,source:api.source,public_endpoints:api.public_endpoint_names,accepted_logical_prerequisites:103,pending_provider_imports:0,actual_input_map:null,source_compiled:false,finite_checks_separate:3776,new_kernel_credit:0};
})