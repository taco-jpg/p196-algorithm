function buildPart03FreshControl(i,H,U) {
 const parse=k=>JSON.parse(i[k]), clone=v=>JSON.parse(JSON.stringify(v));
 const require=(p,m)=>{if(!p)throw Error(m);};
 const q=v=>JSON.stringify(JSON.stringify(v));
 const lineTuple=v=>"("+v.map(JSON.stringify).join(", ")+(v.length===1?",":"")+")";
 const old=parse("basis_catalog"), api=parse("source_api"), pi=parse("source_peer_index");
 const receipt=parse("failure_receipt"), summary=parse("failure_summary"), config=parse("config");
 require(H(i.source).git_blob===api.source.git_blob&&H(i.driver).git_blob===api.driver.git_blob,"Exact selected source/driver");
 require(receipt.source.git_blob===api.old_source.git_blob&&receipt.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&receipt.invocations===1&&receipt.stages.compile.exit_code===1&&receipt.stages.compile.wall_timeout===false,"Exact consumed immediate predecessor");
 require(summary.run_id==="53302922422"&&summary.targets.length===6&&summary.targets.slice(1).every(t=>t.status==="UNENTERED_BLOCKED"&&t.invocations===0&&t.original_entry===null),"Held five original zero rows");
 const review={status:"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING",selected_source_ids:[api.source.git_blob],source:api.source,author:api.AUTHOR,complete_author_API:H(i.source_api),peer:pi.peer,complete_peer_API:pi.complete_peer_api,mandatory_peer_API_route:pi.mandatory_api_route,peer_INDEX:H(i.source_peer_index),exact_delta:api.delta,prior_closed_source_basis:old.sources[0].source_review,mathematical_review_repeated:false,native_entries:0};
 const predecessor={source:api.old_source,receipt:H(i.failure_receipt),original_summary:H(i.failure_summary),original_run_id:summary.run_id,original_job_id:165072609087,original_head:summary.head,input_manifest:receipt.input_manifest,original_binding_identity:receipt.original_entry.binding_identity,original_binding_commit:receipt.original_entry.commit,original_binding_path:receipt.original_entry.binding_path,status:receipt.status,invocations:1,compile_exit_code:1,elapsed_seconds:receipt.stages.compile.elapsed_seconds,wall_timeout:false,measured_site:"input_family_two_shape, original line 636: flatMap singleton versus map",exact_repair_delta:api.delta,disposition:"CONSUMED_ORIGINAL_LOCAL_PROOF_REJECTION_NO_OBJECT_NO_REPLAY",historical_source_basis:old.sources[0].predecessor};
 const row=clone(old.sources[0]);
 row.source_identity=api.source;row.full_source_utf8=i.source;row.source_review=review;row.predecessor=predecessor;
 row.original_catalog_sequence=null;row.full_topological_sequence=1;row.entry_kind="FRESH_ORIGINAL";row.native_entries_at_preparation=0;
 row.diagnostics=i.source.split(/\r?\n/).flatMap((s,k)=>/^[ \t]*#check[^\r\n]*$/.test(s)?[{line:k+1,text:s.trimStart(),name:""}]:[]);
 require(row.diagnostics.length===api.ordered_diagnostic_names.length&&row.diagnostics.length===82,"Exact 82 diagnostic records");
 row.diagnostics.forEach((d,k)=>d.name=api.ordered_diagnostic_names[k]);
 row.literal_diagnostic_directives=row.diagnostics.map(d=>d.text);row.ordered_diagnostic_names=api.ordered_diagnostic_names;
 row.literal_audit_directives=[...i.source.matchAll(/^[ \t]*(#print[ \t]+axioms[ \t]+\S+)[ \t]*$/gm)].map(m=>m[1]);
 require(row.literal_audit_directives.length===1&&row.literal_audit_directives[0]===api.audit_bindings[0].source_directive,"Source audit grouped without LF");
 row.audit_bindings=api.audit_bindings;row.imported_type_bindings=api.imported_type_bindings;
 require(row.imported_audit_source_utf8===i.driver&&JSON.stringify(row.imported_audit_source_identity)===JSON.stringify(api.driver),"Literal full imported driver");
 const catalog={...old,schema:config.catalog_schema,source_count:1,sources:[row],total_union_after_all_selected_PASS:15,audit_vector:[1],imported_full_type_vector:[1],source_diagnostic_vector:[82],ordered_inline_audits:api.ordered_public_audits,ordered_imported_audits:api.ordered_imported_audits,selected_target_dependencies:[],exact_project_imports:[{module:row.module,imports:row.imports}],qualification:"One fresh measured local proof repair, fourteen unchanged qualified copies. Five old first-continuation consumers stay held and excluded; no continuation is authorized."};
 const oldcode=i.basis_controller, functions=U.pythonFunctionSpans(oldcode), donor=U.pythonFunctionSpans(i.fresh_donor), edits=[];
 const change=(start,before,after,label)=>{require(oldcode.slice(start,start+before.length)===before,"Old span "+label);edits.push({start,before,after,label});};
 const one=(text,a,b,label)=>{require(text.split(a).length===2,"Unique replacement "+label);return text.replace(a,b);};
 const globalLine=(name,after)=>{const re=new RegExp("^"+name+" = [^\\n]*","m"),m=oldcode.match(re);require(m,"Global "+name);change(m.index,m[0],after,name);};
 const globalJSON=(name,value)=>{const p=U.pythonJSONConstant(oldcode,name);change(p.start,p.before,name+" = json.loads("+q(value)+")",name);};
 const globalDelete=name=>{const p=U.pythonJSONConstant(oldcode,name);change(p.start,p.before,"",name+" removed");};
 const fn=(name,after)=>change(functions[name].start,functions[name].text,after,name);
 const source=api.source.git_blob;
 const excludeLine=oldcode.match(/^EXCLUDED_PRIOR_SOURCES = (.*)$/m)[1];
 const excluded=[...new Set([...(excludeLine.match(/[0-9a-f]{40}/g)||[]),...old.sources.map(t=>t.source_identity.git_blob)])];
 require(!excluded.includes(source),"Fresh source not excluded");
 globalLine("PREFIX","PREFIX = "+JSON.stringify(config.prefix));
 globalLine("ROOT",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(config.stem+"-")+' + RUN)');
 globalLine("CLAIM_MARKER","CLAIM_MARKER = "+JSON.stringify(config.claim_marker));
 globalLine("TARGET_SOURCES","TARGET_SOURCES = "+lineTuple([source]));
 globalLine("EXCLUDED_PRIOR_SOURCES","EXCLUDED_PRIOR_SOURCES = "+lineTuple(excluded));
 globalLine("ROOT_ADMISSION_BEGIN","ROOT_ADMISSION_BEGIN = "+JSON.stringify("<!-- "+config.admission_schema+" -->"));
 globalLine("ROOT_ADMISSION_END","ROOT_ADMISSION_END = "+JSON.stringify("<!-- /"+config.admission_schema+" -->"));
 const spec=clone(U.pythonJSONConstant(oldcode,"TARGET_SPECS").value[0]);
 Object.assign(spec,{source:api.source,predecessor,diagnostic_directives:row.literal_diagnostic_directives,diagnostic_names:row.ordered_diagnostic_names,entry_kind:"FRESH_ORIGINAL"});
 globalJSON("TARGET_SPECS",[spec]);globalJSON("SOURCE_REVIEW",review);
 globalJSON("IMPORTED_DRIVERS",{[row.module]:{identity:api.driver,text:i.driver}});
 for(const name of ["ZERO_ENTRY_POLICY_PIN","ZERO_ENTRY_POLICY"])globalDelete(name);
 for(const name of ["CONTINUED_SOURCES","CONTINUATION_PREFIX","CONTINUATION_ENTRY_PREFIX","ZERO_ENTRY_AUTHORITIES","ZERO_ENTRY_CONTROLLER_BYTES"])globalLine(name,"");
 for(const name of ["validate_zero_entry_evidence","current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"])fn(name,"");
 for(const name of ["root_binding_expected","read_root_binding","reserve_original","check_target","api"])fn(name,donor[name].text);
 let rootAuthority=donor.root_file_creation_authority.text;
 rootAuthority=one(rootAuthority,"FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1",config.admission_schema,"admission schema");
 rootAuthority=one(rootAuthority,"len(ids) > 9","len(ids) > 1","one original admission bound");
 fn("root_file_creation_authority",rootAuthority);
 let deadline=functions.configure_deadline.text;
 deadline=one(deadline,'"continuation_guard_actual_seconds": ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"]','"unused_conservative_guard_reserve_basis_seconds": 60',"retained conservative reserve, no continuation policy");
 deadline=one(deadline,'"continuation_guard_reserved_seconds_per_stage": 120','"retained_extra_reserve_seconds_per_stage": 120',"retained conservative reserve label");
 fn("configure_deadline",deadline);
 let pf=functions.preflight.text;
 const replacements=[
 ['M["unentered_original_admissions"] != list(CONTINUED_SOURCES)','M["unentered_original_admissions"] != []'],
 ['ONE_FRESH_OBSERVATION_REPAIR_AND_FIVE_ORIGINAL_ZERO_ENTRY_CONTINUATIONS_CURRENT14_NO_REPLAY',config.disposition],
 ['Exact repaired Part03 and unchanged-five closed source reviews differ','Exact fresh Part03 local repair source review differs'],
 ['Exact six reviewed Observation source catalog','Exact fresh Part03 Observation source catalog'],
 ['ORIGINAL196_OBSERVATION_STACK_REPAIR_SIX_CURRENT14_SOURCE_CATALOG_V1',config.catalog_schema],
 ['len(TARGETS) != 6 or len(TARGET_SPECS) != 6','len(TARGETS) != 1 or len(TARGET_SPECS) != 1'],
 ['Exactly one fresh repaired Part03 and five unchanged continuations are selected','Exactly one fresh repaired Part03 is selected'],
 ['target["original_catalog_sequence"] != (None if index == 1 else index + 3)','target["original_catalog_sequence"] is not None'],
 ['target["entry_kind"] != ("FRESH_ORIGINAL" if index == 1 else "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION")','target["entry_kind"] != "FRESH_ORIGINAL"'],
 ['CATALOG["audit_vector"] != [1, 0, 0, 0, 0, 9]','CATALOG["audit_vector"] != [1]'],
 ['CATALOG["imported_full_type_vector"] != [1, 4, 4, 4, 4, 19]','CATALOG["imported_full_type_vector"] != [1]'],
 ['Exact five-edge Observation policy or audit vector differs','Exact zero-edge Observation policy or audit vector differs'],
 ['    validate_zero_entry_evidence()\n    assert_continuation_paths_absent()\n',''],
 ['"source_commit": HEAD, "targets": 6, "inline_audits": 10, "imported_audits": 10,','"source_commit": HEAD, "targets": 1, "inline_audits": 1, "imported_audits": 1,'],
 ['"imported_full_type_assertions": 36, "source_diagnostic_lines": 222,','"imported_full_type_assertions": 1, "source_diagnostic_lines": 82,']
 ];
 for(const [a,b]of replacements)pf=one(pf,a,b,"preflight "+a.slice(0,60));
 fn("preflight",pf);
 let upload=functions.upload_package.text;
 upload=one(upload,"original196-prebadge-observation-part03-stack-repair-five-continuations-current14-artifact-only-",config.stem+"-","actual uploader namespace");
 fn("upload_package",upload);
 const ordered=edits.slice().sort((a,b)=>a.start-b.start);
 for(let n=1;n<ordered.length;n++)require(ordered[n-1].start+ordered[n-1].before.length<=ordered[n].start,"Nonoverlapping exact spans");
 let current=oldcode;for(const e of ordered.slice().reverse())current=current.slice(0,e.start)+e.after+current.slice(e.start+e.before.length);
 let shift=0;for(const e of ordered){e.after_start=e.start+shift;shift+=e.after.length-e.before.length;}
 let reverse=current;for(const e of ordered.slice().reverse()){require(reverse.slice(e.after_start,e.after_start+e.after.length)===e.after,"Inverse span "+e.label);reverse=reverse.slice(0,e.after_start)+e.before+reverse.slice(e.after_start+e.after.length);}require(reverse===oldcode,"Exact controller inverse");
 const cf=U.pythonFunctionSpans(current),inventory={total:Object.keys(cf).length,basis_literal:[],fresh_donor_literal:[],adapted:[],removed:[]};
 for(const [name,f]of Object.entries(cf)){if(functions[name]?.text===f.text)inventory.basis_literal.push(name);else if(donor[name]?.text===f.text)inventory.fresh_donor_literal.push(name);else inventory.adapted.push(name);}
 for(const name of Object.keys(functions))if(!cf[name])inventory.removed.push(name);
 for(const name of ["limit_child","required_run","run_process","require_entry_budget"])require(cf[name].text===functions[name].text,"Literal process guard "+name);
 for(const [name,f]of Object.entries(functions))if(name.startsWith("validate_")&&name!=="validate_zero_entry_evidence")require(cf[name].text===f.text,"Literal copied qualification "+name);
 require(!/\b(?:CONTINUED_SOURCES|ZERO_ENTRY_POLICY|ZERO_ENTRY_AUTHORITIES|CONTINUATION_PREFIX|CONTINUATION_ENTRY_PREFIX|ZERO_ENTRY_CONTROLLER_BYTES)\b/.test(current),"No active continuation globals");
 const delta={schema:"P196_PART03_FRESH_ONE_CURRENT14_EXACT_CONTROLLER_DELTA_V1",offset_unit:"UTF16_CODE_UNITS",offset_semantics:"ALL_BEFORE_OFFSETS_IN_ORIGINAL_SOURCE; ALL_AFTER_OFFSETS_IN_CURRENT_SOURCE",before:H(oldcode),after:H(current),spans:ordered,function_inventory:inventory};
 return{controller:current,catalog:JSON.stringify(catalog,null,2)+"\n",review,predecessor,excluded,spec,delta:JSON.stringify(delta,null,2)+"\n",inventory};
}