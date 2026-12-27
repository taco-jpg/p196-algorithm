function verifyPostSevenPrivateProjection(input,H,G){
  const checks=[],occurrences=[],diagnostics=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  function ck(id,pass,evidence={}){checks.push({id,pass:Boolean(pass),evidence});}
  const {source,baseline,foundation,late_fifteen,api,old_api,delta,prior_api,prior_mathematical_api,prior_derivation,original_mathematical_source,failed_log,failure,handoff,current_handoff,suppliers,crop_acceptance}=input;
  for(const [role,a]of Object.entries(input)){if(a&&typeof a.text==="string"){ck("full_text_pin:"+role,same(G.textPin(a.text),a.pin),a.pin);ck("full_readback:"+role,a.full_readback===true);}}
  for(const a of suppliers){ck("supplier_full_text_pin:"+a.label,same(G.textPin(a.text),a.pin),a.pin);ck("supplier_full_readback:"+a.label,a.full_readback===true);}
  const S=source.text,B=baseline.text,A=api.json,O=old_api.json,D=delta.json;
  const oldTarget=prior_api.json.targets.find(t=>t.module===A.module);
  const module="P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",qualified="NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace";
  const privateStructure="_private."+module+".0."+qualified;
  ck("exact_current_source",same(A.source,source.pin));
  ck("exact_baseline_source",same(A.baseline_source,baseline.pin));
  ck("delta_before",same(D.before,baseline.pin));ck("delta_after",same(D.after,source.pin));
  ck("delta_full_pin",same(A.exact_inverse,delta.pin));ck("prior_api_pin",same(A.prior_source_api,prior_api.pin));
  ck("handoff_current_source",same(current_handoff.json.source,source.pin));
  ck("handoff_current_api",same(current_handoff.json.source_api,api.pin));
  ck("historical_handoff_api",same(handoff.json.source_api,old_api.pin));
  ck("source_status_uncompiled",A.native_acceptance.compiled===false&&A.native_acceptance.new_accepted_modules===0&&A.native_acceptance.new_accepted_endpoints===0);
  const expected=[["high_bits","existingRemainingTraceHighBits",21],["low","existingRemainingTraceLow",31],["high","existingRemainingTraceHigh",40],["step","existingRemainingTraceStep",50],["left_low","existingRemainingTraceLeftLow",11],["even_bulk","existingRemainingTraceEvenBulk",7]];
  ck("six_exact_field_groups",same(D.changes,expected.map(([field,macro,occurrences])=>({field,macro,occurrences}))));
  let forward=B;
  for(const [field,macro,count]of expected){
    const rx=new RegExp("\\btr\\."+field+"\\b","g"),all=[...B.matchAll(rx)];
    ck("baseline_occurrence_count:"+field,all.length===count,{expected:count,actual:all.length});
    ck("current_occurrence_count:"+field,S.split("("+macro+" tr)").length-1===count);
    for(let i=0;i<all.length;i++){
      const m=all[i],line=B.slice(0,m.index).split("\n").length;
      occurrences.push({field,macro,ordinal:i,index_utf16:m.index,line,before:m[0],after:"("+macro+" tr)"});
      ck("receiver_is_trace:"+field+":"+i,B.slice(m.index,m.index+m[0].length)==="tr."+field,{line,index_utf16:m.index});
    }
    forward=forward.replace(rx,"("+macro+" tr)");
    ck("no_old_private_projection:"+field,!rx.test(S));
  }
  const marker="private theorem seventeen_phase_eight\n",displayMarker=D.insert_before;
  ck("author_display_marker_decodes_exactly",displayMarker.replace(/\\n/g,"\n")===marker,{author_marker:displayMarker,interpretation:"escaped display marker; verifier uses exact newline explicitly"});
  ck("unique_insertion_point",forward.split(marker).length===2);
  forward=forward.replace(marker,D.inserted_macro_block+marker);
  ck("exact_forward_source",forward===S);
  let reverse=S;ck("unique_inserted_macro_block",reverse.split(D.inserted_macro_block).length===2);
  reverse=reverse.replace(D.inserted_macro_block,"");
  for(const [field,macro]of expected)reverse=reverse.split("("+macro+" tr)").join("tr."+field);
  ck("exact_reverse_source",reverse===B);
  ck("all_replacements_accounted_for",occurrences.length===160&&D.replacement_count===160);
  const sourceDecls=[...S.matchAll(/^(private\s+)?(theorem|def|structure)\s+([A-Za-z_][A-Za-z_0-9]*)/gm)];
  ck("complete_own_decl_count",sourceDecls.length===13&&A.declarations.length===13&&A.declaration_count===13);
  ck("complete_own_decl_order",same(sourceDecls.map(x=>x[3]),A.declarations.map(x=>x.name)));
  for(const d of A.declarations){
    const old=oldTarget.declarations.find(x=>x.name===d.name),orig=prior_mathematical_api.json.declarations.find(x=>x.name===d.name);
    ck("own_decl_span:"+d.name,S.slice(d.start_utf16,d.end_utf16)===d.definition);
    ck("own_header_span:"+d.name,S.slice(d.start_utf16,d.type_end_utf16)===d.header&&d.type_end_utf16===d.start_utf16+d.header.length);
    ck("own_header_pin:"+d.name,same(G.textPin(d.header),d.header_pin));
    ck("own_definition_pin:"+d.name,same(G.textPin(d.definition),d.definition_pin));
    ck("own_header_preserved:"+d.name,d.header===old.header&&d.header===orig.header);
    let inv=d.definition;for(const [field,macro]of expected)inv=inv.split("("+macro+" tr)").join("tr."+field);
    ck("whole_proof_projection_only:"+d.name,inv===old.definition);
    ck("baseline_decl_span:"+d.name,B.slice(old.start_utf16,old.end_utf16)===old.definition);
    ck("declaration_visibility:"+d.name,d.private===old.private&&d.kind===old.kind);
  }
  ck("two_public_types",A.public_types.length===2&&A.public_endpoint_count===2);
  for(const p of A.public_types){const d=A.declarations.find(x=>x.name===p.name);ck("current_duplicate_public_record:"+p.name,same(p,d));ck("complete_public_definition_unchanged:"+p.name,p.definition===oldTarget.public_types.find(x=>x.name===p.name).definition);}
  const commandLines=t=>t.split("\n").filter(l=>/^(import |open |namespace |end |set_option |#print axioms )/.test(l));
  ck("commands_imports_options_prints_unchanged",same(commandLines(S),commandLines(B)));
  ck("exact_imports",same(A.imports,["P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"]));
  ck("fixed_options",same(A.options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
  const prints=S.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>A.namespace+"."+l.slice(14));
  ck("two_exact_axiom_prints",same(prints,A.printed_endpoints)&&prints.length===2);
  ck("no_forbidden_proof_terms",!/\b(sorry|admit|native_decide|implemented_by|unsafe)\b/.test(S)&&!/^axiom\b/m.test(S));
  ck("twelve_exact_macros",(S.match(/^macro "/gm)||[]).length===12&&A.private_aliases.length===6&&A.projection_aliases.length===6);
  for(const d of A.private_aliases){const old=oldTarget.private_aliases.find(x=>x.alias===d.alias);ck("existing_macro_span:"+d.alias,S.slice(d.start_utf16,d.end_utf16)===d.text);ck("existing_macro_pin:"+d.alias,same(G.textPin(d.text),d.text_pin));ck("existing_macro_unchanged:"+d.alias,d.text===old.text);}
  const bySha=Object.fromEntries(suppliers.map(s=>[s.pin.git_blob,s]));
  ck("nine_complete_supplier_sources",suppliers.length===9&&A.supplier_source_files.length===9&&new Set(suppliers.map(s=>s.pin.git_blob)).size===9);
  for(const s of A.supplier_source_files)ck("supplier_catalog_pin:"+s.role,same(bySha[s.pin.git_blob]?.pin,s.pin));
  ck("thirty_one_supplier_declarations",A.complete_supplier_declarations.length===31);
  const matchSupplier=(d,label)=>{const t=bySha[d.source.git_blob]?.text;
    ck("supplier_source:"+label,typeof t==="string");
    ck("supplier_definition_span:"+label,t?.slice(d.start_utf16,d.end_utf16)===d.definition);
    ck("supplier_header_span:"+label,t?.slice(d.start_utf16,d.type_end_utf16)===d.header&&d.type_end_utf16===d.start_utf16+d.header.length);
    ck("supplier_definition_pin:"+label,same(G.textPin(d.definition),d.definition_pin));
    ck("supplier_header_pin:"+label,same(G.textPin(d.header),d.header_pin));};
  for(const d of A.complete_supplier_declarations)matchSupplier(d,d.role+":"+d.name);
  for(const d of A.private_aliases)matchSupplier(d.supplier,d.alias);
  const trace=A.complete_supplier_declarations.find(x=>x.name==="PrefixTrace");
  const fields=[...trace.definition.matchAll(/^  ([a-z_]+) :/gm)].map(x=>x[1]);
  ck("exact_structure_fields",same(fields,expected.map(x=>x[0])));
  ck("private_trace_parameters",trace.header==="private structure PrefixTrace (A L H : Nat → Nat → Nat) : Prop");
  for(const [field,macro,count]of expected){
    const d=A.projection_aliases.find(x=>x.field===field),exact='macro "'+macro+'" : term =>\n  pure (Lean.mkIdent ((Lean.mkPrivateNameCore\n    `'+module+'\n    `'+qualified+').str "'+field+'"))';
    ck("projection_macro_exact:"+field,d?.text===exact);
    ck("projection_macro_span:"+field,S.slice(d.start_utf16,d.end_utf16)===d.text);
    ck("projection_macro_pin:"+field,same(G.textPin(d.text),d.text_pin));
    ck("projection_generated_name:"+field,d.expected_qualified_projection===privateStructure+"."+field);
    ck("projection_supplier_exact:"+field,same(d.supplier_structure.source,foundation.pin)&&d.supplier_structure.definition===trace.definition);
    ck("projection_occurrence_metadata:"+field,d.occurrences===count&&d.alias===macro);
    ck("projection_field_is_member:"+field,fields.includes(field));
    matchSupplier(d.supplier_structure,"projection:"+field);
  }
  const logLines=failed_log.text.split("\n"),BL=B.split("\n");
  const errRx=/\.lean:(\d+):(\d+): error: field '([^']+)' from structure '([^']+)' is private/;
  for(const l of logLines){const m=l.match(errRx);if(!m)continue;const line=Number(m[1]),col=Number(m[2]),field=m[3],structure=m[4],text=BL[line-1];diagnostics.push({line,column:col,field,structure,baseline_line:text});ck("observed_private_field:"+diagnostics.length,structure===privateStructure&&text.includes("tr."+field)&&expected.some(x=>x[0]===field),{line,column:col,field});}
  ck("all132_observed_field_errors",diagnostics.length===132);
  const observed=Object.fromEntries(expected.map(([f])=>[f,diagnostics.filter(d=>d.field===f).length]));
  ck("observed_error_field_counts",same(observed,{high_bits:0,low:31,high:40,step:50,left_low:11,even_bulk:0}),observed);
  ck("two_follow_on_unsolved_goals",(failed_log.text.match(/error: unsolved goals/g)||[]).length===2);
  ck("failed_prints_not_kernel_acceptance",failed_log.text.includes("sorryAx")&&A.native_acceptance.compiled===false);
  for(const second of [3,8])for(const bit of [0,1])ck("remaining_high13_goal:"+second+":"+bit,Math.floor((second+bit)/10)===0,{second,H13_10:bit});
  for(const name of ["six_clock_12","sixteen_clock_12"]){const d=A.declarations.find(x=>x.name===name);ck("high13_goal_field_references:"+name,d.definition.includes("(existingRemainingTraceHigh tr) 13 9")&&d.definition.includes("(existingRemainingTraceHighBits tr) 13 10")&&d.definition.includes("change H 13 9=(A 13 9+H 13 10)/10 at eqn"));}
  const actual=A.complete_supplier_declarations.find(x=>x.name==="actual_prefix_trace").definition;
  ck("same_k_R_actual_trace",actual.includes("(k : Nat) (R : Nat → List Nat) (hk : 0<k)")&&actual.includes("ReturningRightCaps (304*k) R")&&actual.includes("(hw : 4≤(R 0).length)")&&actual.includes("(fun u j => cell (fullRow k R u) j)")&&actual.includes("(fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)")&&actual.includes("(fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j)"));
  ck("trace_global_high_bits",trace.definition.includes("high_bits : ∀ u j, H u j≤1"));
  ck("trace_current_indices",trace.definition.includes("8≤j → j≤11"));
  ck("trace_clock_window",trace.definition.includes("∀ u, 8≤u → u≤12"));
  ck("phase13_scans_valid_outside_step_window",trace.definition.includes("high : ∀ u j")&&!trace.definition.split("high :")[1].split("step :")[0].includes("u≤12"));
  ck("width_four_terminal_successor",11<8+4&&12===8+4,{max_current:11,max_successor:12,width:4});
  ck("public_actual_trace_same_arguments",A.public_types.every(d=>d.definition.includes("existingRemainingActualPrefixTrace k R hk h hw")));
  ck("public_no_new_premises",A.public_types.every(d=>d.header===oldTarget.public_types.find(x=>x.name===d.name).header));
  ck("foundation_untouched",D.foundation_unchanged===foundation.pin.git_blob&&A.projection_repair_scope.foundation_acceptance==="PENDING_ACTUAL_NATIVE02_RESULT_INTAKE");
  ck("late_fifteen_untouched",D.late_fifteen_unchanged===late_fifteen.pin.git_blob&&A.projection_repair_scope.unchanged_late_fifteen===late_fifteen.pin.git_blob);
  ck("late_fifteen_direct_import_only",late_fifteen.text.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions");
  ck("crop_acceptance_exact",same(A.crop_acceptance,crop_acceptance.pin));
  ck("current_foundation_status_qualified",A.scope.pending_provider===foundation.pin.git_blob&&A.scope.provider_status==="NATIVE02_PRECEDING_GATE_PASSED_PENDING_ORIGINAL_RESULT_ROOT_ACCEPTANCE");
  ck("all_supplier_qualification_current",A.complete_supplier_declarations.every(d=>d.qualification.includes(foundation.pin.git_blob)&&!d.qualification.includes("235c")));
  ck("historical_wrong_spans_retained",O.public_types.every(d=>B.slice(d.start_utf16,d.end_utf16)===d.definition&&S.slice(d.start_utf16,d.end_utf16)!==d.definition));
  ck("metadata_correction_original_pin",same(A.metadata_correction.prior_api,old_api.pin)&&A.metadata_correction.source_unchanged===source.pin.git_blob&&A.metadata_correction.no_mathematical_source_change===true);
  function diff(a,b,p="",out=[]){if(same(a,b))return out;if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){for(const k of new Set([...Object.keys(a),...Object.keys(b)]))diff(a[k],b[k],p?p+"."+k:k,out);}else if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length){for(let i=0;i<a.length;i++)diff(a[i],b[i],p+"."+i,out);}else out.push({path:p,before:a,after:b});return out;}
  const mdiff=diff(O,A);
  for(const d of mdiff)ck("narrow_api_metadata_delta:"+d.path,/^(public_types\.[01]\.(start_utf16|type_end_utf16|end_utf16)|prior_observation|scope\.(new_exclusion|pending_provider|provider_status)|complete_supplier_declarations\.\d+\.qualification|metadata_correction)$/.test(d.path),{path:d.path});
  const PD=prior_derivation.json;
  let f=original_mathematical_source.text;let shift=0;
  for(const g of PD.groups){const at=g.old_start_utf16+shift;ck("prior_normalization_region:"+g.id,f.slice(at,at+g.old.length)===g.old&&at===g.new_start_utf16);f=f.slice(0,at)+g.new+f.slice(at+g.old.length);shift+=g.new.length-g.old.length;}
  ck("prior_normalization_forward",f===B);
  let r=B;for(const g of [...PD.groups].reverse()){ck("prior_normalization_reverse_region:"+g.id,r.slice(g.new_start_utf16,g.new_start_utf16+g.new.length)===g.new);r=r.slice(0,g.new_start_utf16)+g.old+r.slice(g.new_start_utf16+g.new.length);}
  ck("prior_normalization_reverse",r===original_mathematical_source.text);

  const DEP=input.prior_dependencies.json,ACC=input.accepted_crop_required101.json;
  ck("accepted101_full_record_count",Object.keys(ACC.records).length===101&&ACC.count===101);
  ck("historical100_full_record_count",Object.keys(DEP.original622_records).length===100&&DEP.original622_order.length===100);
  ck("same101_record_authority",same(DEP.accepted_crop.records_authority,input.accepted_crop_required101.pin));
  ck("historical_context_not_new_runtime_map",DEP.runtime_input_map===null&&DEP.compile_plan===null&&DEP.accepted_object_union_created===false);
  const cropModule="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
  ck("full_crop_record_exact",same(DEP.accepted_crop.complete_record,ACC.records[cropModule]));
  ck("crop_record_source_exact",ACC.records[cropModule].source_sha256===A.supplier_source_files.find(x=>x.role==="crop").pin.sha256);
  ck("current_foundation_only_logical_provider",DEP.pending_provider_count===1&&DEP.new_target_count===1&&DEP.logical_count===103&&DEP.target.module===A.module&&DEP.pending_suppliers[0].module===module);
  for(const name of DEP.original622_order){
    const r=DEP.original622_records[name],s=ACC.records[name];
    ck("complete_original_record:"+name,same(r,s));
    for(const dep of r.imports.filter(x=>x.startsWith("P196.")))ck("topological_original_import:"+name+":"+dep,DEP.original622_order.indexOf(dep)>=0&&DEP.original622_order.indexOf(dep)<DEP.original622_order.indexOf(name));
  }
  ck("foundation_exact_two_imports",same(foundation.text.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),["P196.NeutralNineCap.EightBulkLocalColumns",cropModule]));
  ck("unchanged_logical_import_edges",same(DEP.target.imports,A.imports));
  for(const s of A.supplier_source_files.filter(x=>x.role!=="prefix_foundation")){
    const declaration=A.complete_supplier_declarations.find(x=>x.source.git_blob===s.pin.git_blob);
    const matching=Object.entries(ACC.records).filter(([name,r])=>r.source_sha256===s.pin.sha256);
    ck("supplier_in_accepted101:"+s.role,matching.length===1,{module:matching[0]?.[0],source:s.pin});
  }

  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196.e8.postseven-private-projection-independent-checks.v1",source:source.pin,api:api.pin,baseline:baseline.pin,check_count:checks.length,pass_count:checks.length-failures.length,failures,checks,occurrences,observed_diagnostics:diagnostics,metadata_delta:mdiff,interpreted_insertion_marker:marker,compiler_invoked:false,accepted_modules_added:0};
}
