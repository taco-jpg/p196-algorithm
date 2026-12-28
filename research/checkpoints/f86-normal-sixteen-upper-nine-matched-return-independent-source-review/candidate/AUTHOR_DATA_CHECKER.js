function decls(t){const ms=[...t.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|abbrev|def|example)\s*([A-Za-z_][A-Za-z0-9_'.]*)?/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??t.length;const other=t.slice(m.index,end).search(/^(?:#print|end\s|namespace\s)/m);if(other>=0)end=m.index+other;const raw=t.slice(m.index,end);return{kind:m[2],name:m[2]==="example"?"example":m[3],start:m.index,end,text:raw,header:raw.split(":=")[0].trimEnd(),body:raw.slice(raw.indexOf(":=")+2).trim()};});}
function binderNames(h){const m=h.match(/^(?:private\s+)?theorem\s+\S+/);if(!m)throw Error("theorem header");let p=m[0].length,out=[];while(p<h.length){while(/\s/.test(h[p])&&p<h.length)p++;if(h[p]!== "(")break;let depth=0,start=p;do{if(h[p]==="(")depth++;if(h[p]===")")depth--;p++;}while(depth&&p<h.length);const inner=h.slice(start+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("binder colon");out.push(...inner.slice(0,colon).trim().split(/\s+/));}return out;}
function expandText(text,templates){
 function atomAt(t,p){while(/\s/.test(t[p]||"")&&p<t.length)p++;const start=p;if(t[p]==="("){let depth=0;do{if(t[p]==="(")depth++;if(t[p]===")")depth--;p++;}while(depth&&p<t.length);if(depth)throw Error("Unbalanced term");return{arg:t.slice(start,p),end:p};}const m=t.slice(p).match(/^[A-Za-z_][A-Za-z0-9_'.]*|^[0-9]+/);if(!m)throw Error("Missing atom near "+t.slice(p,p+70));return{arg:m[0],end:p+m[0].length};}
 function one(t,name,def){let out="",at=0,scan=0;for(;;){const ix=t.indexOf(name,scan);if(ix<0)break;const before=t[ix-1]||"",after=t[ix+name.length]||"";if(/[A-Za-z0-9_'.]/.test(before)||/[A-Za-z0-9_'.]/.test(after)){scan=ix+name.length;continue;}let p=ix+name.length;const vals=[];for(const _ of def.args){const a=atomAt(t,p);vals.push(a.arg);p=a.end;}const map=Object.fromEntries(def.args.map((v,j)=>[v,"("+vals[j]+")"]));const body=def.body.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,w=>map[w]??w);out+=t.slice(at,ix)+"("+body+")";at=p;scan=p;}return out+t.slice(at);}
 let t=text;for(const [name,def] of Object.entries(templates))t=one(t,name,def);return t;
}
function verifyUpperMatchedReturn(files,H){
 const rows=[];const check=(name,v)=>rows.push({name,pass:!!v}),same=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=t=>H.fingerprint(t);
 const api=JSON.parse(files["PUBLIC_INTERFACES.json"]),scope=JSON.parse(files["SOURCE_SCOPE.json"]),source=files[api.source.file],audit=files[api.audit.file],src=decls(source),lit=decls(audit),copies=JSON.parse(files["EXACT_COPY_BINDINGS.json"]),templates=JSON.parse(files["LITERAL_EXPANSION_TEMPLATES.json"]).templates;
 check("complete_source_pin",same(fp(source),api.source));check("complete_audit_pin",same(fp(audit),api.audit));
 check("four_public_endpoints",api.public_interfaces.length===4&&src.filter(d=>d.text.startsWith("theorem ")).length===4);
 for(const endpoint of api.public_interfaces){const d=src.find(x=>x.name===endpoint.name),a=lit.find(x=>x.name==="literal_"+endpoint.name);check("full_source_header_"+endpoint.name,d?.header===endpoint.source_header);check("full_literal_header_"+endpoint.name,a?.header===endpoint.literal_header);check("ordered_arguments_"+endpoint.name,eq(binderNames(d.header),endpoint.args)&&endpoint.arity===endpoint.args.length);check("whole_literal_application_"+endpoint.name,a.body.replace(/\s+/g," ").trim()==="by exact P196.Research."+api.module+"."+endpoint.name+" "+endpoint.args.join(" "));}
 const actual=api.public_interfaces.at(-1),parent=decls(files["reference/UpperNineAncestorRun.lean.txt"]).find(d=>d.name==="same_u26_nine_one_nine_upper_has_finite_matched_exit"),oldAudit=decls(files["reference/UpperNineAncestorRunAudit.lean.txt"]).find(d=>d.name==="literal_same_u26_nine_one_nine_upper_has_finite_matched_exit");
 const result=h=>h.slice(h.indexOf(" :\n")+3),tel=h=>h.slice(h.indexOf("\n")+1,h.indexOf(" :\n"));
 check("entire_parent_source_result_exact",api.entire_checked_parent_source_conclusion===result(parent.header));
 check("entire_parent_literal_result_exact",api.entire_checked_parent_literal_conclusion===result(oldAudit.header));
 check("actual51_source_telescope_exact",tel(actual.source_header)===tel(parent.header)&&actual.arity===51);
 check("actual51_literal_telescope_exact",tel(actual.literal_header)===tel(oldAudit.header));
 check("whole_parent_source_retained",actual.source_header.includes("("+result(parent.header)+") ∧"));
 check("whole_parent_literal_retained",actual.literal_header.includes("("+result(oldAudit.header)+") ∧"));
 check("actual_application_51_exact",src.find(d=>d.name===actual.name).body.includes("same_u26_nine_one_nine_upper_has_finite_matched_exit\n    "+actual.args.join(" ")));
 check("actual_same_selected_j_base",src.find(d=>d.name===actual.name).body.includes("current.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374 u39nine")&&src.find(d=>d.name===actual.name).body.includes("exact ⟨j,base,after,returns,run,later⟩"));
 check("no_new_actual_public_premises",api.new_actual_public_premises===0&&scope.boundary.additional_actual_public_premises===0);
 for(const cp of copies.copies){const d=src.find(x=>x.name===cp.name),origin=decls(files[cp.supplier]).find(x=>x.name===cp.name);check("complete_copy_"+cp.name,d.header===origin.header&&d.body===origin.body&&source.slice(cp.source_character_offset,cp.source_character_offset+origin.text.length)===origin.text&&same(fp(origin.text),cp.exact_whole_declaration));check("copy_offsets_"+cp.name,source.indexOf(origin.text)===cp.source_character_offset&&files[cp.supplier].indexOf(origin.text)===cp.supplier_character_offset);check("unique_copy_"+cp.name,source.split(origin.text).length===2&&cp.visibility_changed===false);}
 check("twelve_exact_copies",copies.count===12&&copies.copies.length===12);
 check("only_two_new_private_proofs",eq(src.filter(d=>d.text.startsWith("private theorem ")&&!copies.copies.some(c=>c.name===d.name)).map(d=>d.name),copies.new_private_proofs));
 for(const name of ["MatchedArrival","MatchedReturn"])check("definition_template_"+name,src.find(d=>d.name===name).body===templates[name].body);
 for(const endpoint of api.public_interfaces.slice(0,-1)){check("literal_expansion_"+endpoint.name,expandText(endpoint.source_header.replace(/^theorem /,"theorem literal_"),templates)===endpoint.literal_header);check("literal_no_unexpanded_local_alias_"+endpoint.name,!/\b(?:MatchedArrival|MatchedReturn|UpperNineState|FutureEntry|UpperFourSixRows|Matched|UpperMismatch|LowerMismatch|T|R|Q)\b/.test(endpoint.literal_header));}
 const arrival=src.find(d=>d.name==="same_upper_matched_arrival_returns").body,bridge=src.find(d=>d.name==="same_upper_run_exit_returns").body;
 for(const use of ["upper_four_next_scalar","same_zero_predecessor_double_high_impossible","same_one_predecessor_reflected_one_zero_one_impossible","same_six_rows_exclude_next_lower","same_matched_ancestor_phase_step","matched_terminal_room"])check("existing_supplier_call_"+use,arrival.includes(use));
 check("preserves_low_C_one",templates.MatchedReturn.body.includes("FutureEntry (Q U L) L i")&&templates.FutureEntry.body.includes("carry (nextColumns (nextColumns q L) (L + 1)) i = 1"));
 check("future_transfer_is_conditional",templates.MatchedReturn.body.includes("(Q U L i = 9 → FutureEntry (Q U L) L (i + 1))"));
 check("base_choices_exact",templates.MatchedReturn.body.includes("(base = 2 ∨ base = 3 ∨ base = 5)"));
 check("same_existing_six_row_relation",templates.MatchedReturn.body.includes("UpperFourSixRows (U i) (T U L i) (R U L i) (Q U L i)"));
 check("width_is_a_conclusion",templates.MatchedReturn.body.includes("i + 2 < V")&&arrival.includes("matched_terminal_room A V (i + 1) nextBase hi hHead hGrowA nextMatch"));
 check("predecessor_exact_index_join",bridge.includes("have prevPlus : (j - 1) + 1 = j")&&bridge.includes("run (j - 1) (by omega) (by omega)"));
 check("next_upper_excluded_by_low_carry",arrival.includes("upper.2.1.symm.trans nextLow")&&arrival.includes("using row_low A (i + 1)"));
 check("checked_frame_cuts_reused",src.find(d=>d.name==="future_entry_nine_successor").body.includes("NormalSixteenSixRowsFutureCut.frame_future_cuts"));
 check("no_native_or_placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source)&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(audit));
 check("one_explicit_import",eq(source.match(/^import .+$/gm),["import NormalSixteenUpperNineAncestorRun"]));
 check("four_source_axiom_requests",(source.match(/^#print axioms /gm)||[]).length===4);
 check("four_literal_axiom_requests",(audit.match(/^#print axioms /gm)||[]).length===4);
 const cone=JSON.parse(files["DECLARED_IMPORT_CONE.json"]),old=JSON.parse(files["reference/PARENT_INPUT_BINDINGS.json"]),parentChecked=JSON.parse(files["reference/PARENT_CHECKED_COMPONENT.json"]);
 check("all66_inherited_inputs_exact",eq(cone.objects.slice(0,66),old.objects));
 check("sole_added_parent_object",cone.objects.length===67&&cone.count===67&&cone.objects[66].module==="NormalSixteenUpperNineAncestorRun"&&same(cone.objects[66].binding,parentChecked.object));
 check("unique67_modules",new Set(cone.objects.map(x=>x.module)).size===67);
 check("runtime1476_reference_exact",cone.unchanged_runtime_map.count===1476&&old.runtime_and_standard.length===1476&&same(fp(files["reference/PARENT_INPUT_BINDINGS.json"]),cone.unchanged_runtime_map.binding));
 check("declared_not_restored",cone.physical_restoration_for_new_attempt===false&&cone.native_authority===null);
 check("parent_source_body_checked",same(fp(files["reference/UpperNineAncestorRun.lean.txt"]),parentChecked.source));
 check("parent_audit_body_checked",same(fp(files["reference/UpperNineAncestorRunAudit.lean.txt"]),parentChecked.audit));
 const suppliers=JSON.parse(files["SUPPLIER_BINDINGS.json"]);
 for(const [key,file] of [["current_ancestor","reference/SixRowsAncestorTransition.lean.txt"],["phase","reference/ActualAncestorPhaseClosure.lean.txt"],["future_cut","reference/SixRowsFutureCut.lean.txt"],["future_support","reference/FiveUpperFour.lean.txt"],["rows","reference/UpperFourSuccessor.lean.txt"],["ten","reference/UpperFourTenExclusion.lean.txt"],["sixteen","reference/UpperFourSixteenExclusion.lean.txt"]])check("whole_supplier_"+key,same(fp(files[file]),suppliers[key].source));
 check("ancestor_current_b284",suppliers.current_ancestor.commit==="b28475456a37f9815b5920f0edc95f00a093e4aa"&&JSON.parse(files["reference/ANCESTOR_CHECKED_PUBLICATION.json"]).commit===suppliers.current_ancestor.commit);
 const correction=JSON.parse(files["DRAFT_AUDIT_SELECTOR_CORRECTION.json"]);
 check("unexecuted_audit_draft_exact_inverse",audit.replace(correction.after_application,correction.before_application)===files["history/UNEXECUTED_AUDIT_ARGUMENT_DRAFT.lean.txt"]);
 check("no_new_native_or_finite_search",scope.limitations.component_native_started===0&&scope.limitations.old_scalar_suite_rerun===false&&scope.limitations.new_finite_exploration_performed===false);
 check("no_closure_overclaim",scope.limitations.all_six_row_full_state_closure_claimed===false&&scope.limitations.contradiction_claimed===false&&scope.limitations.unconditional_reflected_C_one_claimed===false);
 check("source_only_no_object_admission",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.limitations.new_object===null&&scope.limitations.canonical_pool_admission===false);
 return{schema:1,status:rows.every(x=>x.pass)?"PASS_SOURCE_DATA_UNCOMPILED":"FAIL",check_count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,records:rows,Lean_executions:0,old_native_or_scalar_reruns:0};
}

