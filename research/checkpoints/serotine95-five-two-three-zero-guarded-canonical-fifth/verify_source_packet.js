function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

function verifyGuardedCanonicalFifth(I, U, G) {
  const checks=[]; const check=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",...(detail?{detail}: {})});
  const hash=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
  const source=I.source,audit=I.audit,ds=declarations(source),ps=ds.filter(d=>!d.private),examples=[...audit.matchAll(/^example([\s\S]*?):=/gm)];
  check("exact_source_pin",JSON.stringify(hash(source))===JSON.stringify(I.pins.source));
  check("exact_audit_pin",JSON.stringify(hash(audit))===JSON.stringify(I.pins.audit));
  check("two_public_endpoints",ps.length===2&&ps.every((d,i)=>d.name===I.names[i]));
  check("one_private_width_helper",ds.filter(d=>d.private).length===1&&ds[0].name==="one_five_ten_nine_width");
  check("four_exact_imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(I.imports));
  check("no_placeholders_or_custom_axioms",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(source));
  check("no_linter_suppression",!/set_option\s+linter\./.test(source));
  check("autoimplicit_false",source.includes("set_option autoImplicit false"));
  check("async_false",source.includes("set_option Elab.async false"));
  check("two_full_imported_examples",examples.length===2);
  const api={module:I.module,source_pair:I.pair_commit,source_status:"SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING",endpoints:[],full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_names:{},argument_counts:{},raw_type_bytes:{},trimmed_type_bytes:{}};
  for(let i=0;i<ps.length;i++){
    const d=ps[i],fqn=I.module+"."+d.name,names=binderNames(d.raw_type),ex=examples[i]?.[1]||"";
    check("public"+i+"_raw_audit_exact",d.raw_type===ex);
    check("public"+i+"_all_arguments_applied",audit.includes(fqn+" "+names.join(" ")));
    check("public"+i+"_arity",names.length===[10,17][i]);
    check("public"+i+"_fqn_print",source.includes("#print axioms "+fqn)&&audit.includes("#print axioms "+fqn));
    api.endpoints.push(fqn);api.full_public_types[fqn]=d.raw_type.trim();api.full_expanded_types[fqn]=ex.trim();api.raw_public_types[fqn]=d.raw_type;api.raw_expanded_types[fqn]=ex;api.argument_names[fqn]=names;api.argument_counts[fqn]=names.length;api.raw_type_bytes[fqn]=U.utf8encode(d.raw_type).length;api.trimmed_type_bytes[fqn]=U.utf8encode(d.raw_type.trim()).length;
  }
  check("all_prints_inside_namespace",source.lastIndexOf("#print axioms")<source.lastIndexOf("end "+I.module));
  check("width5_reflection",source.includes("have hi : W-1-1 = 3")&&source.includes("rw [hi,h1,h3] at hs"));
  check("width6_reflection",source.includes("have hi : W-1-2 = 3")&&source.includes("rw [hi,h2,h3] at hs"));
  check("width7_center_even",source.includes("have hcenter : q 3 + q 3 = 9")&&source.includes("[columnSum,reflected,h7,Nat.reduceSub]"));
  check("width_endpoint_existing_chain",source.includes(I.providers.chain.module+".actual196_five_two_three_zero_three_predecessor_profile"));
  check("composition_existing_bit_selection",source.includes(I.providers.selection.module+".actual196_five_two_three_zero_returned_bit_selection"));
  check("no_bit_supplier_reproof",!source.includes("actual196_returned_fourth_affine_parent_first_bit_zero"));
  check("original_width_guard5",ps.every(d=>d.raw_type.includes("(hW : 5 ≤ W)")));
  check("strengthened_width8",ps[0].raw_type.endsWith("8 ≤ W ")&&ps[1].raw_type.includes("8 ≤ W ∧"));
  for(const g of ["hdng","hdhigh","hnext5","he","hHe"])check("explicit_guard_"+g,api.argument_names[I.module+"."+I.names[1]].includes(g));
  check("same_actual_three_predecessors",["(k-1)) p W","(k-2)) q W","(k-3)) r (W-1)"].every(s=>ps[1].raw_type.includes(s)));
  check("q_p_d_fifth_composition",source.includes("(columnSum q W) (columnSum p W) (columnSum d W) W e H"));
  check("same_full_joins_at_fifth",source.includes("(hqp 4 (by omega)) (hpd 4 (by omega)) hnext5"));
  check("same_r_q_growing_join",source.includes("(hrq 4 (by omega)).trans hq4"));
  check("actual_delta_cut_used",source.includes("har hrg hr3 hrl4 hdeltac.symm hrout4 hcb hdelta hH"));
  check("no_input_e_shadow",!source.includes("∃ b c e : Nat"));
  check("retained_eleven_fifth_facts",["columnSum q W 4 = 9+H","columnSum p W 4 = 2*H","columnSum d W 4 = 5*H","carry (columnSum q W) (W-5) = 1","carry (columnSum p W) (W-5) = H","carry (columnSum d W) (W-5)+H = e","carry (columnSum q W) 5 = 1","carry (columnSum p W) 5 = 0","carry (columnSum d W) 5 = 0","columnSum r (W-1) 4 = 6+H+9*delta","carry (columnSum r (W-1)) 5 = delta"].every(s=>ps[1].raw_type.includes(s)));
  check("explicit_carry4_unfolding",source.includes("have hdl4 : carry (columnSum d W) 4 = 0 := by\n    change\n")&&source.includes("rw [h0,h1,h2,h3]"));
  check("source_only_qualification",source.includes("Source-only")&&source.includes("remain pending"));
  const providerBindings={};
  for(const [role,p] of Object.entries(I.providers)){
    check(role+"_source_pin",JSON.stringify(hash(p.source))===JSON.stringify(p.pin));
    const pd=declarations(p.source);providerBindings[role]=p.names.map(n=>{
      const found=pd.find(d=>!d.private&&d.name===n);check(role+"_"+n+"_public_present",!!found);
      return found?{theorem:p.module+"."+n,type:found.raw_type.trim(),raw_type:found.raw_type,argument_names:binderNames(found.raw_type)}:null;
    });
  }
  check("chain_original_width_guard",providerBindings.chain[0].type.includes("(hW : 5 ≤ W)"));
  check("selection_time_width_guards",providerBindings.selection[0].type.includes("(hk : 7 ≤ k)")&&providerBindings.selection[0].type.includes("(hW : 6 ≤ W)"));
  check("scalar_provider_premises_preserved",providerBindings.fifth[0].argument_names.length===24&&providerBindings.fifth[1].argument_names.length===15);
  check("foundation_symmetric_api_retained",I.foundation.signatures.columnSum_symmetric.includes("columnSum d L i = columnSum d L (L - 1 - i)"));
  check("foundation_carry_definition_retained",I.foundation.signatures.carry.includes("(q i + carry q i) / 10"));
  return {schema:"p196-five-two-three-zero-guarded-canonical-author-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,api,provider_bindings:providerBindings,native_execution:false,independent_review:false,original_requests:0};
}
