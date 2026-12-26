function verifyTenFiveZeroEighteenPeer(I, gitBlob, inverse) {
  const out=[];
  const check=(name,ok,evidence=null)=>{if(!ok)throw Error(name);out.push({name,pass:true,evidence});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const F=I.files,G=F.generic,N=F.numeric,A=JSON.parse(F.api),T=JSON.parse(F.types);
  const endpoints=T.endpoints;
  const count=(s,x)=>s.split(x).length-1;
  const imports=s=>[...s.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]);
  const decl=(s,name)=>{const start=s.search(new RegExp("^private theorem "+name+"\\b","m"));if(start<0)throw Error("missing "+name);const rest=s.slice(start),m=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(rest);return rest.slice(0,m?m.index:rest.length).trimEnd();};
  const args=type=>{const a=[];let d=0,start=-1;for(let i=type.indexOf("\n");i<type.length;i++){if(type[i]==="("){if(d===0)start=i;d++;}else if(type[i]===")"){d--;if(d===0){const x=type.slice(start+1,i),c=x.indexOf(":");if(c<0)throw Error("binder");a.push(...x.slice(0,c).trim().split(/\s+/));}}else if(type[i]===":"&&d===0)break;}return a;};
  check("six_complete_selected_file_identities",Object.entries(I.pins).every(([k,p])=>typeof F[k]==="string"&&gitBlob(F[k])===p));
  check("three_public_endpoints_and_metadata",endpoints.length===3&&eq(A.modules.flatMap(m=>m.endpoints),endpoints)&&eq(endpoints.map(e=>e.explicit_arguments),[23,10,10])&&A.scope.total_explicit_arguments===43);
  const parsed=endpoints.map(e=>({name:e.name,args:args(e.full_type)}));
  check("independently_parsed_full_argument_telescope",parsed.every((p,i)=>eq(p.args,endpoints[i].argument_names)&&p.args.length===endpoints[i].explicit_arguments),parsed);
  check("source_full_headers_at_actual_proof_boundary",endpoints.every((e,i)=>count(i?N:G,e.full_type+" := by")===1));
  check("all_imported_full_headers_and_unspecialized_terms",endpoints.every((e,i)=>{const s=i?F.numericAudit:F.genericAudit,h=e.full_type.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");return count(s,h+" := by")===1&&s.includes("exact "+e.fully_qualified_name+" "+args(e.full_type).join(" "));}));
  check("three_source_prints_and_three_imported_prints",endpoints.every((e,i)=>(i?N:G).includes("#print axioms "+e.name)&&(i?F.numericAudit:F.genericAudit).includes("#print axioms "+e.fully_qualified_name)));
  check("exact_direct_source_and_API_import_edges",eq(imports(G),A.modules[0].imports.map(x=>x.module))&&eq(imports(N),A.modules[1].imports.map(x=>x.module))&&imports(G).length===2&&imports(N).length===1);
  check("all_three_old_source_identities",gitBlob(I.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&gitBlob(I.f04e)==="f04e9e2f4765d95b7999527cb6730768a964c6d7"&&gitBlob(I.growingFiveTwo)==="25137efc804f29b5b1fdb1571764fd975dac8db3");
  const helperNames=["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission","growing_width_three_mirror"];
  check("four_geometry_helper_declarations_exact",helperNames.every(n=>decl(G,n)===decl(I.previousGeneric,n)),helperNames);
  check("canonical_transport_helper_exact",decl(N,"canonical_step_pair_predecessor")===decl(I.previousNumeric,"canonical_step_pair_predecessor"));
  const profiles=A.support_profiles.map(p=>{
    const a=G.indexOf("def "+p.name+" "),b=G.indexOf("\n\n",a);
    const text=G.slice(a,b);
    return {name:p.name,coefficients:p.coeff,low:p.low,high:p.high,exact:p.coeff.every((v,i)=>text.includes("q "+i+" = "+v))&&p.low.every((v,i)=>text.includes("carry q "+(i+1)+" = "+v))&&p.high.every((v,i)=>text.includes("carry q (L-"+(i+1)+") = "+v))};
  });
  check("three_twelve_fact_profile_definitions_match_API",profiles.length===3&&profiles.every(p=>p.exact),profiles);
  check("two_public_growth_obstructions_reused_once",count(G,"False.elim (growing_ten_five_zero_impossible q L hq")===1&&count(G,"False.elim (growing_five_two_impossible q L hq")===1);
  check("generic_complete_three_SAME_joins_and_no_input_clocks",["hvc : ∀ i, i < C → nextColumns v V i = c i","hcb : ∀ i, i < B → nextColumns c C i = b i","hba : ∀ i, i < A → nextColumns b B i = a i"].every(x=>endpoints[0].full_type.includes(x))&&!/\(h[A-Za-z0-9_]*\s*:\s*carry/.test(endpoints[0].full_type)&&endpoints[0].full_type.includes("(hW : 4 ≤ nextWidth a A)"));
  check("fourth_width_three_case_is_explicit",G.includes("have hL3 : L = 3 := by omega")&&G.includes("growing_width_three_mirror q L hL3 hG")&&G.includes("have hWL : 4 ≤ L+1"));
  check("both_last_reflected_branches_retained",G.includes("(q 1 = 4 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0)")&&G.includes("(q 1 = 13 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)")&&G.includes("have hq2 : q 2 = 8 ∨ q 2 = 17")&&G.includes("rcases hq2 with height | hseventeen"));
  check("four_real_numeric_ancestors_and_actual_time",["canonical_step_pair_predecessor (orbit n 3) d L","canonical_step_pair_predecessor (orbit n 2) a A","canonical_step_pair_predecessor (orbit n 1) b B","canonical_step_pair_predecessor n c C hn hc"].every(x=>N.includes(x))&&N.includes("have hage : k-4+4 = k := by omega")&&N.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm"));
  check("ordinary_Lean_and_explicit_options",[G,N].every(s=>!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab|macro|by_contra|congrArg2)\b/.test(s)&&["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 2000000"].every(x=>s.includes("set_option "+x))));
  check("all_results_exact_False_with_actual_k_ge4",endpoints.every(e=>e.result==="False"&&e.full_type.endsWith(": False"))&&endpoints[2].full_type.includes("(hk : 4 ≤ k)")&&endpoints[1].full_type.includes("(hd : Canonical (orbit n 4) d L)")&&endpoints[2].full_type.includes("(hd : Canonical (orbit 196 k) d L)"));
  const inverseRecords=inverse.files.map(f=>{
    let value=f.before;
    for(const s of f.stages){if(value.slice(s.position,s.position+s.from.length)!==s.from)throw Error("forward position");value=value.slice(0,s.position)+s.to+value.slice(s.position+s.from.length);}
    const forward=value===f.after&&Object.values(F).includes(value);
    for(const s of [...f.stages].reverse()){if(value.slice(s.position,s.position+s.to.length)!==s.to)throw Error("reverse position");value=value.slice(0,s.position)+s.from+value.slice(s.position+s.to.length);}
    return {path:f.path,source:f.after_git_blob,forward_exact:forward,inverse_exact:value===f.before,identity_exact:gitBlob(f.before)===f.before_git_blob&&gitBlob(f.after)===f.after_git_blob};
  });
  check("all_six_whole_creation_forward_and_inverse_pairs",inverseRecords.length===6&&inverseRecords.every(x=>x.forward_exact&&x.inverse_exact&&x.identity_exact),inverseRecords);
  return {schema:"p196-ten-five-zero-eighteen-independent-static-v1",status:"PASS_SOURCE_ONLY",checks:out.length,results:out,scope:"Static source/API checks only. No Lean, original controller, archive, provider or new census execution."};
}
