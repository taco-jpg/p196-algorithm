function checkFourthReview(I,B,H){
 const C=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,p)=>C.push({id,pass:!!p}),J=n=>JSON.parse(B[n]);
 for(const[n,r]of Object.entries(I.references))ck("whole_input:"+n,eq(H(B[n]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const S=B.source,A=B.audit,P=J("api"),M=J("metadata"),U=J("author_input");
 ck("source_origin_and_pin",P.source_origin_commit===I.source_origin.commit&&P.source_origin_path===I.source_origin.path&&eq(P.source_pin,H(S))&&eq(M.source,{path:I.source_origin.path,...H(S)}));
 ck("audit_origin_and_pin",P.audit_origin_commit===I.audit_origin.commit&&P.audit_origin_path===I.audit_origin.path&&eq(P.audit_pin,H(A))&&eq(M.audit,{path:I.audit_origin.path,...H(A)}));
 ck("actual_author_ancestry",I.metadata.source.sha===I.source_origin.commit&&eq(I.metadata.author.parents.map(x=>x.sha),[I.metadata.source.sha])&&eq(I.metadata.final.parents.map(x=>x.sha),[I.metadata.author.sha])&&I.metadata.final.sha===I.author_final);
 const decl=[...S.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:m[3],private:!!m[1],index:m.index,raw:S.slice(m.index+m[0].length,S.indexOf(":=",m.index+m[0].length))}));
 const pubs=decl.filter(x=>!x.private),es=[...A.matchAll(/^example\b/gm)],exs=es.map((m,i)=>{const q=A.indexOf(":=",m.index+m[0].length),e=i+1<es.length?es[i+1].index:A.indexOf("#print axioms",q);return{raw:A.slice(m.index+m[0].length,q),call:A.slice(q+2,e).trim().replace(/\s+/g," ")};});
 const args=raw=>{const out=[];let depth=0,start=0;for(let i=0;i<raw.length;i++){if(raw[i]===":"&&depth===0)break;if(raw[i]==="("){if(depth===0)start=i;depth++;}else if(raw[i]===")"){depth--;if(depth===0){const g=raw.slice(start+1,i);out.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}}}return out;};
 ck("14declarations_12private_2public",decl.length===14&&decl.filter(x=>x.private).length===12&&pubs.length===2&&exs.length===2&&P.full_endpoint_count===2&&P.explicit_imported_types===2);
 ck("module_namespace_import",P.module===I.module&&S.includes("namespace "+I.module)&&S.includes("end "+I.module)&&A.startsWith("import "+I.module+"\n"));
 ck("two_exact_imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("strict_options",[S,A].every(x=>x.includes("set_option autoImplicit false")&&x.includes("set_option Elab.async false")));
 ck("no_admitted_native_proofs",![S,A].some(x=>/^\s*(axiom|opaque)\s|\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b/gm.test(x)));
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],ep=I.module+"."+d.name,raw=d.raw,exp=exs[i].raw,order=args(raw);
  ck(d.name+":complete_source_audit_type",raw===exp&&H(raw).bytes===I.expected_raw_bytes[i]);
  ck(d.name+":four_complete_maps",P.raw_public_types[ep]===raw&&P.raw_expanded_types[ep]===exp&&P.full_public_types[ep]===raw.trim()&&P.full_expanded_types[ep]===exp.trim());
  ck(d.name+":exact_raw_type_pins",eq(P.public_type_pins[ep],H(raw))&&eq(P.expanded_type_pins[ep],H(exp))&&eq(M.raw_type_pins[ep],H(raw)));
  ck(d.name+":explicit_callers",eq(order,P.argument_order[ep])&&order.length===I.expected_callers[i]&&P.explicit_argument_counts[ep]===order.length&&exs[i].call===ep+" "+order.join(" "));
  ck(d.name+":full_axiom_commands",S.split("#print axioms "+ep+"\n").length===2&&A.split("#print axioms "+ep+"\n").length===2);
  ck(d.name+":preserved_parameter_guards",raw.includes("(hj : j ≤ 1)")&&raw.includes("(hu : u ≤ 1)")&&raw.includes("(hju : j ≤ u)")&&raw.includes("(j = 1 → b = 0 ∧ v = 0 ∧ t = 1)")&&raw.includes("(u = 1 → j = 0 → b ≤ v ∧ t ≤ v)"));
 }
 ck("complete_endpoint_order",eq(M.endpoints,pubs.map(x=>I.module+"."+x.name))&&eq(P.source_axiom_commands,M.endpoints)&&eq(P.audit_axiom_commands,M.endpoints));
 for(const[name,block]of Object.entries(U.helpers))ck("literal_helper:"+name,S.split(block).length===2&&B.utility_source.split(block).length===2);
 ck("11_literal_helpers",Object.keys(U.helpers).length===11&&I.helper_bindings.length===11&&I.helper_bindings.every(x=>x.literal_current&&x.literal_donor));
 const G=J("utility_review"),O=I.references.utility_source;
 ck("genuine_helper_scope",G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.checks_failed===0&&G.native_acceptance===false&&G.source_origin_commit===O.commit&&G.source.path===O.path&&G.source.bytes===O.bytes&&G.source.sha256===O.sha256&&G.source.git_blob===O.git_blob);
 const providers=J("accepted_provider_metadata").providers;
 for(const[module,name]of [["P196.Foundations.LychrelDigitSums","foundation"],["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","prefix"]]){const row=providers.find(x=>x.module===module);ck("accepted_import_pin:"+name,!!row&&row.source.bytes===H(B[name]).bytes&&row.source.sha256===H(B[name]).sha256&&typeof row.accepted_key==="string"&&row.accepted_key.length===64);}
 ck("accepted_no_overflow_interface",B.prefix.includes("theorem no_overflow_outer_ge_two (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hc : carry q L = 0) : 2 ≤ nextColumns q L 0 :=")&&B.prefix.includes("namespace DecimalPrefixObstruction"));
 const scalar=S.slice(S.indexOf("private theorem correlated_fourth_scalar"),pubs[0].index);
 ck("scalar_all_bounds_and_joins",["(_hx : x ≤ 18)","(_hb : b ≤ 1)","(_hv : v ≤ 1)","(_hc : c ≤ 1)","(_ht : t ≤ 1)","(_hj : j ≤ 1)","(_hu : u ≤ 1)","(_hju : j ≤ u)","(_hl : v = (x+b)/10)","(_hh : c = (x+t)/10)","(_he : 14+2*u+j = (x+b)%10+(7+9*b+c)%10)"].every(x=>scalar.includes(x)));
 ck("scalar_conclusion_and_both_conditional_branches",scalar.includes("x = 7+2*u+9*v ∧ c = v+j")&&scalar.includes("(j = 1 → b = 0 ∧ v = 0 ∧ t = 1)")&&scalar.includes("(u = 1 → j = 0 → b ≤ v ∧ t ≤ v)")&&scalar.includes("intro _hjone")&&scalar.includes("intro _huone _hjzero"));
 const phys=S.slice(pubs[0].index,pubs[1].index),actual=S.slice(pubs[1].index,S.indexOf("\nend ",pubs[1].index));
 ck("nongrowing_excluded_by_accepted_outer_bound",phys.includes("by_cases hng : carry p L = 0")&&phys.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng")&&phys.includes("have hg : carry p L = 1 := by"));
 ck("head_and_same_first_two_coefficients",phys.includes("growing_head_small _ _ _ 1")&&phys.includes("one_six_second_scalar (p 1) a b")&&phys.includes("one_six_twelve_third_scalar (p 2) a b c")&&phys.includes("have hl2 : carry p 2 = a")&&phys.includes("have hl3 : carry p 3 = b"));
 ck("all_reflected_bits_defined_on_same_p",["let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","let v := carry p 4","let t := carry p (L-4)"].every(x=>phys.includes(x)));
 ck("fourth_cell_same_row",phys.includes("correlated_fourth_scalar (p 3) b v c t j u hx3 hbb hvb hcb htb")&&phys.includes("hj hu hju hlow4 hback3 he3")&&phys.includes("change c = (p 3+t)/10 at hback3"));
 ck("physical_prefix_and_complete_carries",pubs[0].raw.includes("[10,5+9*a,7+9*b,7+2*u+9*v]")&&pubs[0].raw.includes("[0,1,a,b,v]")&&pubs[0].raw.includes("[1,a,b,v+j,t]")&&pubs[0].raw.includes("a ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1"));
 ck("physical_list_construction",phys.includes("refine ⟨hg,a,b,v,t,hab,hbb,hvb,htb,?_,?_,?_,hjone,huone⟩")&&phys.includes("change [carry p L,a,b,c,t] = [1,a,b,v+j,t]")&&phys.includes("rw [hg,hcor]"));
 ck("actual_positive_clock_same_predecessor",actual.includes("actual_positive_clock k W d hcanon hW")&&actual.includes("actual_predecessor k W d hkpos hcanon hW")&&actual.includes("admissible_one_six_twelve_correlated_growing_incoming (columnSum p L) L j u ha hL"));
 ck("actual_four_input_column_joins",[0,1,2,3].every(i=>actual.includes("((hjoin "+i+" (by omega)).trans h"+i+")")));
 ck("growing_width_reduction",actual.includes("have hLW : L = W-1")&&actual.includes("have heq : L+1 = W")&&actual.includes("simpa only [nextWidth,if_neg hne] using hnext")&&actual.includes("subst L"));
 ck("actual_full_canonical_and_top_column",pubs[1].raw.includes("Canonical (orbit 196 (k-1)) p (W-1)")&&pubs[1].raw.includes("Admissible (W-1) (columnSum p (W-1)) ∧ 4 ≤ W-1")&&pubs[1].raw.includes("nextWidth (columnSum p (W-1)) (W-1) = W")&&pubs[1].raw.includes("(∀ i : Nat, i < W →"));
 ck("actual_full_return_tuple",actual.includes("exact ⟨by omega,p,a,b,v,t,hab,hbb,hvb,htb,hcanP,ha,hL,\n    hg,hnext,hjoin,hpre,hlow,hhigh,hjone,huone⟩"));
 ck("all_natural_bits_retained",pubs.every(d=>d.raw.includes("∃ a b v t : Nat")&&d.raw.includes("a ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1")));
 ck("source_status_and_no_operations",P.native_acceptance===false&&M.native_acceptance===false&&Object.values(I.operation_boundary).every(x=>x===0));
 return{checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C};
}
