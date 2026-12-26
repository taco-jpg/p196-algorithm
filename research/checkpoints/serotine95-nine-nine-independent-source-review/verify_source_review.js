function verifyNineNineSourceReview(I,U,G) {
 const checks=[];
 const add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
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

 const S=I.source,A=I.audit,D=I.donor,ds=declarations(S),dd=declarations(D);
 const by=Object.fromEntries(ds.map(x=>[x.name,x])),db=Object.fromEntries(dd.map(x=>[x.name,x]));
 for(const key of ["source","audit","donor"]){const p=pin(I[key]);for(const fld of ["bytes","sha256","git_blob"])add("input."+key+"."+fld,p[fld]===I.input_pins[key][fld],p[fld]);}
 add("source.only_foundation_import",JSON.stringify([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 add("audit.only_target_import",JSON.stringify([...A.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify([I.config.module]));
 for(const t of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("source.option."+t,S.includes(t));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("source.no_placeholders_or_axiom_declarations",!/\b(?:sorry|admit|axiom|unsafe|opaque|native_decide)\b/.test(code));
 add("source.no_linter_suppression",!/set_option\s+(?:linter\.\S+|warningAsError)\s+false/.test(code));
 add("source.no_extra_public_assumptions",!/\b(?:variable|constant)\b/.test(code));
 const pubs=ds.filter(x=>!x.private),name="actual196_nine_nine_affine_incoming_profile",fqn=I.config.module+"."+name;
 add("source.exactly_one_public_theorem",pubs.length===1&&pubs[0].name===name&&pubs[0].kind==="theorem");
 add("source.exact_declaration_count",ds.length===17);
 const raw=by[name].raw_type,ar=A.slice(A.indexOf("example")+"example".length,A.indexOf(":=")),type=raw.trim(),args=binderNames(raw);
 add("audit.exactly_one_example",(A.match(/^example\b/gm)||[]).length===1);
 add("audit.full_trimmed_type_exact",type===ar.trim());
 add("audit.raw_layout_difference_recorded",raw!==ar&&raw.startsWith("\n    (")&&ar.startsWith(" ("));
 add("public.exact_13_argument_order",JSON.stringify(args)===JSON.stringify(["k","W","f","v","d","hk","hcanon","hW","hf","hv","h0","h1","h2"]));
 add("audit.exact_complete_application",A.includes("exact "+fqn+" "+args.join(" ")));
 add("author.public_type_map_exact",I.author_api.full_public_types[fqn]===type);
 add("author.audit_type_map_exact",I.author_api.full_expanded_types[fqn]===ar.trim());
 add("author.arity_exact",I.author_api.caller_arities[fqn]===13);
 add("author.paired_source_commit",I.author_api.source.commit===I.config.source_commit);
 add("author.paired_audit_commit",I.author_api.audit.commit===I.config.source_commit);
 for(const key of ["source","audit"])for(const fld of ["bytes","sha256","git_blob"])add("author."+key+"."+fld,I.author_api[key][fld]===I.input_pins[key][fld]);
 const prints=[...S.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),aprints=[...A.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 add("source.full_fqn_axiom_command",JSON.stringify(prints)===JSON.stringify([fqn]));
 add("audit.full_fqn_axiom_command",JSON.stringify(aprints)===JSON.stringify([fqn]));
 add("source.print_inside_namespace",S.indexOf("#print axioms ")<S.lastIndexOf("\nend "+I.config.module));
 const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","ng_0_0_9","growing_head_nine","same_canonical_columns","actual_predecessor"];
 for(const n of donorNames){add("donor."+n+".exact_declaration",by[n].text===db[n].text);add("donor."+n+".provenance",I.author_reuse.helpers.some(x=>x.name===n&&x.source.trim()===by[n].text.trim()&&x.origin_git===I.input_pins.donor.git_blob));}
 add("donor.peer_standard_schema",I.donor_peer.schema==="p196-independent-source-api-review-v1");
 add("donor.peer_source_pass",I.donor_peer.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("donor.peer_current_source_blob",(I.donor_peer.source.git_blob||I.donor_peer.source.git_blob_sha1)===I.input_pins.donor.git_blob);
 add("foundation.column_symmetry",I.foundation_signatures.columnSum_symmetric.includes("columnSum d L i = columnSum d L (L - 1 - i)"));
 add("foundation.carry_transition_both_equalities",I.foundation_signatures.folded_carry_transition.includes("carry q (i + 1) = (q i + carry q i) / 10 ∧")&&I.foundation_signatures.folded_carry_transition.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
 add("foundation.representation_full_join",I.foundation_signatures.representation_next.includes("∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i"));
 add("core.Nat.mul_le_mul_exact_signature",I.core_nat_mul_le_mul.includes("(h₁ : n₁ ≤ n₂) (h₂ : m₁ ≤ m₂) : n₁ * m₁ ≤ n₂ * m₂"));
 add("public.width4_product_bound",by[name].text.includes("have hfv : f*v ≤ 1 := Nat.mul_le_mul hf hv"));
 add("public.width4_symmetry_index",by[name].text.includes("have hi : W-1-1 = 2 := by omega")&&by[name].text.includes("rw [hi,h1,h2] at hs"));
 add("public.width5_before_predecessor",by[name].text.indexOf("have hW5 : 5 ≤ W")<by[name].text.indexOf("actual_predecessor k W d hk hcanon hW5"));
 for(const n of ["ng_nine_affine_third","growing_nine_affine_third"]){const x=by[n].text;add(n+".bit_cases",["hfCases","hvCases"].every(v=>x.includes("rcases "+v+" with rfl | rfl")));add(n+".linearized_before_omega",x.includes("Nat.reduceMul")&&x.includes("Nat.reduceAdd,Nat.reduceSub] at * <;> omega"));}
 add("ng.second_full_scalar_type",by.ng_nine_second.raw_type.includes("NgCell x 0 1 9 a b")&&by.ng_nine_second.raw_type.includes("x = 9+5*a ∧ b = 1"));
 add("ng.third_wrap_relation",by.ng_nine_affine_third.raw_type.includes("z+b+f*v = 1+2*b*f*v"));
 add("ng.third_column_formula",by.ng_nine_affine_third.raw_type.includes("x = 10+2*v+(1-b)*f*v ∧ a = 1"));
 add("growth.second_quotient_and_order",by.growing_nine_second.raw_type.includes("x = 9*b ∧ (x+1)/10 = b ∧ b ≤ c"));
 add("growth.third_shared_order",by.growing_nine_affine_third.raw_type.includes("(hbc : b ≤ c)"));
 add("growth.third_exact_formula",by.growing_nine_affine_third.raw_type.includes("x = 1+4*v+f*v+9*c ∧ (x+b)/10 = c"));
 const np=by.nongrowing_profile.text,gp=by.growing_profile.text;
 add("ng.actual_low_bit_witness",np.includes("exact ⟨carry p 2,carry p (L-3),hb,hz,hrelation"));
 add("ng.low_vector",np.includes("[carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,b,1]"));
 add("ng.high_vector",np.includes("[carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,1,z]"));
 add("growth.actual_high_bit_witnesses",gp.includes("exact ⟨carry p (L-1),carry p (L-2),carry p (L-3),hb,hc,hd,hbc"));
 add("growth.low_vector",gp.includes("[carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,b,c]"));
 add("growth.high_vector",gp.includes("[carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,b,c,d]"));
 add("growth.low2_preserves_atom",gp.includes("rw [hl1] at ht\n    exact ht.trans hdiv1"));
 add("growth.low3_preserves_atom",gp.includes("rw [hl2] at ht\n    exact ht.trans hdiv2"));
 add("growth.high_transitions_exact",gp.includes("(high_transition p L 1 ha (by omega)) he1.symm")&&gp.includes("(high_transition p L 2 ha (by omega)) he2.symm"));
 add("public.same_orbit_predecessor",type.includes("Canonical (orbit 196 (k-1)) a L"));
 add("public.admissibility_and_width",type.includes("Admissible L (columnSum a L) ∧ 4 ≤ L"));
 add("public.complete_column_join",type.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i)"));
 add("public.no_extra_orbit_assumptions",!type.includes("False")&&!type.includes("IsPalindrome")&&type.includes("(hk : 0 < k)"));
 add("public.clock_split_complete",type.includes("carry (columnSum a L) L = 0 ∧ L = W")&&type.includes("carry (columnSum a L) L = 1 ∧ L+1 = W"));
 add("public.same_witnesses_returned",by[name].text.includes("refine ⟨a,L,hprev,ha,hL,hwidth,hcols,?_⟩"));
 for(const i of [0,1,2])add("public.output_join."+i,by[name].text.includes("(hcols "+i+" (by omega)).trans h"+i));
 add("public.ng_nextwidth_exact",by[name].text.includes("simpa only [nextWidth,if_pos hng] using hwidth"));
 add("public.g_nextwidth_exact",by[name].text.includes("simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth"));
 add("scope.native_pending",I.author_api.native_execution_count===0&&I.author_api.original196_status==="UNDECIDED");
 add("scope.no_occurrence_or_exclusion",I.author_api.occurrence_claim===false&&I.author_api.global_exclusion===false);
 return {schema:"p196-nine-nine-independent-static-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,public_type:type,raw_public_type:raw,raw_expanded_type:ar,type_pins:{source_raw:pin(raw),audit_raw:pin(ar),trimmed:pin(type)},argument_order:args,donor_names:donorNames,axiom_commands:{source:prints,audit:aprints},native_actions:0,old_census_reruns:0};
}
