function checkEvenReview(I,B,H){
 const C=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,p)=>C.push({id,pass:!!p}),J=n=>JSON.parse(B[n]);
 for(const [n,r]of Object.entries(I.references))ck("whole_input:"+n,eq(H(B[n]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const S=B.source,A=B.audit,P=J("api"),M=J("metadata"),U=J("author_input"),src=I.source_origin,aud=I.audit_origin;
 ck("actual_source_origin",P.source_origin_commit===src.commit&&P.source_origin_path===src.path&&eq(P.source_pin,H(S))&&eq(M.source,{path:src.path,...H(S)}));
 ck("actual_audit_origin",P.audit_origin_commit===aud.commit&&P.audit_origin_path===aud.path&&eq(P.audit_pin,H(A))&&eq(M.audit,{path:aud.path,...H(A)}));
 ck("actual_author_ancestry",I.metadata.source.sha===src.commit&&eq(I.metadata.binding.parents.map(x=>x.sha),[src.commit])&&eq(I.metadata.final.parents.map(x=>x.sha),[I.metadata.binding.sha])&&I.metadata.final.sha===I.author_final);
 const decl=[...S.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:m[3],private:!!m[1],kind:m[2],index:m.index,raw:S.slice(m.index+m[0].length,S.indexOf(":=",m.index+m[0].length))}));
 const pubs=decl.filter(x=>!x.private),exs=[...A.matchAll(/^example\b/gm)].map(m=>{const p=A.indexOf(":=",m.index+m[0].length);return{raw:A.slice(m.index+m[0].length,p),call:A.slice(p+2,A.indexOf("\n",p)).trim()};});
 const args=raw=>{const out=[];let depth=0,start=-1;for(let i=0;i<raw.length;i++){if(raw[i]===":"&&depth===0)break;if(raw[i]==="("){if(depth===0)start=i;depth++;}else if(raw[i]===")"){depth--;if(depth===0){const g=raw.slice(start+1,i),p=g.indexOf(":");out.push(...g.slice(0,p).trim().split(/\s+/));}}}return out;};
 ck("four_endpoints_25private",decl.length===29&&decl.filter(x=>x.private).length===25&&pubs.length===4&&exs.length===4&&P.full_endpoint_count===4&&P.explicit_imported_types===4);
 ck("module_and_namespace",P.module===I.module&&S.includes("namespace "+I.module)&&S.includes("end "+I.module)&&A.startsWith("import "+I.module+"\n"));
 ck("two_exact_accepted_imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("strict_source_audit_options",[S,A].every(x=>x.includes("set_option autoImplicit false")&&x.includes("set_option Elab.async false")));
 ck("no_admitted_proofs",![S,A].some(x=>/^\s*(axiom|opaque)\s|\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b/gm.test(x)));
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],ep=I.module+"."+d.name,raw=d.raw,exp=exs[i].raw,order=args(raw);
  ck(d.name+":full_raw_source_audit",raw===exp&&H(raw).bytes===I.expected_raw_bytes[i]);
  ck(d.name+":all_four_maps",P.raw_public_types[ep]===raw&&P.raw_expanded_types[ep]===exp&&P.full_public_types[ep]===raw.trim()&&P.full_expanded_types[ep]===exp.trim());
  ck(d.name+":exact_type_pins",eq(P.public_type_pins[ep],H(raw))&&eq(P.expanded_type_pins[ep],H(exp))&&eq(M.raw_type_pins[ep],H(raw)));
  ck(d.name+":all_explicit_callers",eq(order,P.argument_order[ep])&&P.explicit_argument_counts[ep]===order.length&&order.length===I.expected_callers[i]&&exs[i].call===ep+" "+order.join(" "));
  ck(d.name+":axiom_commands",S.split("#print axioms "+ep+"\n").length===2&&A.split("#print axioms "+ep+"\n").length===2);
  ck(d.name+":actual_width_bit_guards",raw.includes("(hcanon : Canonical (orbit 196 k) d W)")&&raw.includes("(hW : 5 ≤ W)")&&raw.includes("(hj : j ≤ 1)"));
 }
 ck("metadata_endpoint_order",eq(M.endpoints,pubs.map(x=>I.module+"."+x.name))&&eq(P.source_axiom_commands,M.endpoints)&&eq(P.audit_axiom_commands,M.endpoints));
 for(const [group,origin]of [["common_helpers","utility_source"],["copied_helpers","chain_source"]]){
  for(const [name,block]of Object.entries(U[group]))ck("literal_helper:"+name,S.split(block).length===2&&B[origin].split(block).length===2);
 }
 ck("exact19_private_helpers",Object.keys(U.common_helpers).length===12&&Object.keys(U.copied_helpers).length===7&&I.helper_bindings.length===19);
 for(const role of ["utility","chain"]){const r=J(role+"_review"),o=I.references[role+"_source"];ck(role+"_genuine_literal_origin",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&r.source_origin_commit===o.commit&&r.source.path===o.path&&r.source.bytes===o.bytes&&r.source.sha256===o.sha256&&r.source.git_blob===o.git_blob);}
 const provider=J("accepted_provider_metadata").providers;
 for(const [module,name]of [["P196.Foundations.LychrelDigitSums","foundation"],["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","prefix"]]){const row=provider.find(x=>x.module===module);ck("accepted_import_pin:"+name,!!row&&row.source.bytes===H(B[name]).bytes&&row.source.sha256===H(B[name]).sha256&&typeof row.accepted_key==="string"&&row.accepted_key.length===64);}
 const newScalar=["ng_one_one_even_small","ng_zero_one_nine_plus","ng_one_one_correlated_nine"];
 for(const name of newScalar)ck("new_scalar_body_bound:"+name,decl.filter(x=>x.name===name&&x.private).length===1&&S.includes("private theorem "+name));
 ck("three_scalar_guard_conclusions",S.includes("(h : NgCell x 1 1 (2*j) a b)")&&S.includes("x = 9+j ∧ a = 1 ∧ b = 1")&&S.includes("(h : NgCell x 0 1 (9+j) a b)")&&S.includes("j ≤ a ∧ x = 9+5*a+j ∧ b = 1-j")&&S.includes("(hju : j ≤ u)")&&S.includes("x = 14+2*u+j ∧ a = 1 ∧ b = u-j"));
 const profiles=["incoming_ten_thirteen_five_even","incoming_five_six_twelve_nine_plus","incoming_two_thirteen_five_correlated"];
 for(const name of profiles){const n=decl.findIndex(x=>x.name===name),block=S.slice(decl[n].index,decl[n+1].index);ck("profile_carry_split:"+name,block.includes("by_cases hng : carry p L = 0")&&block.includes("have hg : carry p L = 1 := by omega")&&block.includes("carry_bounded")&&block.includes("False.elim"));ck("profile_complete_four_cells:"+name,[0,1,2,3].every(i=>block.includes("ng_cell p L "+i+" "))&&block.includes("carry p (L-4)")&&block.includes("Nat.reduceAdd"));}
 const pblocks=pubs.map((d,i)=>S.slice(d.index,i+1<pubs.length?pubs[i+1].index:S.indexOf("\nend ",d.index)));
 for(let i=0;i<3;i++){ck("actual_predecessor_join:"+pubs[i].name,pblocks[i].includes("actual_positive_clock k W d hcanon hW")&&pblocks[i].includes("actual_predecessor k W d hkpos hcanon hW")&&pblocks[i].includes("simpa only [nextWidth,if_pos hng] using hnext")&&pblocks[i].includes("subst L"));ck("complete_same_width_fields:"+pubs[i].name,pubs[i].raw.includes("Canonical (orbit 196 (k-1)) p W")&&pubs[i].raw.includes("∀ i : Nat, i < W")&&pubs[i].raw.includes("carry (columnSum p W) (W-4)")&&pubs[i].raw.includes("(k-1) < k"));}
 const f=pblocks[3],raw=pubs[3].raw;
 ck("same_p_first_to_second",f.includes("actual196_five_six_twelve_nine_plus_incoming (k-1) W j p hcanP hW hj")&&f.includes("hp.1 hp.2.1 hp.2.2.1 hp.2.2.2"));
 ck("same_q_second_to_third",f.includes("actual196_two_thirteen_five_correlated_incoming (k-2) W j u q hcanQ hW hj hu hju")&&f.includes("hq.1 hq.2.1 hq.2.2.1 hq.2.2.2"));
 ck("exact_saturated_clock_normalization",f.split("simpa only [Nat.sub_sub,Nat.reduceAdd] using ").length-1===4);
 ck("complete_three_step_history",raw.includes("(k-3) < (k-2) ∧ (k-2) < (k-1) ∧ (k-1) < k")&&raw.includes("∃ p q r : Nat → Nat, ∃ u : Nat, u ≤ 1 ∧ j ≤ u")&&["p","q","r"].every((x,i)=>raw.includes("Canonical (orbit 196 (k-"+(i+1)+")) "+x+" W")&&raw.includes("nextWidth (columnSum "+x+" W) W = W")&&raw.includes("carry (columnSum "+x+" W) (W-4)")));
 ck("literal_full_join_witnesses",f.includes("hcanP,haP,hngP,hnextP,hjoinP,hpreP,hlowP,hhighP")&&f.includes("hcanQ,haQ,hngQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ")&&f.includes("hcanR,haR,hngR,hnextR,hjoinR,hpreR,hlowR,hhighR"));
 ck("both_wraps_and_three_final_values_retained",raw.includes("[2,13,5,9+5*u+j]")&&raw.includes("[0,0,1,0,u]")&&raw.includes("[0,1,0,1,1-j]")&&raw.includes("[1,6,12,14+2*u+j]")&&raw.includes("[0,0,1,1,u-j]"));
 ck("accepted_width_and_representations",B.foundation.includes("∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&B.foundation.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
 ck("no_new_execution_credit",Object.values(I.operation_boundary).every(x=>x===0)&&I.reviewer_qualification.author_checker_replayed===false&&I.reviewer_qualification.new_scalar_census_executions===0);
 return{checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C};
}
