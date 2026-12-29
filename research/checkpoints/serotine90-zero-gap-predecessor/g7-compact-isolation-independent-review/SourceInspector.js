function inspect(I,H){
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

 const B=I.bodies,S=B.source.body,O=B.original.body,A=B.audit.body,D=JSON.parse(B.repair.body),R=JSON.parse(B.receipt.body);
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail});
 add("whole_exact_input_identities",Object.values(B).every(v=>{const h=H(v.body);return h.git_blob===v.identity.git_blob&&h.bytes===v.identity.bytes&&h.sha256===v.identity.sha256;}),Object.keys(B));
 let forward=O,unique=true;
 for(const p of D.exact_changes){if(p.kind==="INSERT_PRIVATE_HELPERS"){unique=unique&&forward.split(p.before).length===2;forward=forward.replace(p.before,p.inserted+p.before);}else{unique=unique&&forward.split(p.before).length===2;forward=forward.replace(p.before,p.after);}}
 add("three_unique_forward_edits",D.exact_changes.length===3&&unique&&forward===S,D.exact_changes.map(x=>x.kind));
 let inverse=S,invunique=true;
 for(const p of [...D.exact_changes].reverse()){if(p.kind==="INSERT_PRIVATE_HELPERS"){invunique=invunique&&inverse.split(p.inserted).length===2;inverse=inverse.replace(p.inserted,"");}else{invunique=invunique&&inverse.split(p.after).length===2;inverse=inverse.replace(p.after,p.before);}}
 add("exact_reverse_to_original",invunique&&inverse===O,"No extra edit.");
 const names=["flat_sixth_four_candidates","physical_flat_sixth_four_candidates"],hs=names.map(n=>header(S,n)),ho=names.map(n=>header(O,n)),ae=examples(A);
 add("both_public_types_literal",hs.every((x,i)=>x===ho[i]),hs.map(x=>x.length));
 add("complete_public13_11",arity(hs[0])===13&&arity(hs[1])===11,hs.map(arity));
 add("full_imported_audit_contracts",ae.length===2&&ae.every((x,i)=>split(x).params===split(hs[i]).params&&split(x).result===split(hs[i]).result),"Only pre-colon formatting differs.");
 add("unchanged_audit_receipt_pin",R.audit.identity.git_blob===B.audit.identity.git_blob&&D.unchanged_full_audit.computed_git_blob===B.audit.identity.git_blob,"Original full audit bytes.");
 add("same_imports_options_prefix",O.slice(0,O.indexOf("theorem flat_sixth_four_candidates"))===S.slice(0,S.indexOf("private theorem zero_decimal_quotient_bounds")),"Complete original imports, comment, namespace and options.");
 const suffixO=O.slice(O.indexOf("theorem physical_flat_sixth_four_candidates")),suffixS=S.slice(S.indexOf("theorem physical_flat_sixth_four_candidates"));
 add("physical_suffix_only_guard",suffixO.replace(D.exact_changes[2].before,D.exact_changes[2].after)===suffixS,"All original transitions, maps, carry arguments and axiom selectors literal.");
 add("seven_private_arithmetic_contexts",(S.match(/^private theorem /gm)||[]).length===7&&(S.match(/\bomega\b/g)||[]).length===7,"Every new omega is in a small private declaration.");
 add("public_solver_zero",!hs.some((_,i)=>{const start=S.indexOf("theorem "+names[i]),end=i===0?S.indexOf("theorem "+names[1]):S.indexOf("#print axioms");return /\b(omega|linarith|nlinarith|aesop|native_decide)\b/.test(S.slice(start,end));}),"No arithmetic solver in either public proof.");
 add("zero_quotient_helper_full",S.includes("(a x : Nat) (h : 0 = (a + x) / 10) :\n    a ≤ 9 ∧ a + x ≤ 9"),"No omitted bit assumption is needed.");
 add("one_quotient_nineteen_bound",S.includes("(b y : Nat) (hy : y ≤ 1) (h : 1 = (b + y) / 10) :\n    9 ≤ b ∧ b ≤ 19")&&!S.includes("have hBUpper : b ≤ 18"),"The public statement still has its original hypotheses.");
 add("first_remainders_exact",S.includes("Nat.mod_eq_of_lt (Nat.lt_succ_of_le hA.1)")&&S.includes("Nat.mod_eq_of_lt (Nat.lt_succ_of_le hA.2)")&&S.includes("simpa only [hAM, hAXM] using hUV"),"Explicit a<10 and a+x<10.");
 add("nine_boundary_retained",S.includes("by_cases hB9 : b = 9")&&S.includes("hB9.symm ▸ (by decide : 9 ≤ 14)"),"No exceptional-nine branch discarded.");
 add("both_mod_div_identities",S.includes("simpa only [hBQ, Nat.mul_one] using Nat.mod_add_div b 10")&&S.includes("simpa only [← hVBack, Nat.mul_one] using Nat.mod_add_div (b + y) 10"),"Same existing Nat API, exact one quotients.");
 add("linear_helper_retains_nonnegative_y",S.includes("(b c y p q : Nat)")&&S.includes("(hC : c = p + q) (hB : p + 10 = b) (hBY : q + 10 = b + y)")&&S.includes("(hC9 : c ≤ 9) : b ≤ 14"),"c+20=2b+y and c<=9 imply b<=14.");
 add("input_bounds_all_original_ports",S.includes("input_linear_bounds a b x hx hBRange.1 hBUpper hUVLinear")&&S.includes("four_values_of_bounds a hABounds.1 hABounds.2"),"9<=b<=14 and x<=1 imply4<=a<=7.");
 add("direct_physical_active_index",S.includes("have h5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL"),"No additional width hypothesis.");
 add("original_partial_native_preserved",R.status==="FAILED_OR_INTERRUPTED"&&R.stages.length===2&&R.stages[0].returncode===0&&R.stages[1].returncode===-9&&R.stages[1].timeout===true,"Original compile succeeded, replay timed out, audit unrun.");
 add("original_source_object_exact",R.source.identity.git_blob===B.original.identity.git_blob&&R.object.identity.git_blob==="001516943ccdbd7c7b1ef04a3b271b974457a576"&&R.stages[1].log.identity.bytes===0,"No original-object acceptance claim.");
 add("changed_source_not_accepted",JSON.parse(B.packet.body).status==="SOURCE_ONLY_PROOF_REFACTOR_NATIVE_PENDING"&&D.original_native_observation.cause==="UNKNOWN"&&I.native_calls===0,"New object size/runtime unmeasured.");
 add("no_placeholder_new_axiom",[S,A].every(x=>!/(^|\s)(sorry|admit|axiom|unsafe)\b/m.test(x)),"Complete proof source.");
 add("candidate_unchanged_by_peer",I.candidate_edits===0&&I.lean_parser_calls===0,"Source/API comparison only.");
 return{schema:"p196.g7-compact-isolation.independent-first.v1",status:checks.every(x=>x.pass)?"NO_STATIC_DELTA_API_DEFECT_FOUND":"SOURCE_COMPARISON_FAILURE_RETAINED",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,lean_parser_calls:0,candidate_edits:0};
}
