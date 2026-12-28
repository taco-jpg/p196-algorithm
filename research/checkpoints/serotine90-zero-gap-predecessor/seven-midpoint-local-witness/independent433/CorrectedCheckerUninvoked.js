function checkSevenMidpointLocalWitness433(I,U){
 "use strict";
 const observations=[];
 function o(id,fn,evidence){try{observations.push({id,pass:fn()===true,evidence});}catch(e){observations.push({id,pass:false,error:String(e),evidence});}}
 function get(role){const x=I.pool[I.roles[role]];if(!x||typeof x.body!=="string")throw Error("missing full role "+role);return x.body;}
 const S=get("source"),A=get("audit"),F=get("foundation"),T=JSON.parse(get("decimal_trace")),M=JSON.parse(get("model_result")),V=JSON.parse(get("inverse")),First=JSON.parse(get("first")),C=JSON.parse(get("author_checks"));
 const names=["seven_midpoint_local_rows","seven_midpoint_local_orbit"];
 function block(name){const p=S.indexOf("theorem "+name+" :"),e=S.indexOf(" := by\n",p);if(p<0||e<p)throw Error("missing theorem "+name);let z=S.indexOf("\ntheorem ",e);if(z<0)z=S.indexOf("\n#print axioms",e);return{name,type:S.slice(p+("theorem "+name).length,e),proof:S.slice(e+" := by\n".length,z).trimEnd()};}
 const E=names.map(block);
 const audits=[...A.matchAll(/example :([\s\S]*?) :=\n  (seven_midpoint_local_(?:rows|orbit))/g)].map(x=>({type:" :"+x[1],name:x[2]}));
 function list(name){const p=S.indexOf("def "+name+" ");if(p<0)throw Error("missing literal "+name);const a=S.indexOf("[",p);let d=0;for(let i=a;i<S.length;i++){if(S[i]==="[")d++;else if(S[i]==="]"&&--d===0)return S.slice(a,i+1);}throw Error("unterminated list");}
 const values=list("trace").slice(1,-1).split(",").map(x=>x.trim());
 const widths=JSON.parse(list("width")),digits=JSON.parse(list("digits")),columns=JSON.parse(list("columns")),terminal=JSON.parse(list("terminal"));
 const stages=M.cases[0].stages;
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function id(body,r){const x=U.rawIdentity(U.utf8Encode(body));return x.bytes===r.bytes&&x.sha256===r.sha256&&x.computed_git_blob===r.computed_git_blob;}
 function clean(s){let out="",i=0,d=0,line=false;while(i<s.length){if(line){if(s[i]==="\n"){line=false;out+="\n";}i++;continue;}if(d){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else i++;continue;}if(s.slice(i,i+2)==="/-"){d=1;i+=2;continue;}if(s.slice(i,i+2)==="--"){line=true;i+=2;continue;}out+=s[i++];}if(d)throw Error("unclosed comment");return out;}
 o("whole_input_identities",()=>Object.entries(I.pool).every(([sha,x])=>sha===x.record.computed_git_blob&&id(x.body,x.record)),"Every frozen whole member retains exact raw identity.");
 o("selected_pair",()=>I.roles.source==="29bc64357d0b0e8c63d03b1ea5df9eae4f01b010"&&I.roles.audit==="86a8471fda196232a79bc8a9a7112bc3c4badbd1","Selected author pair is unchanged.");
 o("first_complete_bodies",()=>First.source_body===S&&First.audit_body===A,"The first complete source/audit remain literal.");
 o("foundation_only_import",()=>eq(S.match(/^import .+$/gm),["import P196.Direct196Nongrowth.Foundation"])&&I.roles.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2","Exact Foundation-only source dependency.");
 o("two_closed_endpoints",()=>eq([...S.matchAll(/^theorem (\w+) :/gm)].map(x=>x[1]),names)&&E.every(x=>x.type.startsWith(" :\n")),"Both public endpoints are full0 closed propositions.");
 o("complete_imported_audits",()=>audits.length===2&&audits.every((x,i)=>x.name===names[i]&&x.type===E[i].type),"Each imported example preserves the whole result type.");
 o("audit_import_and_queries",()=>A.startsWith("import P196.Direct196Nongrowth.SevenMidpointLocalWitness\n")&&names.every(n=>S.includes("#print axioms "+n+"\n")&&A.includes("#print axioms "+n+"\n")),"Exact imported module 和 both saved unexecuted axioms queries.");
 o("no_native_or_hole",()=>!/\b(native_decide|sorry|admit|axiom|unsafe)\b/.test(clean(S)+" "+clean(A)),"Comment-aware term observation; ordinary decide remains permitted.");
 o("trace_decimal_strings",()=>values.length===9&&values.every(x=>/^(0|[1-9][0-9]*)$/.test(x))&&eq(values,T.values)&&values[0]===T.seed,"Huge Nat literals are compared as exact decimal strings, never Number values.");
 o("literal_width_rows",()=>eq(widths,T.widths)&&widths.length===9,"Nine declared widths match the saved trace.");
 o("literal_digit_rows",()=>eq(digits,T.digits)&&digits.length===9&&digits.every((row,k)=>row.length===widths[k]),"Digit rows match existing saved data; only lengths are observed.");
 o("literal_column_rows",()=>eq(columns,T.columns)&&columns.length===9&&columns.every((row,k)=>row.length===widths[k]),"Folded rows match the saved trace without computing sums.");
 o("saved_first_model_join",()=>M.cases[0].j===14&&M.cases[0].a1===6&&stages.length===9&&eq(columns,stages.map(x=>x.q))&&eq(widths,stages.map(x=>x.width)),"Exact first saved model case is joined; model is not executed.");
 o("terminal_carry_data_join",()=>eq(terminal,stages.map(x=>x.growth))&&terminal.length===9,"Only the saved terminal growth values are compared; carries are not recomputed.");
 o("model_trace_identity_binding",()=>T.source_model_result.computed_git_blob===I.roles.model_result,"Numeric trace points to the exact saved coefficient-model result.");
 o("getD_bounds",()=>S.includes("([30,31,31,31,31,32,32,32,32] : List Nat).getD k 0")&&S.includes("] : List (List Nat)).getD k []).getD i 0")&&E[0].type.includes("∀ k : Fin 9")&&E[0].type.includes("∀ i : Fin (width k)"),"Finite domains use the same declared widths; defaults are not an external hypothesis.");
 o("foundation_api_literals",()=>Object.values(I.foundation_interfaces).every(x=>typeof x==="string"&&F.includes(x)),"All recorded Foundation definitions/instances are exact source spans.");
 o("canonical_order",()=>I.foundation_interfaces.Canonical==="def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n","The four Canonical fields have the inspected exact order.");
 o("canonical_assembly",()=>E[0].proof.includes("refine ⟨hPositive k,?_,hLead k,hValue k⟩\n    intro i hi\n    exact hDigits k ⟨i,hi⟩"),"The Fin digit bound is explicitly transported to the required Nat index.");
 o("four_finite_premises",()=>E[0].proof.includes("have hPositive : ∀ k : Fin 9, 0<width k := by decide")&&E[0].proof.includes("have hDigits : ∀ k : Fin 9, ∀ i : Fin (width k), digits k i≤9 := by decide")&&E[0].proof.includes("have hLead : ∀ k : Fin 9, 0<digits k (width k-1) := by decide")&&E[0].proof.includes("have hValue : ∀ k : Fin 9, value (digits k) (width k)=trace k := by decide"),"Finite decision premises avoid deciding an unbounded Canonical Nat universal directly.");
 o("rows_conjunction_arity",()=>E[0].type.split("∧").length===18&&(E[0].proof.slice(E[0].proof.indexOf("exact ⟨hCanonical,")).match(/by decide/g)||[]).length===17,"Exactly18 result fields match hCanonical plus17 decisions.");
 o("orbit_conjunction_arity",()=>E[1].type.split("∧").length===5&&E[1].proof.includes("refine ⟨hStep,?_,by decide,by decide,by decide⟩"),"Exactly5 orbit fields match the explicit assembly.");
 o("finite_step_domain",()=>E[1].proof.includes("have hStep : ∀ k : Fin 8, step (trace k)=trace (k.val+1) := by decide"),"Only the eight stored transitions are available.");
 o("within_eight_induction",()=>E[1].proof.includes("have hOrbit : ∀ k : Nat, k≤8 → orbit (trace 0) k=trace k := by")&&E[1].proof.includes("| zero =>\n        intro _hk\n        rfl")&&E[1].proof.includes("change step (orbit (trace 0) k)=trace (k+1)\n        rw [ih (by omega)]\n        exact hStep ⟨k,by omega⟩"),"The induction uses succ k≤8 to bound both ih 和 the Fin8 transition.");
 o("Fin9_orbit_bridge",()=>E[1].proof.includes("exact hOrbit k (Nat.le_of_lt_succ k.isLt)"),"Fin9 is converted to≤8 exactly.");
 o("palindrome_and_non196_scope",()=>E[1].type.includes("(∀ k : Fin 8, ¬ Palindrome (trace k))")&&E[1].type.includes("Palindrome (trace 8) ∧ trace 0≠196")&&values[0]!=="196","First palindrome 和 the distinct seed are explicit result fields.");
 o("palindrome_decidable_provider",()=>I.foundation_interfaces.Palindrome_decidable==="instance (n : Nat) : Decidable (Palindrome n) :=\n  inferInstanceAs (Decidable (reverse10 n = n))","The custom predicate has its literal decidable instance.");
 o("saved_author_history",()=>C.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&C.count===27&&C.passed===27&&I.review_plan.author27_replay===0,"The existing author27 receipt is read only.");
 o("inverse_body_identities",()=>Object.entries(V.pool).every(([sha,x])=>sha===x.record.computed_git_blob&&id(x.body,x.record)),"All before/after bodies are complete.");
 function apply(b,s){const raw=U.utf8Encode(b),del=U.utf8Encode(s.delete),ins=U.utf8Encode(s.insert),at=s.at_utf8;if(!Number.isSafeInteger(at)||at<0||at+del.length>raw.length||!U.equalBytes(raw.slice(at,at+del.length),del))throw Error("invalid exact inverse span");if(s.before&&!id(b,s.before))throw Error("wrong stage before identity");const out=new Uint8Array(raw.length-del.length+ins.length);out.set(raw.slice(0,at));out.set(ins,at);out.set(raw.slice(at+del.length),at+ins.length);const text=U.utf8Decode(out);if(s.after&&!id(text,s.after))throw Error("wrong stage after identity");return text;}
 o("inverse_forward",()=>V.pairs.every(p=>{let b=V.pool[p.before.computed_git_blob].body;for(const s of p.stages)b=apply(b,s);return b===V.pool[p.after.computed_git_blob].body;}),"Both exact creation directions reach the selected files.");
 o("inverse_reverse",()=>V.pairs.every(p=>{let b=V.pool[p.after.computed_git_blob].body;for(const s of p.reverse)b=apply(b,s);return b===V.pool[p.before.computed_git_blob].body;}),"Both explicitly stored reverse directions restore the predecessor.");
 o("inverse_scope",()=>V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3&&V.pairs[0].after.computed_git_blob===I.roles.source&&V.pairs[1].after.computed_git_blob===I.roles.audit,"Exact2/2/2/3 source/audit creation history.");
 o("bounded_review_only",()=>I.review_plan.already_invoked===0&&I.review_plan.model_replays===0&&I.review_plan.numeric_trace_replays===0&&I.review_plan.native===0,"One new source/data-join observation; no numeric/model/native computation.");
 const failed=observations.filter(x=>!x.pass);
 return{schema:"p196.independent-source-checks.seven-midpoint-local-witness.433.v1",status:failed.length?"FAIL":"PASS",total:observations.length,passed:observations.length-failed.length,failed,observations,selected:I.selected,native:0,author_replays:0,model_replays:0,numeric_trace_replays:0};
}
