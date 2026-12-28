function checkNonGrowingEvenMiddleSeventeen(I,U){
 "use strict";
 const observations=[];
 function o(id,fn,evidence){try{observations.push({id,pass:fn()===true,evidence});}catch(e){observations.push({id,pass:false,error:String(e),evidence});}}
 function get(role){const x=I.pool[I.roles[role]];if(!x||typeof x.body!=="string")throw Error("missing role "+role);return x.body;}
 const S=get("source"),A=get("audit"),F=get("foundation"),V=JSON.parse(get("inverse"));
 const p=S.indexOf("theorem nongrowing_even_middle_seventeen\n"),e=S.indexOf(" := by\n",p);
 const T=S.slice(p+"theorem nongrowing_even_middle_seventeen".length,e);
 const P=S.slice(e+" := by\n".length,S.indexOf("\n#print axioms",e));
 const ap=A.indexOf("example\n"),ae=A.indexOf(" :=\n",ap),AT=A.slice(ap+"example".length,ae);
 const expected="\n    (q : Nat→Nat) (N j : Nat)\n    (hq : Admissible N q) (hWidth : N=2*j+2)\n    (hZero : carry q N=0)\n    (hTarget : nextColumns q N j=17) :\n    (q j=8 ∧ carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨\n    (q j=18 ∧ carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1)";
 function id(body,r){const x=U.rawIdentity(U.utf8Encode(body));return x.bytes===r.bytes&&x.sha256===r.sha256&&x.computed_git_blob===r.computed_git_blob;}
 function clean(s){let out="",i=0,d=0,l=false;while(i<s.length){if(l){if(s[i]==="\n"){l=false;out+="\n";}i++;continue;}if(d){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else i++;continue;}if(s.slice(i,i+2)==="/-"){d=1;i+=2;continue;}if(s.slice(i,i+2)==="--"){l=true;i+=2;continue;}out+=s[i++];}if(d)throw Error("unclosed comment");return out;}
 o("complete_direct_identities",()=>Object.entries(I.pool).every(([sha,x])=>sha===x.record.computed_git_blob&&id(x.body,x.record)),"All direct full bodies retain exact bytes, SHA256 和 Git identity.");
 o("selected_pair",()=>I.roles.source==="cd882bd3c705ab39f5d9afc4b1695e6a5029b589"&&I.roles.audit==="fad24b0a7fb8fbddea77ec9d18a742d9c1ed4fa6","The saved first pair is unchanged.");
 o("foundation_only",()=>I.roles.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2"&&JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.Foundation"]),"Only exact Foundation is imported.");
 o("module_namespace",()=>S.includes("namespace P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen\n")&&S.endsWith("end P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen\n"),"Selected module namespace is complete.");
 o("exact_full_seven",()=>p>=0&&e>p&&T===expected,"Exact7 arguments; no positive-j, guard or extra width hypothesis.");
 o("literal_full_audit",()=>ap>=0&&ae>ap&&AT===T&&A.startsWith("import P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen\n"),"Imported audit repeats the entire theorem type.");
 o("ordered_audit_application",()=>A.includes(":=\n  nongrowing_even_middle_seventeen q N j hq hWidth hZero hTarget\n"),"All7 operands are supplied in order.");
 o("axioms_queries",()=>S.includes("#print axioms nongrowing_even_middle_seventeen\n")&&A.includes("#print axioms P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen.nongrowing_even_middle_seventeen\n"),"Both queries exist; neither is executed here.");
 o("no_unproved_implicit_term",()=>!/\b(sorry|admit|axiom|unsafe)\b/.test(clean(S)+" "+clean(A))&&S.includes("set_option autoImplicit false\n")&&A.includes("set_option autoImplicit false\n"),"Comment-aware term check 和 explicit binder setting.");
 o("two_private_helpers",()=>JSON.stringify([...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(["middle_indices","middle_seventeen_scalar"]),"One index helper 和 one scalar helper.");
 o("public_solver_free",()=>!/\b(omega|unfold)\b/.test(P),"Public proof only transports exact definitions/interfaces.");
 o("exact_foundation_headers",()=>Object.values(I.map.foundation_interfaces).every(x=>typeof x==="string"&&F.includes(x)),"All four recorded Foundation interfaces are literal.");
 o("carry_definition",()=>I.map.foundation_interfaces.carry==="def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10","The two successor changes use the actual defining recurrence.");
 o("width_index_helper",()=>S.includes("private theorem middle_indices (N j : Nat) (hWidth : N=2*j+2) :\n    j<N ∧ N-j=j+2 ∧ N-1-j=j+1 := by\n  omega"),"Truncated high/mirror indices are exact, including j=0.");
 o("same_center_symmetry",()=>P.includes("have hSym : q (j+1)=q j := by\n    have hs := hq.2.2.2.1 j hj\n    rw [hMirror] at hs\n    exact hs.symm"),"The SAME row yields the adjacent center equality.");
 o("first_carry_recurrence",()=>P.includes("have hC1 : carry q (j+1)=(q j+carry q j)/10 := rfl"),"First low recurrence is definitional.");
 o("second_carry_recurrence",()=>P.includes("have hC2 : carry q (j+2)=(q j+carry q (j+1))/10 := by\n    change (q (j+1)+carry q (j+1))/10=_\n    rw [hSym]"),"The second recurrence uses only SAME center symmetry.");
 o("existing_nonoverflow_equation",()=>P.includes("have he := next_column_no_overflow q N j hj hq.2.2.2.1 hZero"),"The generic Foundation equation is reused, not reproved.");
 o("exact_middle_rewrite",()=>P.includes("rw [hTarget,hHigh,hMirror] at he"),"Target17 和 both exact indices are substituted in the inherited equation.");
 o("scalar_bounds_and_call",()=>P.includes("exact middle_seventeen_scalar (q j) (carry q j)\n    (carry q (j+1)) (carry q (j+2))\n    (hq.2.2.1 j hj)\n    (carry_bounded q N hq.2.2.1 j (Nat.le_of_lt hj))\n    hC1 hC2 he"),"All four values 和 every scalar premise are supplied.");
 o("four_nat_scalar_type",()=>S.includes("private theorem middle_seventeen_scalar (x c0 c1 c2 : Nat)\n    (hx : x≤18) (hc0 : c0≤1)\n    (h1 : c1=(x+c0)/10) (h2 : c2=(x+c1)/10)\n    (he : 17+10*(c1+c2)=2*x+c0+c1) :\n    (x=8 ∧ c0=1 ∧ c1=0 ∧ c2=0) ∨\n    (x=18 ∧ c0=0 ∧ c1=1 ∧ c2=1) := by\n  omega"),"The scalar helper retains the exact quotient relations 和 current-carry balance.");
 o("full_operand_map",()=>I.map.full_type===T&&I.map.full_arguments===7&&JSON.stringify(I.map.ordered_arguments)===JSON.stringify(["q","N","j","hq","hWidth","hZero","hTarget"]),"Explicit full7 operand map.");
 o("manual_helper_coverage",()=>JSON.stringify(I.manual.helpers.map(x=>x.name))===JSON.stringify(["middle_indices","middle_seventeen_scalar"])&&I.manual.helpers.every(x=>typeof x.assessment==="string"&&x.assessment.length>0),"Both actual helpers have mathematical assessments without cosmetic thresholds.");
 o("inverse_complete_pool",()=>Object.entries(V.pool).every(([sha,x])=>sha===x.record.computed_git_blob&&id(x.body,x.record)),"Whole empty/source/audit bodies are present.");
 function step(body,s,rev){const b=U.utf8Encode(body),r=U.utf8Encode(V.pool[rev?s.insert:s.remove].body),v=U.utf8Encode(V.pool[rev?s.remove:s.insert].body),at=s.offset;if(!Number.isSafeInteger(at)||at<0||at+r.length>b.length||!U.equalBytes(b.slice(at,at+r.length),r))throw Error("invalid inverse span");const out=new Uint8Array(b.length-r.length+v.length);out.set(b.slice(0,at));out.set(v,at);out.set(b.slice(at+r.length),at+v.length);return U.utf8Decode(out);}
 o("inverse_forward",()=>V.pairs.every(x=>{let b=V.pool[x.before].body;for(const s of x.stages)b=step(b,s,false);return b===V.pool[x.after].body;}),"Two exact source/audit creations reconstruct.");
 o("inverse_reverse",()=>V.pairs.every(x=>{let b=V.pool[x.after].body;for(const s of [...x.stages].reverse())b=step(b,s,true);return b===V.pool[x.before].body;}),"Both inverses restore the empty predecessor.");
 o("inverse_shape",()=>V.pairs.length===2&&V.pairs.reduce((n,x)=>n+x.stages.length,0)===2&&Object.keys(V.pool).length===3&&V.pairs[0].after===I.roles.source&&V.pairs[1].after===I.roles.audit,"Exact2 pairs/2 stages/2 positions/3 bodies.");
 o("new_source_scope",()=>I.prior_comparison_invocations===0&&I.native===0&&I.finite_enumeration===0&&I.ancestor_gate_replay===0,"One new bounded source comparison; no ancestral or native work.");
 const failed=observations.filter(x=>!x.pass);
 return{schema:"p196.source-checks.nongrowing-even-middle-seventeen.v1",status:failed.length?"FAIL":"PASS",total:observations.length,passed:observations.length-failed.length,failed,observations,selected:I.selected,native:0,finite_enumeration:0,ancestor_gate_replay:0};
}
