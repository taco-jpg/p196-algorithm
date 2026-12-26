function verifyFirstEdgeSource(I,pin){
 "use strict";
 const checks=[],C=(id,pass,detail)=>checks.push({id,status:pass?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit,F=I.foundation,B=I.baseline,N=I.core;
 const module="P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile",short="actual196_ten_four_surviving_parent_incoming_profile",fqn=module+"."+short;
 const expect={
  source:{bytes:18169,git_blob:"5a1a6c085e30c0696057cfddf27d599ae3760c67",sha256:"a8435b4d856bd2f052be7ac3d0f2ceda15bb1368c20e9fa510f121e359f9c256"},
  audit:{bytes:3000,git_blob:"7a256f922e306fb7c8fac4ad5d2ff0b31c6163cc",sha256:"fe79c6a94ebfc67bb6983caa1316aa554f87b8cba89c3288683cd3ddca845b75"},
  foundation:{bytes:218799,git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"},
  baseline:{bytes:22807,git_blob:"47156c3cdb8abbb0c8bfe8d24b2d491bbcd482cf",sha256:"6fd62ca1f47f4ea469d0c7ceca2731554735b509a3e7d57c064f9e9ebf015bee"},
  core:{bytes:15869,git_blob:"0e3ee007562cd49fafd07cd99beb33ccd24f9845",sha256:"3f5242bbc37015bd2b92e8ca6a1688b543950cb41c21e53d76d035ed637b8fe5"}
 };
 for(const [name,txt] of Object.entries({source:S,audit:A,foundation:F,baseline:B,core:N})){const p=pin(txt);for(const key of ["bytes","git_blob","sha256"])C(name+"_"+key,p[key]===expect[name][key]);}
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 C("foundation_only_import",eq(imports(S),["P196.Foundations.LychrelDigitSums"]));
 C("full_module_only_audit_import",eq(imports(A),[module]));
 C("one_public_endpoint",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[short]));
 C("one_full_audit_example",[...A.matchAll(/^example\b/gm)].length===1);
 C("namespace_exact",S.includes("\nnamespace "+module+"\n")&&S.endsWith("\nend "+module+"\n"));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){C("source_option:"+option,S.includes("set_option "+option+"\n"));C("audit_option:"+option,A.includes("set_option "+option+"\n"));}
 C("no_proof_holes_or_native_shortcuts",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b/.test(S+"\n"+A));
 C("no_new_axiom_or_constant_declarations",!/^\s*(?:axiom|constant)\b/m.test(S+"\n"+A));
 const start=S.indexOf("theorem "+short)+("theorem "+short).length,rawS=S.slice(start,S.indexOf(" := by",start)),rawA=A.slice(A.indexOf("example")+7,A.indexOf(" :=")),type=rawS.trim();
 C("full_trimmed_audit_type_exact",type===rawA.trim());
 C("type_has_same_actual_predecessor",type.includes("Canonical (orbit 196 (k-1)) a L"));
 C("type_retains_all_column_equalities",type.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i)"));
 C("type_retains_true_width",type.includes("nextWidth (columnSum a L) L = W")&&type.includes("4 ≤ L"));
 C("type_retains_all_caller_guards",["(hk : 0 < k)","(hc : Canonical (orbit 196 k) d W)","(hW : 5 ≤ W)","(hv : v ≤ 1)","(hw : w ≤ 1)","(hwv : w ≤ v)"].every(x=>type.includes(x)));
 const argNames=[];let depth=0,begin=-1;
 for(let i=0;i<type.length;i++){if(type[i]==="("){if(depth++===0)begin=i+1;}else if(type[i]===")"){if(--depth===0){const b=type.slice(begin,i);argNames.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}}else if(type[i]===":"&&depth===0)break;}
 C("all_fifteen_arguments_preserved",eq(argNames,["k","W","v","w","d","hk","hc","hW","hv","hw","hwv","h0","h1","h2","h3"]));
 const app=A.slice(A.indexOf(" :=")+3,A.indexOf("\n#print")).trim();
 C("audit_applies_every_argument_without_specialization",app===fqn+" "+argNames.join(" "));
 const prints=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
 C("one_source_fqn_axiom_command",eq(prints(S),[fqn]));C("one_audit_fqn_axiom_command",eq(prints(A),[fqn]));
 const doc=JSON.parse(I.api);
 C("author_type_map_matches_actual_source",doc.full_public_types[fqn]===type);
 C("author_type_map_matches_actual_full_audit",doc.full_expanded_types[fqn]===rawA.trim());
 C("author_actual_pair_binding",doc.reviewed_commit==="0bc95f9bbebfb33d6f2b9176fa3d81299b44446c"&&doc.source.commit===doc.reviewed_commit&&doc.audit.commit===doc.reviewed_commit);
 C("author_native_pending",doc.native_acceptance===false&&doc.status==="SOURCE_ONLY_NATIVE_PENDING");
 const decl=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error("missing "+n);const tail=s.slice(m.index),nxt=/\n(?:private (?:theorem|def)|theorem|def|#print|end)\b/.exec(tail);let out=nxt?tail.slice(0,nxt.index):tail;return out.replace(/\n\/--[^\0]*$/,"").trim();};
 const reuse=[];for(const n of ["NgCell","ng_cell","ng_0_0_10","GrowingHead","growing_head_ten","growing_emission","high_transition","same_canonical_columns","actual_predecessor"]){const cur=decl(S,n),old=decl(B,n);C("exact_existing_helper:"+n,cur===old);reuse.push({name:n,exact:cur===old,...pin(cur)});}
 C("accepted_canonical_columns_helper_exact",decl(S,"same_canonical_columns")===decl(I.acceptedCanonicalSource,"same_canonical_columns"));
 C("growing_head_direct_positive_width",decl(S,"growing_head").includes("carry_bounded p L ha.2.2.1 1 ha.1")&&decl(S,"growing_head").includes("folded_carry_transition p L 0 ha.1"));
 C("single_canonical_predecessor_before_clock_split",S.indexOf("actual_predecessor k W d hk hc hW")<S.indexOf("  by_cases hng : carry (columnSum a L) L = 0"));
 C("actual_low_bit_used_for_last_ng_choice",S.includes("⟨hv1, hw1, carry p 4,")&&S.includes("p 3 = 9 + 5*b"));
 C("both_incoming_clocks_remain",type.includes("carry (columnSum a L) L = 1 ∧ L+1 = W")&&type.includes("carry (columnSum a L) L = 0 ∧ L = W"));
 C("growing_case_forces_zero_bits",type.includes("((v = 0 ∧ w = 0 ∧ carry"));
 C("zero_index_excluded_before_canonical_exists",decl(S,"actual_predecessor").includes("| zero => omega"));
 C("positive_actual_orbit_used",decl(S,"actual_predecessor").includes("(DecimalDigits.orbit_positive 196 (by decide) k)"));
 const apiNames=["carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","value_injective","canonical_exists","orbit_positive","canonical_admissible","representation_next","decimalLength_of_canonical"];
 for(const n of apiNames)C("foundation_api_present:"+n,new RegExp("\\b(?:theorem|def) "+n+"\\b").test(F));
 C("Core_Nat_namespace",N.includes("namespace Nat"));
 C("Core_Nat_reduceAdd_registration",N.includes("builtin_dsimproc [simp, seval] reduceAdd ((_ + _ : Nat))"));
 C("Core_Nat_reduceMod_registration",N.includes("builtin_dsimproc [simp, seval] reduceMod ((_ % _ : Nat))"));
 C("accepted_Foundation_already_uses_same_Nat_simproc_module",F.includes("simp only [Nat.reduceMod]"));
 const scalars=[];const evalCase=(name,domain,premise,conclusion)=>{let count=0,models=[],bad=[];for(const xs of domain){count++;if(premise(...xs)){models.push(xs);if(!conclusion(...xs))bad.push(xs);}}C("new_scalar:"+name,bad.length===0,{assignments:count,satisfying_assignments:models.length});scalars.push({name,assignment_count:count,satisfying_assignments:models,counterexamples:bad});};
 const domain=(limits)=>{let xs=[[]];for(const n of limits)xs=xs.flatMap(x=>Array.from({length:n},(_,i)=>[...x,i]));return xs;};
 const cell=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(const [name,lo,hi,y,pred] of [
 ["ng_0_0_4",0,0,4,(x,a,b)=>x===2&&a===0&&b===0],
 ["ng_0_0_6",0,0,6,(x,a,b)=>x===3&&a===0&&b===0],
 ["ng_0_0_0",0,0,0,(x,a,b)=>x===0&&a===0&&b===0],
 ["ng_0_0_15",0,0,15,(x,a,b)=>x===7&&a===0&&b===1],
 ["ng_0_1_0",0,1,0,(x,a,b)=>x===10&&a===1&&b===0],
 ["ng_0_1_9",0,1,9,(x,a,b)=>x===9+5*a&&b===1]
 ])evalCase(name,domain([19,2,2]),(x,a,b)=>cell(x,lo,hi,y,a,b),pred);
 evalCase("growing_ten_four_second",domain([19,2]),(x,b)=>Math.floor((x+b)/10)===1&&x%10===4,x=>x===14);
 evalCase("growing_ten_four_third",domain([19,2,2,2]),(x,b,c,v)=>b===Math.floor((x+c)/10)&&(x+1)%10+(14+b)%10===6+9*v,(x,b,c,v)=>v===0&&((x===1&&b===0)||(x===10&&b===1)));
 evalCase("one_delay_positive",domain([2]),()=>true,b=>(1+b)%10>0);
 evalCase("growing_zero_fourth",domain([19,2,2]),(x,b,c)=>b===Math.floor((x+c)/10)&&(x+1)%10+(10+b)%10===0,(x,b,c)=>x===9&&b===0&&c===0);
 const profiles=[
 {target:[10,4,6,0],clock:0,p:[5,2,3,0],lo:[0,0,0,0,0],hi:[0,0,0,0,0]},
 {target:[10,4,6,0],clock:1,p:[9,14,10,9],lo:[0,0,1,1,1],hi:[1,1,1,0,0]},
 {target:[10,4,15,0],clock:0,p:[5,2,7,10],lo:[0,0,0,0,1],hi:[0,0,0,1,0]},
 {target:[10,4,15,9],clock:0,p:[5,2,7,9],lo:[0,0,0,0,0],hi:[0,0,0,1,1]},
 {target:[10,4,15,9],clock:0,p:[5,2,7,14],lo:[0,0,0,0,1],hi:[0,0,0,1,1]}
 ];
 for(let k=0;k<profiles.length;k++){const q=profiles[k];let ok=true;for(let i=0;i<4;i++){ok&&=q.lo[i+1]===Math.floor((q.p[i]+q.lo[i])/10)&&q.hi[i]===Math.floor((q.p[i]+q.hi[i+1])/10);const out=q.clock===0?(q.p[i]+q.lo[i])%10+(q.p[i]+q.hi[i+1])%10:i===0?q.p[0]+1-10*q.lo[1]:(q.p[i]+q.lo[i])%10+(q.p[i-1]+q.hi[i])%10;ok&&=out===q.target[i];}C("listed_profile_carry_and_emission:"+k,ok);}
 const bad=checks.filter(x=>x.status!=="PASS");
 return{schema:"p196-first-edge-source-review-checks-v1",checks_passed:checks.length-bad.length,checks_failed:bad.length,checks,blockers:bad.map(x=>x.id),module,endpoints:[fqn],argument_names:argNames,full_public_types:{[fqn]:type},full_expanded_types:{[fqn]:rawA.trim()},type_pins:{raw_source:pin(rawS),raw_audit:pin(rawA),trimmed:pin(type)},raw_source_audit_types_equal:rawS===rawA,reuse,scalar_case_count:scalars.reduce((s,x)=>s+x.assignment_count,0),scalars,profiles,scope:"Bounded checks of the new scalar implications and literal profile equations only; no seed search, occurrence proof, canonical-realizability claim, or Lean/native execution."};
}
