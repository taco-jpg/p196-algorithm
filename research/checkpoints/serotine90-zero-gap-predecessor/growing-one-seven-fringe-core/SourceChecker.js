function checkGrowingOneSevenFringeSource(I,U) {
  "use strict";
  const observations=[];
  function observe(id,fn,evidence){try{observations.push({id,pass:fn()===true,evidence});}catch(e){observations.push({id,pass:false,error:String(e),evidence});}}
  function get(role){const x=I.pool[I.roles[role]];if(!x||typeof x.body!=="string")throw Error("missing full role "+role);return x.body;}
  const S=get("source"),A=get("audit"),F=get("foundation"),M=JSON.parse(get("map")),V=JSON.parse(get("inverse")),R=JSON.parse(get("manual"));
  const ps=S.indexOf("theorem growing_one_seven_fringe\n"),pe=S.indexOf(" := by\n",ps);
  const T=S.slice(ps+"theorem growing_one_seven_fringe".length,pe);
  const P=S.slice(pe+" := by\n".length,S.indexOf("\n#print axioms",pe));
  const as=A.indexOf("example\n"),ae=A.indexOf(" :=\n",as),AT=A.slice(as+"example".length,ae);
  const expected="\n    (q : Nat→Nat) (N : Nat)\n    (hq : Admissible N q) (hN : 2≤N)\n    (hGrow : carry q N=1)\n    (h0 : nextColumns q N 0=1)\n    (h1 : nextColumns q N 1=7)\n    (hBack2 : backCarry q N 2=0) :\n    q 0=10 ∧ carry q 1=1 ∧\n      ((q 1=6 ∧ carry q 2=0 ∧ backCarry q N 1=0) ∨\n       (q 1=15 ∧ carry q 2=1 ∧ backCarry q N 1=1))";
  function strip(s){let out="",i=0,d=0,line=false;while(i<s.length){if(line){if(s[i]==="\n"){line=false;out+="\n";}i++;continue;}if(d){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else i++;continue;}if(s.slice(i,i+2)==="--"){line=true;i+=2;continue;}if(s.slice(i,i+2)==="/-"){d=1;i+=2;continue;}out+=s[i++];}if(d)throw Error("unclosed comment");return out;}
  function idOK(body,r){const v=U.rawIdentity(U.utf8Encode(body));return v.bytes===r.bytes&&v.computed_git_blob===r.computed_git_blob&&v.sha256===r.sha256;}
  const names=["fringe_one_room","fringe_outer_index","fringe_outer_scalar","fringe_reflected_first","fringe_second_scalar"];
  const order=["q","N","hq","hN","hGrow","h0","h1","hBack2"];
  observe("direct_whole_body_identities",()=>Object.entries(I.pool).every(([sha,x])=>sha===x.record.computed_git_blob&&idOK(x.body,x.record)),"All frozen direct bodies retain exact UTF8 byte length, SHA256 和 Git blob SHA.");
  observe("selected_first_pair",()=>I.roles.source==="859a3b3645c8b43ac7baecde2efb7e530dd85e6e"&&I.roles.audit==="46e6ae8520c570c86731b9eac188a9b74d816fba","The selected source/audit remain the published first pair.");
  observe("foundation_identity",()=>I.roles.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2","Exact complete Foundation is held.");
  observe("foundation_only_import",()=>JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.Foundation"]),"No additional Lean module dependency.");
  observe("audit_import",()=>JSON.stringify(A.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.GrowingOneSevenFringe"]),"Audit imports the selected module.");
  observe("module_namespace",()=>S.includes("namespace P196.Direct196Nongrowth.GrowingOneSevenFringe\n")&&S.endsWith("end P196.Direct196Nongrowth.GrowingOneSevenFringe\n"),"Exact namespace boundaries.");
  observe("full_eight_type",()=>ps>=0&&pe>ps&&T===expected,"All eight arguments, 2≤N 和 both correlated phases are literal.");
  observe("literal_audit_type",()=>as>=0&&ae>as&&AT===T,"The complete imported example type matches.");
  observe("ordered_audit_call",()=>A.includes(":=\n  growing_one_seven_fringe q N hq hN hGrow h0 h1 hBack2\n"),"Every argument is explicitly supplied.");
  observe("axioms_queries",()=>S.includes("#print axioms growing_one_seven_fringe\n")&&A.includes("#print axioms P196.Direct196Nongrowth.GrowingOneSevenFringe.growing_one_seven_fringe\n"),"Queries are present, not executed here.");
  observe("no_unproved_term",()=>!/\b(sorry|admit|axiom|unsafe)\b/.test(strip(S)+" "+strip(A)),"Lean comment-aware token observation.");
  observe("implicit_setting",()=>S.includes("set_option autoImplicit false\n")&&A.includes("set_option autoImplicit false\n"),"No inferred unnamed premise setting.");
  observe("private_helper_inventory",()=>JSON.stringify([...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(names),"Exact five private declarations.");
  observe("public_solver_free",()=>!/\b(omega|unfold)\b/.test(P),"Public theorem uses explicit helper/API assembly.");
  observe("literal_foundation_interfaces",()=>Object.values(M.foundation_interfaces).every(x=>typeof x==="string"&&F.includes(x)),"All recorded Foundation interfaces are literal source spans.");
  observe("admissible_projection_layout",()=>M.foundation_interfaces.Admissible==="def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)","Positivity, bound 和 symmetry projections agree.");
  observe("outer_api_inputs",()=>P.includes("next_column_overflow_outer q N hq.1 hGrow")&&P.includes("hq.2.1 (carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt hi)) hOuter"),"SAME-row outer equation, positivity 和 carry bound.");
  observe("interior_api_inputs",()=>P.includes("next_column_overflow_interior q N 1\n    (by decide) hi hq.2.2.2.1 hGrow"),"Index1 lies strictly inside the exact row.");
  observe("current_carry_equation",()=>P.includes("change nextColumns q N 1+10*(carry q 2+carry q (N-1+1)) =\n    q 1+q 0+carry q 1+backCarry q N 1 at hInterior"),"The normalized equation retains current carry q1.");
  observe("high_index_growth_join",()=>P.includes("rw [fringe_outer_index N hN,hGrow,h1,hQZero,hLowOne] at hInterior"),"Only the exact high-index identity permits hGrow substitution.");
  observe("reflected_api_projection",()=>S.includes("have he := (folded_carry_transition q N 1 hi hq.2.2.2.1).2"),"The reflected recurrence uses the second projection.");
  observe("reflected_zero_index_join",()=>S.includes("have hind : N-1-1=N-2 := by omega")&&S.includes("have hZero : carry q (N-2)=0 := hBack2")&&S.includes("simpa only [backCarry,hind,hZero,Nat.add_zero] using he"),"The reflected carry2 zero has the exact predecessor index.");
  observe("outer_scalar_inlets",()=>S.includes("private theorem fringe_outer_scalar (a c : Nat)\n    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :\n    a=10 ∧ c=1 := by\n  omega"),"Two-value scalar helper retains all needed hypotheses.");
  observe("second_scalar_inlets",()=>S.includes("private theorem fringe_second_scalar (a c b : Nat)\n    (ha : a≤18) (hr : b=a/10)\n    (he : 7+10*(c+1)=a+10+1+b) :\n    (a=6 ∧ c=0 ∧ b=0) ∨ (a=15 ∧ c=1 ∧ b=1) := by\n  omega"),"Three-value quotient/balance classification.");
  observe("second_scalar_call",()=>P.includes("fringe_second_scalar (q 1) (carry q 2) (backCarry q N 1)\n      (hq.2.2.1 1 hi) hBackOne hInterior"),"Every scalar argument comes from the SAME row.");
  observe("operand_map_full_type",()=>M.public_type===T&&M.audit_type===AT&&M.full_arguments===8&&JSON.stringify(M.ordered_arguments)===JSON.stringify(order),"Map retains the exact full8 type/order.");
  observe("manual_helper_coverage",()=>JSON.stringify(R.helper_assessments.map(x=>x.name))===JSON.stringify(names)&&R.helper_assessments.every(x=>typeof x.assessment==="string"&&x.assessment.length>0)&&R.public_type===T,"Every actual helper has a nonempty manual assessment bound to this type.");
  observe("inverse_pool_identities",()=>Object.entries(V.pool).every(([sha,x])=>sha===x.record.computed_git_blob&&idOK(x.body,x.record)),"All inverse before/after bodies are complete.");
  function stage(body,s,rev){const b=U.utf8Encode(body),r=U.utf8Encode(V.pool[rev?s.insert:s.remove].body),v=U.utf8Encode(V.pool[rev?s.remove:s.insert].body),p=s.offset;if(!Number.isSafeInteger(p)||p<0||p+r.length>b.length||!U.equalBytes(b.slice(p,p+r.length),r))throw Error("invalid positioned span");const out=new Uint8Array(b.length-r.length+v.length);out.set(b.slice(0,p));out.set(v,p);out.set(b.slice(p+r.length),p+v.length);return U.utf8Decode(out);}
  observe("inverse_forward",()=>V.pairs.every(p=>{let b=V.pool[p.before].body;for(const s of p.stages)b=stage(b,s,false);return b===V.pool[p.after].body;}),"Both creation paths reconstruct exact selected bytes.");
  observe("inverse_reverse",()=>V.pairs.every(p=>{let b=V.pool[p.after].body;for(const s of [...p.stages].reverse())b=stage(b,s,true);return b===V.pool[p.before].body;}),"Both reverse paths restore the empty predecessor.");
  observe("inverse_shape",()=>V.pairs.length===2&&V.pairs.reduce((n,p)=>n+p.stages.length,0)===2&&Object.keys(V.pool).length===3&&V.pairs[0].after===I.roles.source&&V.pairs[1].after===I.roles.audit,"Exact2 pairs/2 stages/2 positions/3 pooled bodies.");
  observe("new_source_only_scope",()=>I.comparison.completed_at_freeze===0&&I.comparison.author_or_ancestor_replay===0&&I.native===0&&I.finite_enumeration===0,"One new source observation; no native or ancestor gate.");
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196.source-checks.growing-one-seven-fringe.v1",status:failed.length?"FAIL":"PASS",total:observations.length,passed:observations.length-failed.length,failed,observations,selected:I.selected,native:0,finite_enumeration:0,ancestor_gate_replay:0};
}
