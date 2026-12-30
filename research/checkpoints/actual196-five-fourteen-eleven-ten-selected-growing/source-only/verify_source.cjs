"use strict";
function prefixInverse(){
const nm=new Map(),gm=new Map();
function ng(w,l=0,h=0){const key=w.join(",")+"|"+l+"|"+h;if(nm.has(key))return nm.get(key);if(!w.length)return[[]];const out=[];for(let a=0;a<=18;a++)for(let z=0;z<2;z++)if(Math.floor((a+z)/10)===h&&w[0]===(a+l)%10+(a+z)%10)for(const t of ng(w.slice(1),Math.floor((a+l)/10),z))out.push([a,...t]);nm.set(key,out);return out;}
function gt(w,prev,l,h){const key=w.join(",")+"|"+prev+"|"+l+"|"+h;if(gm.has(key))return gm.get(key);if(!w.length)return[0,1].some(z=>Math.floor((prev+z)/10)===h)?[[]]:[];const out=[];for(let a=0;a<=18;a++)for(let z=0;z<2;z++)if(Math.floor((prev+z)/10)===h&&w[0]===(a+l)%10+(prev+z)%10)for(const t of gt(w.slice(1),a,Math.floor((a+l)/10),z))out.push([a,...t]);gm.set(key,out);return out;}
function g(w){if(!w.length||w[0]===0||w[0]>10)return[];const a=w[0]<=9?w[0]+9:9;return gt(w.slice(1),a,Math.floor(a/10),1).map(t=>[a,...t]);}
return{ng,g};}
function prepare(source,audit,api,closure,finite,H){
 const checks=[];const test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),inv=prefixInverse();
 test("source_identity",eq(H(source),api.source));
 test("audit_identity",eq(H(audit),api.audit));
 test("single_public_endpoint",(source.match(/^theorem /gm)||[]).length===1);
 test("single_definition",(source.match(/^def /gm)||[]).length===1);
 test("no_proof_bypass",!(/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(source)));
 test("complete_public_type",source.includes(api.endpoints[0].declaration+" := by"));
 test("full_type_pin",eq(H(api.endpoints[0].raw_type),api.endpoints[0].raw_type_pin));
 test("eight_explicit_callers",eq(api.endpoints[0].arguments,["k","W","s","d","hW","hs","can","word"]));
 test("full_definition",source.includes(api.definitions[0].declaration)&&eq(H(api.definitions[0].declaration),api.definitions[0].pin));
 test("two_complete_audit_examples",(audit.match(/^example/gm)||[]).length===2&&audit.includes(api.definitions[0].declaration.split(" : Prop :=\n")[1]));
 test("exact_import",source.startsWith("import P196.Actual196NongrowthAdjacency.OneEightTwelveFifthObstruction\n"));
 const providers=[...closure.providers,...closure.pending_providers],names=new Set(providers.map(x=>x.module));
 test("closure_counts",closure.providers.length===106&&closure.pending_providers.length===1&&names.size===107);
 const holes=[];for(const x of providers)for(const dep of x.imports)if(dep!=="Std"&&!names.has(dep))holes.push({from:x.module,to:dep});
 test("closure_has_no_holes",holes.length===0,holes);
 const seen=new Set(),active=new Set(),cycles=[];
 const walk=n=>{if(n==="Std")return;if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;const x=providers.find(y=>y.module===n);if(!x)return;active.add(n);for(const d of x.imports)walk(d);active.delete(n);seen.add(n);};
 for(const root of closure.direct_imports)walk(root);
 test("closure_107_reachable_acyclic",seen.size===107&&cycles.length===0);
 test("pending_bound_not_accepted",closure.pending_providers[0].module==="P196.Actual196NongrowthAdjacency.OneEightTwelveFifthObstruction"&&closure.pending_providers[0].status==="SOURCE_API_PASS_NATIVE_PENDING");
 for(let s=0;s<2;s++){
   const w=[5,14,11,10,13+4*s],ng=inv.ng(w).filter(x=>x[0]>0),g=inv.g(w),expected=[];
   for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)if(s!==1||b<=c)expected.push([14,18,2+9*a,8+9*b,5+4*s+9*c]);
   test("first_inverse_"+s,eq(ng,[[2,17,5,5,6+2*s]])&&eq(g,expected));
   const t=[2,17,5,5,6+2*s];
   test("second_inverse_"+s,eq(inv.ng(t).filter(x=>x[0]>0),[[1,8,12,12,2+s]])&&inv.g(t).length===0);
   test("pending_lower_bound_contradiction_"+s,2+s<6);
 }
 const physical=[];
 for(let s=0;s<2;s++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let n=0;n<2;n++){
   const q=[14,18,2+9*a,8+9*b,5+4*s+9*c],low=[0],high=[1,1,a,b,c,n];
   for(let i=0;i<5;i++)low.push(Math.floor((q[i]+low[i])/10));
   const emitted=[1+q[0]%10];for(let i=1;i<5;i++)emitted.push((q[i]+low[i])%10+(q[i-1]+high[i])%10);
   const reverse=q.map((v,i)=>Math.floor((v+high[i+1])/10));
   const allowed=(s!==1||b<=c)&&(s!==1||c!==0||n===0);
   const actual=eq(low,[0,1,1,a,b,c])&&eq(reverse,high.slice(0,5))&&eq(emitted,[5,14,11,10,13+4*s]);
   test("physical_bits_"+[s,a,b,c,n].join(""),allowed===actual);
   if(actual)physical.push({s,a,b,c,n,q,low,high,emitted});
 }
 test("complete_26_physical_cells",physical.length===26&&eq(physical,finite.physical));
 for(const width of [6,7,8]){
   let collisions=0;for(let s=0;s<2;s++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
     const q=[14,18,2+9*a,8+9*b,5+4*s+9*c],i=width===8?3:2,j=width-1-i;
     if(q[i]===q[j])collisions++;
   }
   test("symmetry_excludes_source_width_"+width,collisions===0);
 }
 test("actual_predecessor_selected_once",source.includes("first_inverse_cases ⟨s,hs⟩ _ member")&&source.includes("actual_two_seventeen_five_five_selected_impossible\n      (k-1) K s e"));
 test("physical_fifth_equations",source.includes("folded_emission_overflow q K 4")&&source.includes("folded_carry_transition q K 4")&&source.includes("let n := carry q (K-5)"));
 test("two_new_finite_certificates",(source.match(/^  decide$/gm)||[]).length===2&&source.includes("private theorem first_inverse_cases")&&source.includes("private theorem second_inverse"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"P196_SELECTED_MONE_AUTHOR_PREPARATION_V1",status:failed.length?"AUTHOR_PREPARATION_BLOCKED":"SOURCE_ONLY_UNCOMPILED",source:H(source),audit:H(audit),checks:{passed:checks.length-failed.length,failed:failed.length,records:checks},physical_cells:26,complete_first_prefix_cases:2,complete_second_prefix_cases:2,qualifications:["This program checks source text, dependency metadata and finite arithmetic; it does not elaborate or compile Lean.","The1812 lower bound is a separately source-reviewed, still-native-pending dependency.","The growing family is a necessary actual predecessor restriction, not an existence assertion or a P196 proof."],native_invocations:0,accepted_provider_replays:0,p196_status:"UNRESOLVED"};
}
module.exports={prepare};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),{H}=require("./evidence_utils.cjs");
 const [s,a,api,c,f]=process.argv.slice(2).map(x=>fs.readFileSync(x,"utf8"));
 const r=prepare(s,a,JSON.parse(api),JSON.parse(c),JSON.parse(f),H);
 process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.checks.failed?1:0;
}
