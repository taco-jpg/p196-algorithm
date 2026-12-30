"use strict";
function prefixInverse(){
const nm=new Map(),gm=new Map();
function ng(w,l=0,h=0){const key=w.join(",")+"|"+l+"|"+h;if(nm.has(key))return nm.get(key);if(!w.length)return[[]];const out=[];for(let a=0;a<=18;a++)for(let z=0;z<2;z++)if(Math.floor((a+z)/10)===h&&w[0]===(a+l)%10+(a+z)%10)for(const t of ng(w.slice(1),Math.floor((a+l)/10),z))out.push([a,...t]);nm.set(key,out);return out;}
function gt(w,prev,l,h){const key=w.join(",")+"|"+prev+"|"+l+"|"+h;if(gm.has(key))return gm.get(key);if(!w.length)return[0,1].some(z=>Math.floor((prev+z)/10)===h)?[[]]:[];const out=[];for(let a=0;a<=18;a++)for(let z=0;z<2;z++)if(Math.floor((prev+z)/10)===h&&w[0]===(a+l)%10+(prev+z)%10)for(const t of gt(w.slice(1),a,Math.floor((a+l)/10),z))out.push([a,...t]);gm.set(key,out);return out;}
function g(w){if(!w.length||w[0]===0||w[0]>10)return[];const a=w[0]<=9?w[0]+9:9;return gt(w.slice(1),a,Math.floor(a/10),1).map(t=>[a,...t]);}
return{ng,g};}
function prepare(source,audit,api,closure,reuse,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 test("whole_source_identity",eq(H(source),api.source));test("whole_audit_identity",eq(H(audit),api.audit));
 const ep=api.endpoints[0];test("complete_public_type",source.includes(ep.declaration+" := by")&&eq(H(ep.raw_type),ep.raw_type_pin));
 test("full170_byte_type_eight_callers",ep.raw_type_pin.bytes===170&&eq(ep.arguments,["k","W","a","d","hW","ha","can","word"]));
 test("complete_imported_example",audit.includes("example"+ep.raw_type+" :=")&&audit.includes(ep.local_name+" "+ep.arguments.join(" ")));
 test("one_public_theorem",(source.match(/^theorem /gm)||[]).length===1);
 test("no_proof_bypass",!/\b(sorry|admit|native_decide)\b/.test(source)&&!/(^|\n)\s*(axiom|unsafe|constant)\b/.test(source));
 test("known_contradiction_tactic_not_used",!source.includes("by_contra"));
 test("original_actual_caller",ep.raw_type.includes("Canonical (orbit 196 k) d W")&&ep.raw_type.includes("(hW : 6≤W)")&&!ep.raw_type.includes("k<")&&!ep.raw_type.includes("k≤"));
 test("accepted107_zero_pending",closure.providers.length===107&&closure.pending_providers.length===0);
 const all=closure.providers,seen=new Set(),active=new Set(),errors=[];
 function visit(n){if(n==="Std"||n==="Lean")return;if(active.has(n)){errors.push("cycle:"+n);return;}if(seen.has(n))return;const x=all.find(y=>y.module===n);if(!x){errors.push("missing:"+n);return;}active.add(n);for(const d of x.imports)visit(d);active.delete(n);seen.add(n);}closure.direct_imports.forEach(visit);
 test("closure107_reachable_acyclic",seen.size===107&&errors.length===0);
 const original=reuse.original_record,provider=reuse.provider;
 test("accepted_head_one_source",provider.source.bytes===original.source_bytes&&provider.source.sha256===original.source_sha256);
 test("accepted_head_one_object",provider.object.bytes===original.object.bytes&&provider.object.sha256===original.object.sha256&&reuse.source_tree.tree.some(x=>x.path.endsWith("OuterOneThreeColumnImage.olean")&&x.sha===provider.object.git_blob&&x.size===provider.object.bytes));
 test("original_three_stages_pass",reuse.original_stages.length===3&&reuse.original_stages.every(s=>s.receipt.status==="PASS"&&s.receipt.returncode===0&&!s.receipt.timed_out));
 const foundation=all.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 test("original_foundation_object_unchanged",reuse.original_stages.every(s=>s.receipt.direct_dependency_bindings[foundation.module].sha256===foundation.object.sha256));
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);test("original_permitted_axioms",Object.values(original.observed_axioms).every(xs=>xs.every(x=>allowed.has(x))));
 test("complete_reused_actual_head_one_type",api.used_accepted_interfaces.at(-1).declaration===reuse.statement.declaration&&reuse.statement.arguments.length===6);
 const I=prefixInverse(),words=[[14,18,2,17,18],[14,18,11,17,18],[7,9,5,18,18],[3,9,12,18,18]],expected=[[],[[7,9,5,18,18]],[[3,9,12,18,18]],[[1,14,15,18,18]]],cells=[];
 for(let i=0;i<4;i++){const ng=I.ng(words[i]).filter(x=>x[0]>0),g=I.g(words[i]);test("complete_original_inverse_"+i,eq(ng.concat(g),expected[i])&&!g.length);cells.push({word:words[i],nongrowing:ng,growing:g});}
 test("same_width_every_selected_source",[7,3,1].every(x=>x<=8)&&source.includes("have sameWidth : K=W")&&source.includes("subst K"));
 test("same_actual_chain",source.includes("hW can word first")&&source.includes("hW ecan eword second")&&source.includes("hW fcan fword third"));
 test("final_actual_head_one_reused",source.includes("(k-1-1-1) g W gcan (by omega) head).1"));
 test("no_bound_reproof",!source.includes("theorem actual196_outer_one_tail_constraints"));
 test("final_contradiction",14>10&&source.includes("change columnSum g W 1=14 at nextColumn"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"P196_SELECTED_14181718_AUTHOR_PREPARATION_V1",status:failed.length?"AUTHOR_PREPARATION_BLOCKED":"SOURCE_ONLY_UNCOMPILED",source:H(source),audit:H(audit),checks:{passed:checks.length-failed.length,failed:failed.length,records:checks},complete_finite_cells:cells,qualification:"Source, metadata and finite arithmetic only. No Lean elaboration or kernel acceptance for the new theorem.",native_invocations:0,accepted_provider_replays:0,p196_status:"UNRESOLVED"};
}
module.exports={prepare};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),{H}=require("./evidence_utils.cjs");
 const [s,a,api,c,reuse]=process.argv.slice(2).map(x=>fs.readFileSync(x,"utf8"));
 const r=prepare(s,a,JSON.parse(api),JSON.parse(c),JSON.parse(reuse),H);process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.checks.failed?1:0;
}
