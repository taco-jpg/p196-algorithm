"use strict";
const {H}=require("./hash_runtime.cjs");
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function declarations(s){
 const ms=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_']+)/gm)];
 return ms.map((m,i)=>{const e=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index),end=e<0?s.length:e,cut=s.indexOf(":=",m.index);if(cut<0||cut>=end)throw Error("Declaration delimiter");return{name:m[3],private:!!m[1],start:m.index,end,whole:s.slice(m.index,end),header:s.slice(m.index,cut),raw:s.slice(m.index+m[0].length,cut)};});
}
function applyFrame(s,f,inverse=false){
 const d=declarations(s).find(d=>d.name===f.declaration),a=inverse?f.after:f.before,b=inverse?f.before:f.after;
 if(!d||d.whole.split(a).length-1!==1)throw Error("Frame occurrence "+f.id);
 return s.slice(0,d.start)+d.whole.replace(a,b)+s.slice(d.end);
}
function checkTask40(x){
 const checks=[],add=(id,ok)=>checks.push({id,ok:!!ok}),refs=Object.fromEntries(x.references.map(r=>[r.id,r]));
 const text=id=>refs[id].content,api=JSON.parse(text("original_api")),frames=x.frames,before=text("before_source"),after=x.current_source,audit=text("original_audit");
 for(const r of x.references)add("complete-input-pin:"+r.id,same(H(r.content),r.pin));
 add("current-source-pin",same(H(after),x.current_source_pin));
 add("exact-before-authority",H(before).git_blob==="2e6c0cfa416d17afe648f8b1765b62740b930219"&&H(before).bytes===57583);
 add("exact-original-audit",H(audit).git_blob==="9206445bdb803b671f0c58edf987629e4c8bf02d"&&H(audit).bytes===13482);
 add("fourteen-bounded-frames",frames.length===14);
 let forward=before;
 for(const f of frames){
  add("frame-before-pin:"+f.id,same(H(f.before),f.before_pin));
  add("frame-after-pin:"+f.id,same(H(f.after),f.after_pin));
  add("frame-byte-delta:"+f.id,H(f.after).bytes-H(f.before).bytes===f.byte_delta);
  const d=declarations(forward).find(d=>d.name===f.declaration);add("one-position-bound-occurrence:"+f.id,!!d&&d.whole.split(f.before).length-1===1);
  forward=applyFrame(forward,f);
 }
 add("complete-forward-exact",forward===after);
 let reverse=after;
 for(const f of [...frames].reverse())reverse=applyFrame(reverse,f,true);
 add("complete-inverse-exact",reverse===before);
 add("exact-source-delta556",H(after).bytes-H(before).bytes===556&&frames.reduce((n,f)=>n+f.byte_delta,0)===556);
 const oldD=declarations(before),newD=declarations(after),changed=new Set(frames.map(f=>f.declaration));
 add("fifty-one-declarations",oldD.length===51&&newD.length===51);
 add("eleven-affected-declarations",changed.size===11);
 for(let i=0;i<oldD.length;i++){
  const a=oldD[i],b=newD[i];
  add("declaration-order:"+a.name,a.name===b.name&&a.private===b.private);
  add("header-preserved:"+a.name,a.name==="five_seven_second_scalar"?a.header.replace("(ha : a ≤ 1)","(_ha : a ≤ 1)")===b.header:a.header===b.header);
  if(!changed.has(a.name))add("unrelated-whole-declaration:"+a.name,a.whole===b.whole);
 }
 add("forty-unrelated-declarations",oldD.filter(d=>!changed.has(d.name)).length===40);
 add("exact-fifty-literal-headers",oldD.filter((d,i)=>d.header===newD[i].header).length===50);
 add("seven-old-zero-new-by-contra",(before.match(/\bby_contra\b/g)||[]).length===7&&(after.match(/\bby_contra\b/g)||[]).length===0);
 for(const f of frames.filter(f=>f.kind==="same-goal-decidable-wrapper")){
  const m=f.before.match(/^(\s*)by_contra (\w+)\n/m),indent=m[1].replace(/^\n/,""),hyp=m[2],goal=f.evidence.goal;
  add("same-proposition-wrapper:"+f.id,f.after.includes(indent+"by_cases "+hyp+" : "+goal+"\n"+indent+"· exact "+hyp+"\n"+indent+"apply False.elim\n"));
 }
 function block(s,name){return declarations(s).find(d=>d.name===name).whole.trimEnd();}
 add("accepted-two-eleven-literal",block(after,"two_eleven_growing_second_scalar")===block(text("task19_scalar_source"),"two_eleven_growing_second_scalar"));
 add("private-unused-binder-literal-pattern",block(after,"five_seven_second_scalar")===block(text("task33_compatibility_source"),"five_seven_second_scalar"));
 for(const [name,v,caseName,h0,h1]of [["admissible_one_five_thirteen_fourth_ge_eight","b","hb01","hb0","hb1"],["growing_five_seven_nine_zero_impossible","b","hb01","hb0","hb1"],["ten_five_nine_zero_forces_nongrowing","a","ha01","ha0","ha1"]]){
  const d=block(after,name);add("local-let-preserved:"+name,d.includes("let "+v+" := carry p"));
  add("named-equality-rewrite:"+name,d.includes("rcases "+caseName+" with "+h0+" | "+h1+"\n    · rw ["+h0+"]\n      omega\n    · rw ["+h1+"]\n      omega"));
 }
 const incoming=block(after,"actual196_one_six_fourteen_nine_incoming");
 add("closed-third-no-post-decide",incoming.includes("    rw [hp2,hl2,ha0]\n  have he3'")&&!incoming.includes("rw [hp2,hl2,ha0]\n    decide"));
 add("closed-fourth-no-post-decide",incoming.includes("    rw [hp3,hl3]\n  refine")&&!incoming.includes("rw [hp3,hl3]\n    decide"));
 const filtered=(s,re)=>s.split("\n").filter(l=>re.test(l));
 add("all-four-imports-literal",same(filtered(before,/^import /),filtered(after,/^import /))&&same(filtered(after,/^import /).map(l=>l.slice(7)),api.direct_dependencies));
 add("all-options-literal",same(filtered(before,/^set_option /),filtered(after,/^set_option /)));
 add("all-seven-source-prints-literal",same(filtered(before,/^#print axioms /),filtered(after,/^#print axioms /))&&filtered(after,/^#print axioms /).length===7);
 const names=Object.keys(api.raw_public_types),examples=[...audit.matchAll(/^example\b/gm)].map((m,i,ms)=>{const end=i+1<ms.length?ms[i+1].index:audit.indexOf("\n#print axioms",m.index),cut=audit.indexOf(":=",m.index);return{raw:audit.slice(m.index+7,cut),body:audit.slice(cut+2,end<0?audit.length:end).trim()};});
 add("seven-full-endpoints",names.length===7&&examples.length===7&&newD.filter(d=>!d.private).length===7&&api.explicit_imported_types===7);
 for(let i=0;i<names.length;i++){
  const full=names[i],name=full.split(".").pop(),a=oldD.find(d=>d.name===name),b=newD.find(d=>d.name===name),args=api.argument_order[full];
  add("public-raw-statement-literal:"+name,a.raw===b.raw);
  for(const field of ["raw_public_types","raw_expanded_types"])add(field+":"+name,api[field][full]===b.raw);
  for(const field of ["full_public_types","full_expanded_types"])add(field+":"+name,api[field][full]===b.raw.trim());
  add("audit-full-raw-type:"+name,examples[i].raw===b.raw);
  add("audit-explicit-caller:"+name,examples[i].body==="by\n  exact "+full+" "+args.join(" "));
  add("exact-argument-count:"+name,args.length===[7,8,8,9,9,9,9][i]&&api.explicit_argument_counts[full]===args.length);
 }
 add("full-parent-return-proof-literal",block(before,"actual196_one_six_fourteen_nine_return_frontier")===block(after,"actual196_one_six_fourteen_nine_return_frontier"));
 add("native-acceptance-unclaimed",x.native_acceptance===false&&x.task40_measured_native_failure===false);
 add("no-new-mathematical-claim",x.new_mathematical_claim===false);
 return{schema:"p196-task40-bounded-current-compatibility-checks-v1",author:"Serotine134 /root/verification_access",checks_passed:checks.filter(c=>c.ok).length,checks_failed:checks.filter(c=>!c.ok).length,checks};
}
module.exports={checkTask40};
