function validate(input,H,P) {
 const checks=[],check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const old=input.old_source,next=input.new_source,delta=input.delta;
 check("Old exact failed source",H.sha256(old)==="1c804cdf6758ad6d80b2ad2cbd0287af55248d7d6d829b78114316afbbc035b8"&&H.utf8(old).length===39817);
 check("New exact repaired source",H.sha256(next)==="6c42f54b7408ef147527ef0f435ec484165f7c9fce52afbdf0afd5cc95b356bb"&&H.utf8(next).length===40528);
 check("Full exact original compiler log",H.sha256(input.failure_log)==="5649e107e93d8ed520de70e4a7eb2940fa968d0dea02741d4f1aaadcbdd1851c"&&H.utf8(input.failure_log).length===4293);
 let forward=old;
 for(const e of delta.edits){check("Unique forward edit "+e.name,forward.split(e.old).length-1===1);forward=forward.replace(e.old,e.new);}
 check("Whole source exact forward",forward===next);
 let inverse=next;
 for(const e of [...delta.edits].reverse()){check("Unique inverse edit "+e.name,inverse.split(e.new).length-1===1);inverse=inverse.replace(e.new,e.old);}
 check("Whole source exact inverse",inverse===old);
 const a=P.declarations(old),b=P.declarations(next),changed=new Set(["phase54_eleven_small_factor","twelve_phase56_small_scalar","ten_repeated_scalar"]);
 check("Declaration inventory literal",JSON.stringify(a.map(x=>[x.name,x.kind,x.private]))===JSON.stringify(b.map(x=>[x.name,x.kind,x.private])));
 check("All29 theorem declarations",a.filter(x=>x.kind==="theorem").length===29);
 check("Exactly2 own definitions",a.filter(x=>["def","abbrev"].includes(x.kind)).length===2);
 for(let i=0;i<a.length;i++){
  check("Literal header "+a[i].name,a[i].header===b[i].header);
  if(!changed.has(a[i].name))check("Literal unchanged body "+a[i].name,a[i].definition===b[i].definition);
  else{check("Changed private body "+a[i].name,a[i].private===true&&a[i].definition!==b[i].definition);const r=delta.changed_declarations.find(x=>x.name===a[i].name);check("Complete delta declaration "+a[i].name,r&&old.includes(r.old_complete)&&next.includes(r.new_complete)&&r.header===a[i].header);}
 }
 const select=(s,re)=>[...s.matchAll(re)].map(m=>m[0]);
 for(const [name,re] of [["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["audits",/^#print axioms .+$/gm],["macros",/^macro "[\s\S]*?\)\)/gm]])check("Literal "+name,JSON.stringify(select(old,re))===JSON.stringify(select(next,re)));
 check("Ten public audits",select(next,/^#print axioms .+$/gm).length===10);
 check("No prohibited proof devices",! /\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(P.mask(next))&&!next.includes("Mathlib"));
 check("Same unchanged4M and asynchronous policy",next.includes("set_option maxHeartbeats 4000000")&&next.includes("set_option Elab.async false")&&next.includes("set_option autoImplicit false"));
 for(const name of ["returning_phase43_seven_six_zero_late_repeated","returning_phase12_two_second9_seven_six_zero_late_repeated"]){const x=a.find(d=>d.name===name),y=b.find(d=>d.name===name);check("Whole physical producer literal "+name,x&&y&&x.header===y.header&&x.definition===y.definition);}
 const hwhole=b.find(d=>d.name==="phase54_eleven_small_factor").definition;
 check("Only outer reverse unfold before exact hvr rewrite",hwhole.includes("rw [List.reverse_cons,exit_append]\n    change (11+exitCarry (v::c::C).reverse 0)/10=1\n    simp only [hvr,Nat.reduceAdd,Nat.reduceDiv]"));
 const twelve=b.find(d=>d.name==="twelve_phase56_small_scalar").definition;
 check("Same real p and t split",twelve.includes("p=0 ∨ p=1")&&twelve.includes("t=0 ∨ t=1")&&twelve.includes("rcases hdset with rfl | rfl | rfl"));
 check("Explicit x e h substitutions preserve equations",["at hx\n    subst x","at he\n    subst e","at hh\n    subst h"].every(x=>twelve.includes(x)));
 const ten=b.find(d=>d.name==="ten_repeated_scalar").definition;
 check("hc2 proof isolates its exact premises",ten.includes("clear hd hp ht hx he hh hhlo d p x e t h")&&ten.includes("a=9 ∨ a=10")&&ten.includes("w=0 ∨ w=1"));
 const truth=[];
 for(const d of [9,10,11])for(const p of [0,1])for(const t of [0,1]){
  const x=d%10+(d+p)%10,e=Math.floor((x+t)/10),h=(x+1)%10+(16+e)%10,domain=Math.floor((d+p)/10)===1;
  const row={d,p,t,x,e,h,domain,claim:!domain||h<=10};truth.push(row);check("Twelve exact branch "+[d,p,t].join(","),row.claim,row);
 }
 const chain=[];
 for(const a of [9,10])for(const w of [0,1]){
  const q=Math.floor((a+w)/10),c=(a+1)%10+(a+w)%10,row={a,w,q,c,claim:q!==1||c<=2};chain.push(row);check("Ten hc2 exact branch "+[a,w].join(","),row.claim,row);
 }
 check("Prior276 full body review",H.sha256(input.root276_text)==="1047ea3971619fce85dc38a662082974524f087ced83f89d7c6c0620db0619d8"&&JSON.parse(input.root276_text).validation.complete_body_findings===29);
 check("Prior83 full preventive delta",H.sha256(input.cap83_text)==="3ec46b6ace92997a89831c93dfb4c21980b8f89590436d09e8781e294b6bb7b5"&&JSON.parse(input.cap83_text).coverage.unchanged_existing_theorem_bodies===28);
 check("Current671 exact authority",H.sha256(input.core671_text)==="75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de");
 const core=JSON.parse(input.core671_text);
 check("LateHeads supplier now accepted669",core.pairs[668].module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateHeads"&&core.pairs[668].source_sha256==="8dab464eafda302c5ecacb86b04964da5ad1e74d0fff5ab633f4659e6a5c5ddb");
 check("Current named phase54 defining source",core.pairs.some(p=>p.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoFiftyFive"&&p.source_sha256==="fd37d51ef3ae57db149dc1ea998baffa3a66a1002444ec8360e817bb5e6be8fd"));
 return {checks,truth,chain,source_identity:H.id(next),old_identity:H.id(old),new_body_count:3,literal_other_body_count:26,all29_headers_literal:true,whole_physical_parents_literal:true,native_status:"UNCOMPILED"};
}