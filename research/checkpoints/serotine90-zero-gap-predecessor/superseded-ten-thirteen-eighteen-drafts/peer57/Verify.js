"use strict";

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}



function review101318(input){
 const checks=[],check=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",detail});};
 const R=input.records,count=(s,x)=>s.split(x).length-1;
 for(const [k,r] of Object.entries(R))check("Saved identity "+k,gitBlob(r.source)===r.git_blob&&utf8(r.source).length===r.bytes);
 const ix=JSON.parse(R.index.source),ni=JSON.parse(R.numeric_index.source);
 const s=R.source.source,a=R.audit.source,d=R.donor.source,f=R.foundation.source,n=R.numeric.source,na=R.numeric_audit.source,nd=R.numeric_donor.source;
 check("Draft generic record binds full source and audit",ix.source.sha===R.source.git_blob&&ix.source.bytes===3894&&ix.audit.sha===R.audit.git_blob&&ix.audit.bytes===982);
 check("Draft numeric record binds full source and audit",ni.source.sha===R.numeric.git_blob&&ni.source.bytes===3283&&ni.audit.sha===R.numeric_audit.git_blob&&ni.audit.bytes===1515);
 check("Exact four-module source closure",s.startsWith("import "+ix.import.module+"\n")&&count(s,"\nimport ")===0&&R.donor.git_blob===ix.import.source_git_blob&&d.startsWith("import P196.Foundations.LychrelDigitSums\n")&&n.startsWith("import "+ix.module+"\n")&&count(n,"\nimport ")===0&&ni.dependency.source_git_blob===R.source.git_blob&&R.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("Namespace closures exact",[ [s,ix.module],[n,ni.module] ].every(([x,m])=>count(x,"namespace "+m+"\n")===1&&x.endsWith("end "+m+"\n")));
 const helper=text=>{const start=text.indexOf("private theorem folded_step\n"),tail=text.indexOf("    hb (K-(j+1)) (Nat.sub_le K (j+1)),hlow,hback',he'⟩",start),end=text.indexOf("\n\n",tail);if(start<0||tail<0||end<0)throw Error("helper");return text.slice(start,end).trimEnd();};
 const hs=helper(s);
 check("Literal complete private folded helper",hs===helper(d)&&gitBlob(hs)==="d1639691dd400f6f48f4075c7c2bf74f7e506d5a");
 check("Only public Foundation suppliers in copied helper",["carry_bounded","folded_carry_transition","next_column_no_overflow"].every(x=>hs.includes(x)&&new RegExp("^theorem "+x+"\\b","m").test(f)));
 const ns=s.indexOf("  have hNG : carry q L = 0 :=",s.indexOf("theorem ten_thirteen_third_le_seventeen"));
 const ne=s.indexOf("  omega\n\ntheorem ten_thirteen_eighteen_impossible",ns);
 const os=d.indexOf("  have hNG : carry q L = 0 :=",d.indexOf("theorem ten_thirteen_five_fourteen_incoming_profile")),oe=d.indexOf("  have hThird :",os);
 const np=s.slice(ns,ne),op=d.slice(os,oe),before="  have hL : 4 ≤ L := by",after="  have hL : 3 ≤ L := by";
 check("Complete scalar prefix differs only at width literal",ns>=0&&ne>ns&&os>=0&&oe>os&&count(op,before)===1&&op.replace(before,after)===np);
 check("Exact scalar prefix inverse",count(np,after)===1&&np.replace(after,before)===op);


 check("Public growth supplier reused once",count(s,"outer_ten_large_second_forces_nongrowth q L hq h0 (by omega)")===1&&d.includes("theorem outer_ten_large_second_forces_nongrowth\n    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)\n    (h0 : nextColumns q L 0 = 10) (h1 : 10 ≤ nextColumns q L 1) :\n    carry q L = 0"));
 check("Target width becomes source width after nongrowth",np.includes("have hL : 3 ≤ L := by\n    simpa only [nextWidth, hNG, if_true] using hW")&&f.includes("if carry q L = 0 then L else L + 1"));
 check("No width-four premise or inactive fourth access",!s.includes("4 ≤ L")&&!s.includes("4 ≤ nextWidth")&&count(np,"folded_step q L ")===3&&[0,1,2].every(i=>count(np,"folded_step q L "+i+" ")===1));
 check("First and second exact same-row states retained",np.includes("q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (L-1) = 0")&&np.includes("q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1"));
 check("All third-column scalar facts are explicit normalized atoms",[
  "obtain ⟨b2, l3, h3b, e3, t2, f2⟩",
  "change carry q 3 ≤ 1 at l3","change carry q (L-3) ≤ 1 at h3b",
  "change carry q 3 = q 2 / 10 at e3",
  "change 1 = (q 2 + carry q (L-3)) / 10 at t2",
  "change nextColumns q L 2 + 10 * (carry q 3 + 1) =\n    2 * q 2 + carry q (L-3) at f2"
 ].every(x=>count(np,x)===1)&&hs.includes("a j≤18"));
 check("New scalar terminal proof is precisely Omega",s.slice(ne,s.indexOf("\n\ntheorem ten_thirteen_eighteen_impossible",ne))==="  omega");
 check("Generic exclusion uses unchanged six-input bound",count(s,"have hBound := ten_thirteen_third_le_seventeen q L hq hW h0 h1\n  omega")===1);
 const segment=(text,start,end)=>{const a=text.indexOf(start),b=text.indexOf(end,a);if(a<0||b<=a)throw Error("segment");return text.slice(a,b);};
 const cp=segment(n,"  have hdStep : Canonical (step n) d L","  have hBound := ten_thirteen_third_le_seventeen");
 const dp=segment(nd,"  have hdStep : Canonical (step n) d L","  obtain ⟨hV, hV9, hNG");
 check("Entire canonical representation and join prefix reused literally",cp===dp);
 const tp=segment(n,"  have hage : k - 1 + 1 = k","  exact one_reverse_add_ten_thirteen_third_le_seventeen");
 const dtp=segment(nd,"  have hage : k - 1 + 1 = k","  exact one_reverse_add_ten_four_eighteen_nine_incoming_profile");
 check("Entire actual-time canonical prefix reused literally",tp===dtp);
 check("Canonical predecessor uses exact positive input",cp.includes("canonical_exists n hn")&&cp.includes("canonical_admissible n a V ha")&&cp.includes("representation_next\n    n a v V ha (fun _ _ => rfl)"));
 check("Exact successor width and target representation identified",cp.includes("nextWidth v V = L")&&cp.includes("(step n) d L hdStep")&&cp.includes("rw [hW] at he hrep")&&cp.includes("(step n) (step n) d e L hdStep he).mp rfl"));
 check("Same supplied columns receive the scalar bound",n.includes("have hBound := ten_thirteen_third_le_seventeen v V hv (by omega)\n    ((hjoin 0 (by omega)).symm.trans h0)\n    ((hjoin 1 (by omega)).symm.trans h1)\n  rw [hjoin 2 (by omega)]\n  exact hBound"));
 check("Actual predecessor is positive and exactly one real step",tp.includes("(LychrelCertificates.orbit_add 196 (k - 1) 1).symm")&&tp.includes("Canonical (orbit (orbit 196 (k - 1)) 1) d L")&&n.includes("(DecimalDigits.orbit_positive 196 (by decide) (k - 1))\n    hcan hL h0 h1"));
 check("Actual exclusion retains every explicit caller",n.includes("have hBound := actual196_ten_thirteen_third_le_seventeen k d L hk hd hL h0 h1\n  omega"));
 const publicAPIs=["canonical_exists","canonical_admissible","representation_next","decimalLength_of_canonical","same_width_step_eq_iff_pair_sums","orbit_add","orbit_positive"];
 check("Seven complete canonical transport signatures match Foundation",input.foundation_api_evidence.length===7&&publicAPIs.every(x=>{const r=input.foundation_api_evidence.find(r=>r.name===x);return r&&r.header.length>0&&count(f,r.header+" := by")===1;}));


 const parse=h=>{let r=h.replace(/^theorem\s+\S+/,"").trim(),names=[];while(r.startsWith("(")){let depth=0,end=-1;for(let i=0;i<r.length;i++){if(r[i]==="(")depth++;else if(r[i]===")"&&--depth===0){end=i;break;}}if(end<0)throw Error("binder");const b=r.slice(1,end),c=b.indexOf(":");if(c<0)throw Error("binder colon");names.push(...b.slice(0,c).trim().split(/\s+/));r=r.slice(end+1).trim();}if(!r.startsWith(":"))throw Error("result");return{names,result:r.slice(1).trim()};};
 const contracts=[
  {index:ix,source:s,audit:a,orders:[["q","L","hq","hW","h0","h1"],["q","L","hq","hW","h0","h1","h2"]]},
  {index:ni,source:n,audit:na,orders:[["n","d","L","hn","hd","hL","h0","h1"],["k","d","L","hk","hd","hL","h0","h1"],["k","d","L","hk","hd","hL","h0","h1","h2"]]}
 ];
 for(const k of contracts){
  check("Exact public endpoint count "+k.index.module,(k.source.match(/^theorem /gm)||[]).length===k.index.headers.length&&(k.audit.match(/^example\b/gm)||[]).length===k.index.headers.length);
  for(let i=0;i<k.index.headers.length;i++){
   const e=k.index.headers[i],p=parse(e.full_type),short=e.name.split(".").at(-1),eh=e.full_type.replace(/^theorem\s+\S+/,"example");
   check("Complete source and imported header "+short,count(k.source,e.full_type+" := by")===1&&count(k.audit,eh+" :=\n  "+short+" "+p.names.join(" "))===1);
   check("Ordered explicit caller "+short,JSON.stringify(p.names)===JSON.stringify(k.orders[i])&&p.names.length===e.explicit_arguments);
  }
  check("Axiom-print selection "+k.index.module,k.index.headers.every(e=>count(k.source,"#print axioms "+e.name.split(".").at(-1)+"\n")===1&&count(k.audit,"#print axioms "+e.name+"\n")===1));
  check("Audit namespace "+k.index.module,k.audit.startsWith("import "+k.index.module+"\n")&&k.audit.includes("open "+k.index.module+"\n"));
 }
 const arities=[...ix.headers,...ni.headers].map(h=>h.explicit_arguments);
 check("Full scope six seven eight eight nine equals38",JSON.stringify(arities)==="[6,7,8,8,9]"&&arities.reduce((x,y)=>x+y,0)===38);
 check("Complete results are exact bound or contradiction",parse(ix.headers[0].full_type).result==="nextColumns q L 2 ≤ 17"&&parse(ix.headers[1].full_type).result==="False"&&ni.headers.slice(0,2).every(e=>parse(e.full_type).result==="columnSum d L 2 ≤ 17")&&parse(ni.headers[2].full_type).result==="False");
 check("No missing positive input or actual time guard",ni.headers[0].full_type.includes("(hn : 0 < n)")&&ni.headers.slice(1).every(e=>e.full_type.includes("(hk : 1 ≤ k)")&&e.full_type.includes("Canonical (orbit 196 k) d L")));
 check("Numeric width is only supplied target width three",ni.headers.every(e=>e.full_type.includes("(hL : 3 ≤ L)"))&&!n.includes("4 ≤ L"));
 check("No proof escape or native evaluation",[s,a,n,na].every(x=>!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|elab)\b/.test(x)));
 check("Generic resource options copied without increase",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"].every(x=>count(s,x)===1&&d.includes(x)));
 check("No unrestricted four-return exclusion",ix.scope_limit.includes("requires that SAME row to be a positive-time image")&&s.includes("No actual-orbit membership or whole fourth-return exclusion is asserted.")&&ni.caller_scope.includes("with1≤k and3≤L"));
 check("Separate source-only pending-native packets",[ix,ni].every(x=>x.compile_status==="UNATTEMPTED"&&x.native_gate==="SEPARATE_UNBOUND_NOT_ADDED_TO_FIXED18_OR9_OR13")&&input.claimed_current_native_receipt===null);
 check("No runtime provider ref or census actions",Object.values(input.actions).every(x=>x===0));
 return{
  schema:"p196-ten-thirteen-eighteen-pair-independent-result-v1",
  status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,
  scope:{modules:2,endpoints:5,args:38,arities:[6,7,8,8,9]},
  reuse:{helper:gitBlob(hs),old_scalar_prefix:gitBlob(op),new_scalar_prefix:gitBlob(np),sole_scalar_prefix_delta:"width 4 to 3",canonical_prefix:gitBlob(cp),actual_time_prefix:gitBlob(tp)},
  mathematical_review:{active_generic_columns:[0,1,2],source_width_derived:3,
   third_context:"x≤18; r≤1; l=x/10; T+10*(l+1)=2*x+r",
   small_case:"x≤9 implies l=0 and T≤9",
   large_case:"10≤x≤18 implies l=1 and T≤17",
   supplied_target_preserved:true,positive_input_required:true,actual_time_at_least_one:true,new_census:false},
  correction_required:false,current_native_receipt:null
 };
}
return review101318(input);
