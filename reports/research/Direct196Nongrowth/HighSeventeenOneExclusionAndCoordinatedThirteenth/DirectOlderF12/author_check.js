function adjacent(I){
 const mod=n=>n%10,car=(q,b)=>Math.floor((q+b)/10);
 const profiles=I.profiles,rows=[],counts={assignments:0,compatible:0,by_profile:[0,0,0],narrow14or15:0};
 for(let z=0;z<profiles.length;z++){
  const P=profiles[z],ln=P.previous.map((q,i)=>car(q,P.low[i]));
  for(const mp of P.m_previous)for(const ml of [0,1])for(let mn=0;mn<=18;mn++)for(const mba of [0,1])for(let bits=0;bits<16;bits++){
   counts.assignments++;
   const [ka,ja,ca,ba]=[0,1,2,3].map(i=>(bits>>i)&1),backs=[ka,ja,ca,ba],lm=car(mp,ml),mb=car(mn,mba),mbp=car(mp,mb);
   const k=mod(mn+lm)+mod(mp+mb);
   if(car(k,ka)!==P.back_next[0])continue;
   const j=mod(k+ln[0])+mod(k+ka);
   if(car(j,ja)!==P.back_next[1])continue;
   const c=mod(j+ln[1])+mod(j+ja);
   if(car(c,ca)!==P.back_next[2])continue;
   const b=mod(c+ln[2])+mod(c+ca);
   if(car(b,ba)!==P.back_next[3])continue;
   const f=mod(b+ln[3])+mod(b+ba);
   if(f<13||f>16)continue;
   const after=[k,j,c,b].map((q,i)=>car(q,ln[i])),mAfter=car(mn,lm);
   const row={profile:z,mp,ml,mn,mba,lm,mb,mbp,mAfter,k,j,c,b,f,lower_next:ln,lower_after:after,back_after:backs};
   if(z===0)throw Error("first profile survived");
   if(z===1){
    if(!(k===10&&j===1&&c===3&&b===6+ca&&[5,14].includes(mn)&&mAfter===mb&&ln.join("")==="1001"&&after.join("")==="1000"&&ka===0&&ja===1&&f===13+2*ca+ba))throw Error("second profile result");
    if([14,15].includes(f)&&ca+ba!==1)throw Error("second narrow carry");
   }else{
    if(!(k===15&&j===11&&c===2+ja&&b===6+ja&&[9,18].includes(mn)&&(mn!==9||mp===6)&&mAfter===mb&&ln.join("")==="1011"&&after.join("")==="1100"&&ka===0&&ja+ca===1&&f===13+2*ja+ba))throw Error("third profile result");
    if([14,15].includes(f)&&ja+ba!==1)throw Error("third narrow carry");
   }
   rows.push(row);counts.compatible++;counts.by_profile[z]++;if([14,15].includes(f))counts.narrow14or15++;
  }
 }

 const first_ng=[];
 const P=profiles[0],ln=P.previous.map((q,i)=>car(q,P.low[i]));
 for(let k=0;k<=18;k++)for(let bits=0;bits<16;bits++){
  const [ka,ja,ca,ba]=[0,1,2,3].map(i=>(bits>>i)&1);
  if(car(k,ka)!==1)continue;const j=mod(k+ln[0])+mod(k+ka);
  if(car(j,ja)!==1)continue;const c=mod(j+ln[1])+mod(j+ja);
  if(car(c,ca)!==1)continue;const b=mod(c+ln[2])+mod(c+ca);
  if(car(b,ba)!==0)continue;const f=mod(b+ln[3])+mod(b+ba);
  if(f>=13&&f<=16){if(k<17)throw Error("first NG lower");first_ng.push({k,j,c,b,f,back_after:[ka,ja,ca,ba]});}
 }
 const growth_only=[];
 for(const mp of [4,13])for(const ml of [0,1])for(let mn=0;mn<=18;mn++)for(const mba of [0,1]){
  const lm=car(mp,ml),mb=car(mn,mba),mbp=car(mp,mb),k=mod(mn+lm)+mod(mp+mb);
  if(k+mbp>14)throw Error("existing bound4");
  growth_only.push({mp,ml,mn,mba,lm,mb,mbp,k});
 }
 if(!counts.by_profile[1]||!counts.by_profile[2]||!first_ng.length)throw Error("missing surviving family");
 return {status:"PASS_NEW_ADJACENT_NECESSARY_FRAME",counts,rows,first_profile_ng_only:first_ng,growth_only_for_first_profile:growth_only,limitations:["These are local arithmetic states only, not finite decimal or actual196 realizations.","The Lean proof is arbitrary-width and uses actual carry equations plus the existing growing bound; this DATA is supplemental.","No old producer, 382-row table, graph, census or supplier proof was replayed."]};
}
function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
function block(s,m){const at=s.indexOf(m);if(at<0)throw Error(m);const z=s.slice(at+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(at):s.slice(at,at+1+z)).trim();}
const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),a=P.decl(O.audit.raw,"example");
for(const[n,o]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("full32-domain",d.names.length===32&&JSON.stringify(d.names.slice(0,31))===JSON.stringify(p.names),d.names);
ok("only-extra-room",d.domain===p.domain+"\n    (hRoomNext : i+3<N)",d.domain);
ok("whole-old31-conclusion",P.compact(P.prop(d.result).left.raw)===P.compact(p.result),pin(p.result));
ok("whole-new-conclusion",P.compact(P.prop(d.result).right.raw)===P.compact(B.extra),B.extra);
ok("literal-full32-audit",P.compact(a.domain)===P.compact(d.domain)&&P.compact(a.result)===P.compact(d.result),pin(a.header));
ok("audit-all32-applied",a.body.includes(B.module+"."+B.endpoint+" "+d.names.join(" ")),d.names);
ok("parent-all31-applied",P.compact(d.body).includes(P.compact(B.parent.endpoint+" "+p.names.join(" "))),p.names);
for(const n of B.helper_names)ok("literal-private-helper-"+n,block(O.source.raw,"private theorem "+n)===block(B.parent.source.raw,"private theorem "+n),pin(block(O.source.raw,"private theorem "+n)));
const cap=P.decl(B.bounds.raw,"theorem growing_next_bound_of_matched_previous");
ok("existing-cap-full10",cap.names.length===10,cap.names);
ok("existing-cap-all10",P.compact(d.body).includes(P.compact("OlderHighAdjacentBounds.growing_next_bound_of_matched_previous m k N (i+2) 4 hm hMG hMapBound (by omega) hMatchedBound")),cap.header);
ok("cap-same-map",d.body.includes("exact hMK (i+3) hRoomNext")&&d.body.includes("have hIndex : i+2+1=i+3 := by omega"),"The supplied actual M/K map is reused at the exact next index.");
ok("cap-normalized-bound14",d.body.includes("change k (i+3)+backCarry m N (i+2)≤14 at hBound"),"Explicit numeral/index normalization.");
let ex=P.prop(B.extra);const guards=[];while(ex.kind==="arrow"){guards.push(P.compact(ex.left.raw));ex=ex.right;}
ok("all-new-guards-conclusion-side",JSON.stringify(guards)===JSON.stringify(["f(i+2)=9","13≤f(i+3)","f(i+3)≤16"]),guards);
ok("kept-earlier-K14",P.compact(ex.left.raw)==="ki=14",ex.left.raw);
ok("two-surviving-families",ex.right.kind==="or",ex.right.raw);
const old=P.spine(P.prop(p.result)),nine=P.spine(old[2].right);
ok("old-F11nine-selection",P.compact(nine[0].raw)==="ki=14"&&P.compact(nine[1].raw)==="f(i+2)=9","whole old first/second split is retained");
for(let z=0;z<4;z++)ok("old-current-lower-bit-"+z,P.compact(nine[2+z].raw)==="carry"+["k","j","c","b"][z]+"(i+2)="+[1,0,1,1][z],nine[2+z].raw);
let casesNode=nine[6],cases=[];while(casesNode.kind==="or"){cases.push(casesNode.left);casesNode=casesNode.right;}cases.push(casesNode);
ok("three-exact-parent-profiles",cases.length===3,cases.length);
for(let z=0;z<3;z++){
 const fs=P.spine(cases[z]),v=I.profiles[z];ok("profile-full-nine-fields-"+z,fs.length===9,fs.length);
 for(let q=0;q<4;q++)ok("profile-coefficient-"+z+"-"+q,P.compact(fs[q].raw)===[ "k","j","c","b"][q]+"(i+2)="+v.previous[q],fs[q].raw);
 ok("profile-both-M-phases-"+z,P.compact(fs[4].raw)==="m(i+2)="+v.m_previous[0]+"∨m(i+2)="+v.m_previous[1],fs[4].raw);
 for(let q=0;q<4;q++)ok("profile-correlated-back-"+z+"-"+q,P.compact(fs[5+q].raw)==="backCarry"+["k","j","c","b"][q]+"(N+1)(i+3)="+v.back_next[q],fs[5+q].raw);
}

for(const q of ["m","k","j","c","b"]){
 const w=q==="m"?"N":"(N+1)";
 for(const [tag,idx,next]of [["p","(i+2)","(i+3)"],["n","(i+3)","(i+4)"]]){
  ok("actual-column-constraints-"+tag+q,d.body.includes("have "+tag+"_"+q+" := column_constraints "+q+" "+w+" "+idx+" h"+q+" (by omega)"),"Exact admissible row and interior index.");
  ok("typed-next-carry-"+tag+q,d.body.includes("change "+q+" "+idx+"≤18 ∧ carry "+q+" "+idx+"≤1 ∧ carry "+q+" "+next+"≤1 ∧"),"Explicit typed normalization.");
 }
}
for(const q of ["k","j","c","b"]){
 const to={k:"j",j:"c",c:"b",b:"f"}[q],map={k:"hKJ",j:"hJC",c:"hCB",b:"hBF"}[q];
 ok("same-NG-map-"+q,d.body.includes("rw ["+map+" (i+3) (by omega)] at ng_"+q),map);
 ok("linear-NG-balance-"+q,d.body.includes("change "+to+" (i+3)+10*(carry "+q+" (i+4)+backCarry "+q+" (N+1) (i+3)) ="),to);
}
ok("same-growing-next-map",d.body.includes("rw [hMK (i+3) hRoomNext] at gm"),"No fresh row.");
ok("exact-growing-previous-index",d.body.includes("have hPred : i+3-1=i+2 := by omega")&&d.body.includes("rw [hPred] at gm"),"All predecessor atoms align.");
ok("first-profile-bound-conflict",d.body.includes("have hKLower : 17≤k (i+3) := by omega")&&d.body.includes("change k (i+3)+backCarry m N (i+2)≤14 at hBound"),"The first profile is excluded by17<=Knext<=14.");
ok("second-M-both-phases",d.body.includes("(m (i+3)=5 ∨ m (i+3)=14) ∧")&&d.body.includes("rcases hMChoice with hFive | hFourteen <;> omega"),"Both inherited M5/14 cases are handled.");
ok("third-M-both-phases",d.body.includes("(m (i+3)=9 ∨ m (i+3)=18) ∧")&&d.body.includes("(m (i+3)=9 → m (i+2)=6) ∧")&&d.body.includes("rcases hMChoice with hSix | hFifteen <;> omega"),"Mnext9 requires earlier M6; Mnext18 keeps both histories.");
for(const n of ["carry_bounded","column_equation","back_column_equation","next_column_no_overflow","next_column_overflow_interior"])ok("Foundation-public-"+n,new RegExp("(?:theorem|def) "+n+"\\b").test(B.foundation.raw),n);
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,bounds:B.bounds,foundation:B.foundation}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-settings",O.source.raw.includes(B.settings)&&O.audit.raw.includes(B.settings),pin(B.settings));
ok("no-placeholders",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No new axiom, unsupported bare tactic or native evaluation.");
const data=adjacent(I);
ok("new-adjacent-domain",data.counts.assignments===7296,"3 profiles ×2 Mprev ×2 lowerMprev ×19 Mnext ×2 reflectedMfollowing ×16 following K/J/C/B bits.");
ok("first-profile-no-compatible-row",data.counts.by_profile[0]===0,data.counts);
ok("both-surviving-classes",data.counts.by_profile[1]>0&&data.counts.by_profile[2]>0,data.counts);
for(let z=1;z<=2;z++){
 const rs=data.rows.filter(r=>r.profile===z);
 for(const mp of I.profiles[z].m_previous)ok("retained-Mprev-"+z+"-"+mp,rs.some(r=>r.mp===mp),mp);
 ok("both-following-M-phases-"+z,[...new Set(rs.map(r=>r.mn))].sort((a,b)=>a-b).join(",")===(z===1?"5,14":"9,18"),[...new Set(rs.map(r=>r.mn))]);
 ok("retained-F13to16-"+z,[...new Set(rs.map(r=>r.f))].sort((a,b)=>a-b).join(",")==="13,14,15,16",[...new Set(rs.map(r=>r.f))]);
}
ok("NG-only-first-demands17",data.first_profile_ng_only.every(r=>r.k>=17)&&data.first_profile_ng_only.length>0,data.first_profile_ng_only);
ok("existing-growth-bound-separate",data.growth_only_for_first_profile.every(r=>r.k+r.mbp<=14),"This computational check corroborates the independently supplied full10 theorem; it does not replace its proof.");
ok("narrow14-15-retained",data.counts.narrow14or15>0,"Conditional carry complements are verified only when Fnext14/15 holds.");

for(const text of [
"Author source/API and supplemental adjacent arithmetic checks only; source remains uncompiled.",
"The exact31 original generic callers and whole previous conclusion are retained, with onlyi+3<N added for the new generic next-column room.",
"F(i+2)=9 and the13..16 following interval are conclusion-side; no actual caller, future-palindrome or selected-frame assumption is promoted.",
"The inherited full31 result supplies exactly three current K/J/C/B profiles, both M phases and the correlated next reflected bits.",
"The first profile requires Knext>=17 through four actual nongrowing maps; the existing full10 growing bound gives Knext<=14.",
"The two surviving profiles use actual admissible low/reflected column constraints and the SAME growing M/K map at the next index.",
"Kcurrent10 gives K/J/C/Bnext10/1/3/(6 or7), Mnext5/14, lower-next1001, lower-following1000 and reflected-following K/J0/1.",
"Kcurrent11 gives K/J/C/Bnext15/11/(2 or3)/(6 or7), Mnext9/18, and Mnext9 requires the smaller prior M6 phase.",
"The latter next lower frame1011 and following1100 are retained; reflected Kfollowing0 and Jfollowing+Cfollowing1 remain correlated.",
"Both families retain their exact Fnext affine reflected-carry formula and the conditional carry complement when Fnext14/15.",
"All arithmetic indices are typed as i+2/i+3/i+4; the predecessor subtraction is normalized explicitly.",
"Four private helper declarations are literal copies from the source-reviewed parent; the public growing cap is reused without another proof.",
"The new7296-assignment check covers only this new adjacent necessary frame and does not establish a finite symmetric history or actual196 occurrence.",
"No old382 projection table, graph, producer, scalar census or supplier proof was replayed.",
"The future actual24 attachment must derive the new room internally; current canonical14<=W and U=N+1 suffice at i9.",
"No host, native/original-provider, ref action or new admission occurred."
])findings.push({text});
return{schema:"p196-high17-nine-twelfth-matched-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,bounds:B.bounds.pin,adjacent_data:data,native:0};
}
