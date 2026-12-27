function check(I){
const H=new Function(I.hash_helper+";return{utf8,gitBlob,sha256};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,project};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const B=I.build_input,O=I.outputs,checks=[],findings=[];const eq=(x,y)=>P.compact(x)===P.compact(y);
function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
for(const[n,o]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(z=>pin(o.raw)[z]===o.pin[z]),o.pin);
const decls={};
for(const key of ["future","older"]){
 const x=B[key],d=P.decl(O[key+"_source"].raw,"theorem "+x.endpoint),a=P.decl(O[key+"_audit"].raw,"example");
 decls[key]=d;
 ok(key+"-arity",d.names.length===x.arity,d.names);
 ok(key+"-full-domain",eq(d.domain,x.domain),pin(d.domain));
 ok(key+"-full-conclusion",eq(d.result,x.result),pin(d.result));
 ok(key+"-exact-proof",eq(d.body,x.proof),pin(d.body));
 ok(key+"-literal-audit-domain",eq(a.domain,d.domain),pin(a.domain));
 ok(key+"-literal-audit-conclusion",eq(a.result,d.result),pin(a.result));
 ok(key+"-all-audit-arguments",eq(a.body,"by exact "+x.module+"."+x.endpoint+" "+d.names.join(" ")),d.names);
 ok(key+"-axiom-print",O[key+"_source"].raw.includes("#print axioms "+x.endpoint)&&O[key+"_audit"].raw.includes("#print axioms "+x.module+"."+x.endpoint),"Axiom check remains native pending.");
 ok(key+"-fixed-options",O[key+"_source"].raw.includes(B.settings),pin(B.settings));
 ok(key+"-ordinary-Lean",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O[key+"_source"].raw),"No unproved or unsupported tactic.");
}
for(const key of ["future","older"]){
 const names=key==="future"?["back_bit","growing_balance","column_constraints"]:["back_bit","growing_balance","nongrowing_balance","column_constraints"];
 for(const n of names)ok(key+"-literal-helper-"+n,block(O[key+"_source"].raw,"private theorem "+n)===block(B.helper_donor.raw,"private theorem "+n),pin(block(B.helper_donor.raw,"private theorem "+n)));
}
const parent=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),oa=P.prop(decls.older.result);
ok("older-entire-parent34-retained",eq(oa.left.raw,parent.result),B.parent.source.pin);
ok("older-only-room-added",eq(decls.older.domain,parent.domain+"\n(hRoomLast : i+6<N)"),"Original34 callers are a literal prefix.");
ok("older-exact-addition",eq(oa.right.raw,B.extra),B.extra);
ok("older-original34-call",P.compact(decls.older.body).includes(P.compact(B.parent.endpoint+" m k j c b f N i hm hk hj hc hb hi hRoom hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hMPrev hLow hBack hF hNext hThird hRoomNext hRoomAfter hRoomFar")),parent.names);
const da=P.prop(parent.result).left;let seven=da.right;while(seven.kind==="arrow")seven=seven.right;
const sf=P.spine(seven),row14=P.spine(sf[3].left),rowFour=P.spine(row14[2].right.left);
ok("inherited-seven-family-four-fields",sf.length===4,sf.length);
ok("inherited-M-low-match",eq(sf[0].raw,"carry m (i+5)=backCarry m N (i+4)"),sf[0].raw);
ok("inherited-M-formula",eq(sf[1].raw,"m (i+4)+5=k (i+4)+9*backCarry m N (i+4)"),sf[1].raw);
ok("inherited-fourteen-low-frame",eq(row14[1].raw,"carry k (i+5)=0 ∧ carry j (i+5)=1 ∧ carry c (i+5)=0 ∧ carry b (i+5)=1"),row14[1].raw);
const expectedFour=["k (i+4)=6","j (i+4)=13","c (i+4)=6","b (i+4)=12","f (i+4)=4","backCarry k (N+1) (i+5)=0","backCarry j (N+1) (i+5)=0","backCarry c (N+1) (i+5)=0","backCarry b (N+1) (i+5)=0"];
ok("inherited-F13four-row-count",rowFour.length===9,rowFour.length);
for(let n=0;n<9;n++)ok("inherited-F13four-row-"+n,eq(rowFour[n].raw,expectedFour[n]),rowFour[n].raw);
ok("whole-fourteen-selector",decls.older.body.includes("hOld.1.1.2 hNine (Or.inl hFourteen) hFuture")&&decls.older.body.includes("hOld.1.2 hNine (Or.inl hFourteen) hFourteenFuture hFifteenFuture hKTen"),"No additional K11 premise.");
ok("correct-wrapped-M-match",decls.older.body.includes("m (i+4)=1+9*backCarry m N (i+4)"),"M13one/ten is retained before deriving the ten arm.");
ok("no-false-positive-K-premise",!decls.older.domain.includes("1≤k")&&!decls.older.domain.includes("0<k"),"The allowed K14zero wrap is preserved.");
const rd=P.decl(B.zero_ray.raw,"theorem growing_matched_nine_zero_ray_impossible");
ok("zero-ray-full14",rd.names.length===14,rd.names);
const rt=Object.fromEntries(rd.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const[n,t]of Object.entries({hMK:"∀ r, r<N+1 → nextColumns m N r=k r",hLow:"carry m i=1",hMBack:"backCarry m N i=0",hKBack:"backCarry k (N+1) i=0"}))ok("zero-ray-exact-"+n,eq(rt[n],t),rt[n]);
const extension=block(O.older_source.raw,"private theorem interior_growing_map_extends");
ok("boundary-extension-uses-public-admissibility",extension.includes("NormalizationBridge.admissible_next m N hm")&&extension.includes("[nextWidth,if_neg hNonzero]"),"Exact growing widthN+1.");
ok("boundary-extension-same-interior",extension.includes("exact hMK r hInside"),"No interior map replacement.");
ok("boundary-extension-only-last-column",extension.includes("have hEqual : r=N := by omega")&&extension.includes("hNext.2.2.2.1 0")&&extension.includes("hk.2.2.2.1 0"),"Only r=N uses symmetry.");
ok("boundary-extension-exact-chain",extension.includes("hNextReflect.symm.trans ((hMK 0 hm.1).trans hKReflect)"),"nextN=next0=k0=kN.");
ok("Foundation-admissibility-public",B.foundation.raw.includes("theorem admissible_next (q : Nat → Nat) (L : Nat) (ha : Admissible L q)"),B.foundation.pin);
ok("zero-ray-all14-arguments",P.compact(decls.older.body).includes(P.compact("GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible m k N (i+6) hm hk hRoomLast hMG hMKFull hBothNine.1 hBothNine.2 (by omega) (by omega) hKBackLast")),rd.names);
ok("strict-ray-room-explicit",decls.older.domain.includes("(hRoomLast : i+6<N)"),"Actual attachment must derive this room.");
ok("no-finite-ray-reproof",!decls.older.body.includes("induction")&&!decls.older.body.includes("hWalk"),"Exact supplier14 reused.");

const futureRows=[];
for(let f=0;f<=18;f++)for(let fbNext=0;fbNext<=1;fbNext++){
 const fb=Math.floor((f+fbNext)/10),fl=Math.floor(f/10),a=f-10*fl+4+fb;
 if(a<0||a>18)continue;
 for(let abNext=0;abNext<=1;abNext++){
  const ab=Math.floor((a+abNext)/10);if(ab!==0)continue;
  const al=Math.floor(a/10),e=a-10*al+9+ab;
  if(e<0||e>18)continue;
  for(let ebNext=0;ebNext<=1;ebNext++){
   const eb=Math.floor((e+ebNext)/10),el=Math.floor((e+1)/10),d=e+1-10*el+3+eb;
   if(d>9)continue;
   futureRows.push({f,a,e,d,fb,fbNext,fl,ab,abNext,al,eb,ebNext,el});
  }
 }
}
ok("new-three-growth-state-nonempty",futureRows.length>0,futureRows.length);
for(let n=0;n<futureRows.length;n++){
 const r=futureRows[n];
 ok("new-three-growth-result-"+n,[0,1,10].includes(r.f)&&[4,5].includes(r.a)&&r.e===r.a+9&&r.d===r.a+4&&r.ab===0&&r.eb===1&&r.al===0&&r.el===1&&r.fl===r.fb,r);
}
ok("three-growth-all-three-arms-preserved",JSON.stringify([...new Set(futureRows.map(r=>r.f))].sort((a,b)=>a-b))==="[0,1,10]",futureRows.length);

const olderRows=[];
for(let h=0;h<=1;h++)for(let m=0;m<=18;m++)for(let mbNext=0;mbNext<=1;mbNext++){
 const mb=Math.floor((m+mbNext)/10),ml=Math.floor((m+h)/10),k=m+h-10*ml+1-h+mb;
 if(k<0||k>18)continue;
 for(let kbNext=0;kbNext<=1;kbNext++){
  if(Math.floor((k+kbNext)/10)!==0)continue;
  const kl=Math.floor(k/10),j=2*k+kbNext-10*kl;
  if(j<0||j>18)continue;
  for(let jbNext=0;jbNext<=1;jbNext++){
   if(Math.floor((j+jbNext)/10)!==0)continue;
   const jl=Math.floor((j+1)/10),c=2*j+1+jbNext-10*jl;
   if(c<0||c>18)continue;
   for(let cbNext=0;cbNext<=1;cbNext++){
    if(Math.floor((c+cbNext)/10)!==0)continue;
    const cl=Math.floor(c/10),b=2*c+cbNext-10*cl;
    if(b<0||b>18)continue;
    for(let bbNext=0;bbNext<=1;bbNext++){
     if(Math.floor((b+bbNext)/10)!==0)continue;
     const bl=Math.floor((b+1)/10),f=2*b+1+bbNext-10*bl;
     olderRows.push({h,previousM:1+9*h,m,mb,mbNext,ml,k,j,c,b,f,kbNext,jbNext,cbNext,bbNext,kl,jl,cl,bl});
    }
   }
  }
 }
}
ok("new-older-window-nonempty",olderRows.length>0,olderRows.length);
for(let n=0;n<olderRows.length;n++){
 const r=olderRows[n];
 ok("new-older-zero-frame-"+n,r.previousM===10&&r.h===1&&r.m===9&&r.mb===0&&r.ml===1&&r.mbNext===0&&r.k===0&&r.f>=5,r);
 if(r.f===10)ok("new-older-ten-inlet-"+n,r.kbNext===0&&r.j===0&&r.c===2&&r.b===4,r);
}
const ten=olderRows.filter(r=>r.f===10);
ok("new-ten-inlet-retained",ten.length>0,ten.length);
const rayRows=[];
for(let m=0;m<=18;m++)for(let mbNext=0;mbNext<=1;mbNext++)for(let kbNext=0;kbNext<=1;kbNext++){
 const mb=Math.floor((m+mbNext)/10),ml=Math.floor((m+1)/10);
 if(mb!==0)continue;
 const k=m+1-10*ml+9;
 if(k<0||k>18||Math.floor((k+kbNext)/10)!==0)continue;
 rayRows.push({m,k,ml,mb,mbNext,kbNext});
}
ok("new-ray-inlet-nonempty",rayRows.length>0,rayRows.length);
for(let n=0;n<rayRows.length;n++)ok("new-ray-exact-state-"+n,rayRows[n].m===9&&rayRows[n].k===9&&rayRows[n].mb===0,rayRows[n]);
ok("new-candidate-arithmetic-intersection",futureRows.filter(r=>r.f>=5).every(r=>r.f===10),"The future and older results jointly excludeF13four once actual room/ports are supplied.");
for(const[n,f]of Object.entries({foundation:B.foundation,donor:B.helper_donor,parent_source:B.parent.source,parent_audit:B.parent.audit,zero_ray:B.zero_ray}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(z=>pin(f.raw)[z]===f.pin[z]),f.pin);
for(const t of [
"Author source and new local linear-balance checks only; no Lean compilation.",
"The future20 and older35 modules have separate explicit universal domains.",
"All public types and imported audits are literal and complete.",
"The older35 retains the entire prior34 source result and all original callers.",
"Only the new i+6<N room is added at generic level; no claim of an added actual24 premise.",
"The exact F13four family retains both M13one/ten before deriving the wrap.",
"The surviving older local wrap is M13ten/M14nine/K14zero, not a positive-K bound.",
"The next ordinary nongrowing balances implyF14≥5; F14ten carries an exact zero-phase ray inlet.",
"The Root zero-ray14 is reused with lowMone and both reflected carrieszero.",
"The previous one-ray with the opposite carry phase is not substituted.",
"The original interior growing map is extended at its last column using public admissibility and reflection.",
"The future20 uses Aprevious9, distinct from the held Root Aprevious8 supplier.",
"All primitive helper declarations are literal donor copies, with no duplicate mathematical credit.",
"The finite records validate only the new displayed scalar omega implications, not whole words or actual196 occurrence.",
"No old census, graph, producer, author suite or supplier induction was replayed.",
"Both modules require their exact actual ports and room before an actual24 exclusion can be attached.",
"The Root zero-ray remains source-only at this binding; no native admission is inferred.",
"No host/native/original-provider/controller/ref action occurred."
])findings.push({text:t});
return{schema:"p196-high17-nine-four-next-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,data:{future_rows:futureRows,older_rows:olderRows,ray_inlets:rayRows},sources:{future:O.future_source.pin,older:O.older_source.pin},audits:{future:O.future_audit.pin,older:O.older_audit.pin},native:0};
}