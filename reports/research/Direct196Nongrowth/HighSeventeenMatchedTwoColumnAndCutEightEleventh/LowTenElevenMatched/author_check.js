function review(I){
const B=I.build,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,prop,spine,compact,trimComments};")(),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[],findings=[];function ck(n,v){if(!v)throw Error("CHECK_FAILED "+n);checks.push({name:n,pass:true});}function eq(n,a,b){ck(n,a===b);}function same(n,a,b){eq(n,P.compact(a),P.compact(b));}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
for(const[k,v]of Object.entries(I.outputs))for(const f of ["bytes","sha256","git_blob"])eq(k+" "+f,pin(v.raw)[f],v.pin[f]);
for(const[k,v]of Object.entries({...B.sources,...B.data,draft:B.draft}))for(const f of ["bytes","sha256","git_blob"])eq(k+" "+f,pin(v.raw)[f],v.pin[f]);
const s=I.outputs.source.raw,a=I.outputs.audit.raw,d=P.decl(s,"theorem "+B.endpoint),old=P.decl(B.draft.raw,"theorem "+B.endpoint),ad=P.decl(a,"example"),dom=P.decl(B.sources.domain_comparison.raw,"theorem high_seventeen_zero_following_profiles");
eq("full28",d.names.length,28);eq("draft header",d.header,old.header);eq("draft proof",d.body,old.body);eq("domain input",d.domain,B.domain.trim());eq("result input",d.result,B.result.trim());eq("proof input",d.body,B.proof.trim());
same("literal full audit","∀ "+d.domain+", "+d.result,ad.result);ck("audit all28 arguments",ad.body.includes("exact "+B.module+"."+B.endpoint+" "+d.names.join(" ")));
const changed=new Set(["hBack","hExit","hTenEleven"]),orig=new Map(dom.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const g of d.groups)for(const n of g.names)if(!changed.has(n))same("retained physical caller "+n,g.type,orig.get(n));
for(const n of B.helper_names)eq("literal private "+n,block(s,"private theorem "+n),block(B.sources.donor.raw,"private theorem "+n));
eq("helpers5",B.helper_names.length,5);eq("public1",(s.match(/^theorem /gm)||[]).length,1);eq("helper bundle",B.helpers.trim(),B.helper_names.map(n=>block(B.sources.donor.raw,"private theorem "+n)).join("\n\n"));
ck("public cap import",s.includes("import P196.Direct196Nongrowth.OlderHighAdjacentBounds"));ck("public cap call",d.body.includes("growing_next_bound_of_matched_previous\n      m k N 8 (k 8-3) hm hMGrow (hMK 9 (by omega)) (by omega) (by omega)"));
ck("matched call",d.body.includes("m k N 7 3 (k 8-3) hm hMGrow (hMK 8 (by omega))"));
for(const[q,ng,adm]of [["k","hKNG","hk"],["j","hJNG","hj"],["c","hCNG","hc"],["b","hBNG","hb"]])for(const i of [8,9]){ck("NG balance "+q+i,d.body.includes("nongrowing_balance "+q+" (N+1) "+i+" "+adm+" (by omega) "+ng));ck("back normalization "+q+i,d.body.includes("backCarry "+q+" (N+1) "+i+"=("+q+" "+i+"+backCarry "+q+" (N+1) "+(i+1)+")/10"));ck("low normalization "+q+i,d.body.includes("carry "+q+" "+(i+1)+"=("+q+" "+i+"+carry "+q+" "+i+")/10"));}
const nf=P.spine(P.prop(d.result));eq("full result fields9",nf.length,9);
for(const x of ["have hKRange : 4≤k 8 ∧ k 8≤7","have hK9Upper : k 9≤14","have hKLower : k 8≤k 9+4","have hSeven : k 8=7","have hF9Cases : f 9=17 ∨ f 9=18","have hM9Cases : m 9=0 ∨ m 9=9"])ck("proof retains "+x,d.body.includes(x));
const data=JSON.parse(B.data.corrected_report.raw),oldData=JSON.parse(B.data.original_report.raw);
eq("saved DATA status",data.status,"PASS_NECESSARY_LOCAL_CHECK");eq("eighth304",data.eighth_count,304);eq("adjacent4948",data.adjacent_count,4948);eq("profiles26",data.profiles.length,26);eq("count sum",data.profiles.reduce((a,v)=>a+v.count,0),4948);eq("new counterexamples0",data.counterexamples.length,0);eq("false conjecture20 preserved",oldData.counterexamples.length,20);
function row(v){return v.q>=0&&v.q<=18&&[v.lo,v.b,v.bn,v.ln].every(x=>x===0||x===1)&&v.b===Math.floor((v.q+v.bn)/10)&&v.ln===Math.floor((v.q+v.lo)/10)&&v.out===(v.q+v.lo)%10+(v.q+v.bn)%10;}
function math(v){
const e=v.e,h=(e.m7-3)/9,K=e.K8.q,J=e.J8.q,C=e.C8.q,B8=e.B8.q,F=e.f8,k=v.K9.q,j=v.J9.q,c=v.C9.q,b=v.B9.q,F9=v.f9;
const boundary=K===7&&J===14&&C===9&&B8===18&&F===18&&k===4&&j===9&&c===9&&b===18&&[17,18].includes(F9)&&[4,13].includes(e.m8)&&[0,9].includes(v.m9);
const ten=(K===4&&J===9&&C===0&&B8===0&&F===1&&k===9&&j===9&&c===0&&b<=1&&F9<=3)||(K===5&&F>=6&&F<=17);
const eleven=(K===6&&F>=2&&F<=13)||boundary;
const double=e.K8.bn!==1||e.J8.bn!==1||(k===9&&j===9&&c===0&&b<=1&&v.C9.b===0&&v.B9.b===0&&((e.f7===10&&K===4&&J===9&&C===0&&B8===0&&F===1&&F9<=3)||(e.f7===10&&K===5&&J===11&&C===4&&B8===8&&F===17&&F9<=3)||(e.f7===11&&K===6&&J===13&&C===8&&B8===16&&F===13&&F9<=4)));
return K>=4&&K<=7&&e.m8===K-3+9*e.bm8&&e.lm9===e.bm8&&k<=14&&K<=k+4&&(e.f7===10?ten:eleven)&&double;
}
const samples=[...data.profiles.map(x=>x.one),...data.both_reflected_ninth.map(x=>x.one),...oldData.counterexamples.map(x=>x.v)],unique=[...new Map(samples.map(v=>[JSON.stringify(v),v])).values()];
for(let i=0;i<unique.length;i++){const v=unique[i],e=v.e,h=(e.m7-3)/9;
ck("saved actual NG balances "+i,[e.K8,e.J8,e.C8,e.B8,v.K9,v.J9,v.C9,v.B9].every(row));
ck("saved growing balances "+i,[0,1].includes(h)&&e.bm8===Math.floor((e.m8+e.bm9)/10)&&e.lm9===Math.floor((e.m8+h)/10)&&e.K8.q===(e.m8+h)%10+(e.m7+e.bm8)%10&&e.bm9===Math.floor((v.m9+v.bm10)/10)&&v.K9.q===(v.m9+e.lm9)%10+(e.m8+e.bm9)%10);
ck("complete declared result saved witness "+i,math(v));}
const types=new Map(d.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
same("K/J reflected01",types.get("hBack"),"backCarry k (N+1) 8=0 ∧ backCarry j (N+1) 8=1");
same("exact seventh exit",types.get("hExit"),"f 7=10+2*backCarry c (N+1) 8+backCarry b (N+1) 8");same("both10/11 retained",types.get("hTenEleven"),"f 7=10 ∨ f 7=11");
const base=["4≤k 8","k 8≤7","m 8=k 8-3+9*backCarry m N 8","carry m 9=backCarry m N 8","k 9≤14","k 8≤k 9+4"];for(let i=0;i<6;i++)same("public base field"+i,nf[i].raw,base[i]);
same("ten conclusion guard",nf[6].left.raw,"f 7=10");same("eleven conclusion guard",nf[7].left.raw,"f 7=11");
const corner=P.spine(nf[7].right.right),cornerExpected=["k 8=7","j 8=14","c 8=9","b 8=18","f 8=18","k 9=4","j 9=9","c 9=9","b 9=18","f 9=17 ∨ f 9=18","m 8=4 ∨ m 8=13","m 9=0 ∨ m 9=9"];eq("corner fields12",corner.length,12);for(let i=0;i<12;i++)same("retained corner"+i,corner[i].raw,cornerExpected[i]);
same("first conditional back9",nf[8].left.raw,"backCarry k (N+1) 9=1");same("second conditional back9",nf[8].right.left.raw,"backCarry j (N+1) 9=1");
const meta=JSON.parse(I.outputs.metadata.raw);eq("metadata full28",meta.endpoints[0].arity,28);eq("metadata full type",meta.endpoints[0].complete_type,"∀ "+d.domain+", "+d.result);eq("metadata full audit",meta.endpoints[0].expanded_audit_type,ad.result);
for(const b of [/\bsorry\b/,/\badmit\b/,/\baxiom\s+/,/\bnative_decide\b/,/\bby_contra\b/,/set_option\s+maxHeartbeats\s+0/])ck("no shortcut "+b,!b.test(P.trimComments(s)));
for(const k of ["builder","buildInput"])ck("genuine "+k+" before checks",I.receipts[k].created&&I.receipts[k].whole_readback);
eq("native0",meta.native,0);eq("source-only",meta.status,"SOURCE_ONLY_UNCOMPILED");
findings.push("Full28 physical domain preserves five SAME maps and actual carry ports.","The explicit branch remains F7=10 or11, not an actual occurrence claim.","Five private helpers are byte-identical reviewed copies; no duplicate proof credit.","Column8/9 arithmetic uses actual carry/reflect recurrences with explicit numeral normalization.","The public matched-next bound and actual column9 identity give both K9 upper and lower controls.","F7=10 yields the small exact row or F8 in6..17.","F7=11 yields F8 in2..13 or the retained exact18 boundary.","The18 boundary retains F9=17/18 and M8=4/13,M9=0/9.","Both back9 bits remain conclusion-side, retaining three exact eighth profiles.","All20 counterexamples to the earlier false K8=6 conjecture are preserved.","The saved report contains304 eighth states and4948 adjacent states; no producer rerun was performed.","Only complete saved witness records were evaluated against every declared result field.","All six future Q7/S7 pairs remain after the recorded necessary-set intersection.","The draft/current proof and full type are identical; only packaging-comment text changed.","All code and complete inputs were genuinely saved before author execution.","No compiler, native, actual24 mutation, host, original intake or ref action.");
return{schema:"p196-ten-eleven-low-matched-author-review-v1",status:"PASS_SOURCE_AUTHOR_CHECKS_NATIVE_PENDING",counts:{checks:checks.length,findings:findings.length,saved_unique_witnesses:unique.length},checks,findings,pins:Object.fromEntries(Object.entries(I.outputs).map(([k,v])=>[k,v.pin])),data_reuse:{report:B.data.corrected_report.pin,original_counterexamples:B.data.original_report.pin,producer_rerun:false,actual_realization:false},helper_authority:B.helper_authority,history:I.history,native:0};
}
return review;