"use strict";
function review(I){
 const B=I.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact,trimComments,topAt};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 for(const[k,x]of Object.entries(B.dependencies))check("dependency-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(I.files))check("artifact-"+k,same(pin(x.raw),x.pin),x.pin);
 check("saved-before-build",I.custody.builder.whole_readback&&I.custody.builder.saved_before_execution&&I.custody.input.whole_readback&&I.custody.input.saved_before_execution,I.custody);
 check("two-builds-exact",I.two_builds_exact===true,"all four complete outputs");
 const src=I.files.source.raw,audit=I.files.audit.raw,meta=JSON.parse(I.files.endpoints.raw);
 check("Foundation-only",same(src.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]),B.imports);
 for(const[n,s]of Object.entries(B.helpers))check("literal-helper-"+n,block(src,"private theorem "+n)===s&&s===block(B.dependencies.prior_zero.raw,"private theorem "+n),pin(s));
 const d=P.decl(src,"theorem matched_two_four_nongrowth_zero"),e=meta.endpoints[0];
 check("whole-header",d.header===B.header,d.header);
 check("full9-domain",same(d.names,["m","N","hm","hN","hGrow","hPhase","hMatch","hClocks","hPorts"]),d.names);
 check("whole-audit",audit.includes("example : ∀ "+d.domain+", "+d.result+" := @"+e.name),pin(e.complete_type));
 check("metadata-type",e.complete_type==="∀ "+d.domain+", "+d.result,e.complete_type);
 for(const s of ["let k := nextColumns m N","let j := nextColumns k L","let c := nextColumns j L","let b := nextColumns c L","let f := nextColumns b L"])
  check("actual-chain-"+s,d.result.includes(s)&&d.body.includes(s),s);
 for(const [x,X,lo,ba,y]of [["k","K",0,1,"j"],["j","J",1,0,"c"],["c","C",0,1,"b"],["b","B",1,1,"f"]]){
  check("actual-ports-"+X,B.header.includes("carry "+x+" 8="+lo)&&B.header.includes("backCarry "+x+" L 8="+ba),{low:lo,back:ba});
  check("actual-NG-"+X,B.header.includes("carry "+x+" L=0"),x);
  check("derived-admissibility-"+X,d.body.includes("have h"+X+" : Admissible L "+x),x);
  check("actual-low9-"+X,d.body.includes("change ("+x+" 8+carry "+x+" 8)/10"),x);
  check("actual-back8-"+X,d.body.includes("change backCarry "+x+" L 8=("+x+" 8+backCarry "+x+" L 9)/10"),x);
  check("actual-emission-"+X,d.body.includes("change "+y+" 8+10*(carry "+x+" 9+backCarry "+x+" L 8)="),x+" -> "+y);
  check("actual-bit9-"+X,d.body.includes("have hBit"+X+" := back_bit "+x+" L 9 h"+X),x);
 }
 for(const s of ["hm.2.2.1 8","carry_bounded m N hm.2.2.1 8","carry m 9=(m 8+carry m 8)/10","backCarry m N 8=(m 8+backCarry m N 9)/10","rw [hPhase,hMatch] at heM","have hKUpper : k 8≤12","have hExceptional : k 8=12","hNine | hTen | hEleven | hTwelve"])
  check("growing-proof-"+s,d.body.includes(s),s);
 const grow=[],joined=[];
 for(let m=0;m<=18;m++)for(let h=0;h<=1;h++)for(let eta=0;eta<=1;eta++){
  const cm=Math.floor((m+h)/10),bm=Math.floor((m+eta)/10),k=m+2+bm-10*cm,g={m,h,eta,cm,bm,k};
  check("growing-bound-"+m+"-"+h+"-"+eta,k>=0&&k<=12,g);
  if(k===12)check("growing-exception-"+m+"-"+h+"-"+eta,m===9&&h===0&&bm===1&&cm===0,g);
  grow.push(g);
  for(let ak=0;ak<=1;ak++)for(let aj=0;aj<=1;aj++)for(let ac=0;ac<=1;ac++)for(let ab=0;ab<=1;ab++){
   if(Math.floor((k+ak)/10)!==1)continue;
   const lk=Math.floor(k/10),j=2*k+ak-10*(lk+1);
   if(j<0||Math.floor((j+aj)/10)!==0)continue;
   const lj=Math.floor((j+1)/10),c=2*j+1+aj-10*lj;
   if(c<0||Math.floor((c+ac)/10)!==1)continue;
   const lc=Math.floor(c/10),b=2*c+ac-10*(lc+1);
   if(b<0||Math.floor((b+ab)/10)!==1)continue;
   const lb=Math.floor((b+1)/10),f=2*b+1+ab-10*(lb+1);
   if(f<0)continue;
   const row={...g,j,c,b,f,low9:[lk,lj,lc,lb],back9:[ak,aj,ac,ab]};
   check("joined-row-"+joined.length,((k===9&&j===9)||(k===12&&j===4))&&c===9&&b===9&&f===0,row);
   joined.push(row);
  }
 }
 check("all-growing-choices",grow.length===76,"19 coefficients x 2 actual low bits x 2 actual next-back bits");
 check("positive-joint-rows",joined.length===9,joined.length);
 check("both-K-rows-retained",same([...new Set(joined.map(x=>x.k))].sort((a,b)=>a-b),[9,12]),joined.map(x=>[x.k,x.j,x.c,x.b,x.f]));
 check("K12-boundary",joined.filter(x=>x.k===12).every(x=>x.m===9&&x.h===0&&x.bm===1&&x.cm===0),"actual opposite-nine boundary");
 check("complete-result-constructor",d.body.includes("⟨hRows.1,hRows.2.1,hRows.2.2.1,hRows.2.2.2,hExceptional⟩"),"all five fields");
 for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
  check("options-"+s,src.includes("set_option "+s)&&audit.includes("set_option "+s),s);
 check("all-axiom-prints",src.includes("#print axioms matched_two_four_nongrowth_zero")&&audit.includes("#print axioms "+e.name),"full1");
 const clean=P.trimComments(src);
 check("source-balanced",P.topAt(clean,"\u0000")===-1,"complete source");
 check("audit-balanced",P.topAt(P.trimComments(audit),"\u0000")===-1,"complete audit");
 check("no-unproved-shortcuts",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|#eval|by_contra|simp_all)/.test(clean),"ordinary Lean proof");
 check("only-one-public-endpoint",(src.match(/^theorem /gm)||[]).length===1&&meta.full_endpoints===1,"full9");
 check("source-only",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native_stages===0,"native0");
 const findings=[
 "Full9 keeps the actual M row, width, admissibility, growth and matched previous base2.",
 "K/J/C/B/F are literal successive nextColumns rows with four explicit nongrowth clocks.",
 "The complete low0101/back1011 actual ports are retained.",
 "The growing balance gives K8<=12 for every bounded actual carry combination.",
 "The K8=12 equality retains M8=9/low0/back1/nextlow0.",
 "Four actual nongrowing balances force both correlated rows and F8=0.",
 "All future admissibility used by reflected recurrence is derived from actual widths and clocks.",
 "Arithmetic checks concern one analytic point, without a graph or whole-word search.",
 "Positive local rows are retained without a symmetric realization or actual196 occurrence claim.",
 "The full9 imported audit is complete and literal.",
 "Four primitive helpers are literal reviewed-prior-zero copies.",
 "No future palindrome or later tail is assumed; independent and native review remain pending."];
 return{schema:"p196-matched-two-next-zero-author-review-v1",verdict:"AUTHOR_DATA_PASS",checks:checks.length,findings_count:findings.length,
 source:I.files.source.pin,audit:I.files.audit.pin,full_arguments:9,rows:checks,findings,growing_states:grow,joint_states:joined,
 complete_type:e.complete_type,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}
