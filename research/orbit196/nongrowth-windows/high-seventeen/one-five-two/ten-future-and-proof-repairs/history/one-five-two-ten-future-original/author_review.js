function reviewOneFiveTwoTenFuture(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
 const checks=[],findings=[],ck=(name,ok,detail)=>{if(!ok)throw Error(name+" "+JSON.stringify(detail));checks.push({name,pass:true,...(detail?{detail}: {})});};
 for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" complete identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 const s=input.files.source.raw,a=input.files.audit.raw,mod=input.module;
 for(const[n,arity]of[["three_growing_ten_small_profiles",21],["reflected_fifteen_small_guard_impossible",27],["two_nongrowing_zero_zero_one_bound",15]]){
  const z=U.signature(s,n);ck(n+" full arity",z.names.length===arity);
  ck(n+" full imported audit",a.includes("example"+z.binderText+" : "+z.returnType+" := by\n  exact "+mod+"."+n+" "+z.names.join(" ")));
  ck(n+" full source query",s.includes("#print axioms "+n));ck(n+" full audit query",a.includes("#print axioms "+mod+"."+n));
 }
 ck("Foundation-only",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
 for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints"])ck("literal existing primitive "+n,U.decl(s,n)===U.decl(input.files.parent.raw,n));
 const narrow=U.signature(s,"narrow_ten_output");ck("small scalar full14",narrow.names.length===14);
 const props=narrow.groups.filter(g=>g.includes(" : ")&&!g.includes(": Nat"));ck("nonempty scalar proposition list",props.length===9);ck("warning-safe scalar labels",props.every(g=>g.trim().startsWith("(_")));
 const g=U.signature(s,"three_growing_ten_small_profiles"),f=U.signature(s,"reflected_fifteen_small_guard_impossible"),z=U.signature(s,"two_nongrowing_zero_zero_one_bound");
 ck("growing previous10/3/10",g.binderText.includes("f (i-1)=10 ∧ a (i-1)=3 ∧ e (i-1)=10"));
 ck("growing low101",g.binderText.includes("carry f i=1 ∧ carry a i=0 ∧ carry e i=1"));
 ck("growing previousback101",g.binderText.includes("backCarry f N (i-1)=1 ∧ backCarry a (N+1) (i-1)=0 ∧\n      backCarry e (N+2) (i-1)=1"));
 ck("growing only original Fupper11",g.binderText.includes("hF : f i≤11")&&!g.binderText.includes("hD :"));
 ck("conditional D2..4 is conclusion-side",g.returnType.includes("2≤d i ∧ d i≤4 →"));
 ck("common nextA lowzero",g.returnType.includes("carry a (i+1)=0"));
 ck("all four F6/7/8/9 rows retained",[6,7,8,9].every(v=>g.returnType.includes("f i="+v+" ∧")));
 ck("fifteen exact Qprevious",f.binderText.includes("hQPrev : q (i-1)=15")&&f.binderText.includes("hQBackPrev : backCarry q N (i-1)=1"));
 ck("fifteen retains BOTH residue guards",f.binderText.includes("hResidue : s i%5≠2 ∧ s i%5≠3"));
 ck("fifteen literal False conclusion",f.returnType==="False");
 ck("closed residue arithmetic checked by kernel decide",s.includes("hResidue.1 (by rw [hSeven]; decide)")&&s.includes("hResidue.2 (by rw [hEight]; decide)"));
 ck("twoNG exact low01",z.binderText.includes("carry d i=0 ∧ carry u i=1"));
 ck("twoNG exact currentbacks001",z.binderText.includes("backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1"));
 ck("twoNG needs no Q or residue guard",!z.binderText.includes("%")&&!z.binderText.includes("q "));ck("twoNG exact conclusion",T.compact(z.returnType)===T.compact("2≤d i ∧ d i≤4"));
 const scalar=[];
 for(let x=0;x<=17;x++)for(let bn=0;bn<=1;bn++){const n=Math.floor((x+1)/10),b=Math.floor((x+bn)/10),y=x+1+b-10*n;ck("scalar "+x+"/"+bn,y<=9&&y>=0);scalar.push({x,y,n,b,bn});}
 function growing(x,prev,low,prevBack,nextBack){if(x<0||x>18)return null;const n=Math.floor((x+low)/10),b=Math.floor((x+nextBack)/10),y=x+prev+low+b-10*(n+prevBack);if(n>1||b>1||y<0)return null;return{x,y,next_low:n,back:b,next_back:nextBack};}
 const growingRows=[],conditional=[];
 for(let f0=0;f0<=11;f0++)for(let mask=0;mask<8;mask++){
  const bits=[0,1,2].map(i=>(mask>>i)&1),F=growing(f0,10,1,1,bits[0]);if(!F)continue;
  const A=growing(F.y,3,0,0,bits[1]);if(!A)continue;
  const E=growing(A.y,10,1,1,bits[2]);if(!E)continue;
  const row={f:f0,a:F.y,e:A.y,d:E.y,F,A,E};
  ck("growing common "+[f0,mask].join(","),row.a<=9&&row.e<=13&&row.d<=9&&A.next_low===0);growingRows.push(row);
  if(row.d>=2&&row.d<=4){const matches=(row.f===6&&row.a===7&&row.e===10&&row.d===2&&F.next_low===0&&E.next_low===1&&E.back===1)||(row.f===7&&row.a===8&&row.e===11&&row.d===3&&F.next_low===0&&E.next_low===1&&E.back===1)||(row.f===8&&row.a===9&&row.e===12&&row.d===4&&F.next_low===0&&E.next_low===1&&E.back===1)||(row.f===9&&row.a===0&&row.e===3&&row.d===4&&F.next_low===1&&E.next_low===0&&E.back===0);ck("growing conditional "+[f0,mask].join(","),F.back===0&&A.back===0&&matches,row);conditional.push(row);}
 }
 ck("all96 growing tuples retained",growingRows.length===96);
 ck("all four conditional F values witnessed",Array.from(new Set(conditional.map(r=>r.f))).sort((a,b)=>a-b).join(",")==="6,7,8,9");
 function ng(x,low,back,nextBack){if(x<0||x>18||Math.floor((x+nextBack)/10)!==back)return null;const n=Math.floor((x+low)/10),y=2*x+low+nextBack-10*(n+back);if(y<0)return null;return{x,y,next_low:n,next_back:nextBack};}
 const fifteen=[];
 for(let d=0;d<=9;d++)for(let mask=0;mask<16;mask++){const bits=[0,1,2,3].map(i=>(mask>>i)&1),D=ng(d,0,1,bits[0]);if(!D)continue;const U0=ng(D.y,1,1,bits[1]);if(!U0)continue;const R=ng(U0.y,1,0,bits[2]);if(!R)continue;const Q=growing(R.y,15,1,1,bits[3]);if(!Q)continue;const row={d,u:D.y,r:U0.y,q:R.y,s:Q.y,bits,D,U:U0,R,Q};ck("fifteen exact forced row "+mask,d===9&&D.y===9&&U0.y===0&&[1,2].includes(R.y)&&[7,8].includes(Q.y));ck("fifteen violates attached residues "+mask,Q.y%5===2||Q.y%5===3);fifteen.push(row);}
 ck("four complete preguard fifteen tuples",fifteen.length===4);
 const two=[];
 for(let d=0;d<=18;d++)for(let mask=0;mask<8;mask++){const bits=[0,1,2].map(i=>(mask>>i)&1),D=ng(d,0,0,bits[0]);if(!D)continue;const U0=ng(D.y,1,0,bits[1]);if(!U0||U0.y>18||Math.floor((U0.y+bits[2])/10)!==1)continue;ck("twoNG Dbound "+d+"/"+mask,2<=d&&d<=4);two.push({d,u:D.y,r:U0.y,bits,D,U:U0});}
 ck("twoNG three Dvalues complete",Array.from(new Set(two.map(r=>r.d))).sort((a,b)=>a-b).join(",")==="2,3,4");
 findings.push("Growing full21 gives A<=9,E<=13,D<=9; if supplied SAME D lies2..4, four exact F6/7/8/9 profiles remain.");
 findings.push("The actual F15ten row supplies previous10/3/10, current lows101 and previous reflected101 at index16.");
 findings.push("Future full27 keeps BOTH residue guards: D<=9 and reflected110 force D9/U9/R0/Q1or2/S7or8, so the guarded Qprevious15 mode is impossible.");
 findings.push("The remaining Qprevious10 mode only needs the twoNG full15 bound; D2..4 follows from low01/currentbacks001 without any residue-two exclusion.");
 findings.push("Residue two is NOT excluded merely from S current-low0. The complete DoubleLowGuard uses the NEXT reflected carry; no such unsupported premise is used in full15 or full21.");
 findings.push("Every following reflected bit is retained in the exact local scalar domains; there is no rejected198 shortcut.");
 findings.push("Three complete full21/27/15 imported audits preserve all caller functions, widths and maps.");
 findings.push("The new finite local checks do not replay previous multi-column producers or accepted proofs.");
 findings.push("This is source/arithmetic evidence only. Native compilation and original24 attachment remain separate obligations.");
 return JSON.stringify({schema:"p196-root370-one-five-two-ten-future-author-v1",status:"SOURCE_ONLY_UNCOMPILED",source:input.files.source.pin,audit:input.files.audit.pin,checks:checks.length,findings:findings.length,details:checks,observations:findings,arities:[21,27,15],scalar_rows:scalar,growing_rows:growingRows,conditional_rows:conditional,fifteen_preguard_rows:fifteen,twoNG_rows:two,native:0,old_producer_replays:0,P196:"UNDECIDED"},null,2)+"\n";
}
