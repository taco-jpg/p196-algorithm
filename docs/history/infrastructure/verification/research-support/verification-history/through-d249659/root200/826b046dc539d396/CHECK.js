function checkWidthSeventeenWitnessSource(source) {
 const checks=[];const test=(name,pass)=>checks.push({name,pass:!!pass});
 const S=[10,6,1,7,2,9,11,7,8,7,11,9,2,7,1,6,10];
 const d=Array(17).fill(0);
 for(let i=0;i<8;i++){d[i]=Math.min(9,S[i]);d[16-i]=S[i]-d[i];}
 d[8]=S[8]/2;
 const value=a=>a.reduce((v,x,i)=>v+BigInt(x)*10n**BigInt(i),0n);
 const digits=n=>n.toString().split("").reverse().map(Number);
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const row=n=>{const a=digits(n);return a.map((x,i)=>x+a[a.length-1-i]);};
 const n=value(d),nr=n+rev(n),np=nr+rev(nr),nc=np+rev(np);
 const R=row(nr),P=row(np),C=row(nc);
 const carry=(q,k)=>Number(value(q.slice(0,k))/10n**BigInt(k));
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 test("literal source word",source.includes("([10,6,1,7,2,9,11,7,8,7,11,9,2,7,1,6,10] : List Nat).getD i 0"));
 test("literal source realized by canonical digits",equal(row(n),S)&&d.every(x=>0<=x&&x<=9)&&d[16]>0);
 test("original row definitions",source.includes("def witnessR : Nat → Nat := nextColumns witnessS 17")&&source.includes("def witnessP : Nat → Nat := nextColumns witnessR 18")&&source.includes("def witnessCurrent : Nat → Nat := nextColumns witnessP 18"));
 test("public theorem count2",(source.match(/^theorem /gm)||[]).length===2);
 test("original foundation only",equal(source.match(/^import .+$/gm),["import Lean","import P196.Foundations.LychrelDigitSums"]));
 test("no axiom or placeholder or native_decide",!(/\b(sorry|admit|axiom|native_decide)\b/.test(source)));
 test("reuse admissible_next three times",(source.match(/using admissible_next /g)||[]).length===3);
 test("public widths17to18to18to18",digits(n).length===17&&digits(nr).length===18&&digits(np).length===18&&digits(nc).length===18);
 test("integer arithmetic first row head",equal(R.slice(0,7),[1,7,7,8,9,12,1]));
 test("integer arithmetic second row head",equal(P.slice(0,7),[2,14,14,17,9,4,4]));
 test("integer arithmetic third row head",equal(C.slice(0,7),[5,9,10,15,9,9,9]));
 test("modes1/0/0",equal([carry(S,17),carry(R,18),carry(P,18)],[1,0,0]));
 test("S source carry6/11",equal([carry(S,6),carry(S,11)],[0,1]));
 test("R lower/reflected6/7 carries",equal([carry(R,6),carry(R,12),carry(R,11)],[1,0,1]));
 test("P lower/reflected6/7 carries",equal([carry(P,6),carry(P,12),carry(P,11)],[0,0,1]));
 test("four rows admissible as finite q words",[S,R,P,C].every(q=>q[0]>0&&q.every((x,i)=>x<=18&&x===q[q.length-1-i])&&(q.length%2===0||q[(q.length-1)/2]%2===0)));
 test("proofs ordinary decide only",source.includes("theorem width_seventeen_relaxation_compatible")&&source.includes(":= by\n  decide"));
 return {schema:"p196-width17-model-peer-single-witness-v1",status:"PASS_SOURCE_API_ARITHMETIC_NATIVE_PENDING",implementation:"Independent decimal-number realization and three integer reverse-and-add updates; carry ports via weighted prefix integer division. No rerun of the240/1520 full families.",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,witness:{canonical_digits:d,integers:[n,nr,np,nc].map(String),S,R,P,current:C},native_invocations:0,parser_checks:0};
}