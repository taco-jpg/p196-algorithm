function verifyCompleteBinaryFlux(witness){
 const checks=[];const check=(name,condition,data=null)=>{checks.push({name,pass:condition===true,...(data===null?{}:{data})});};
 const names=["A","rho","u","v","q","h","p","g","R","S"];
 const exp=witness.result.words;const widths=names.map(n=>exp[n].word.length);
 const sumWord=w=>w.reduce((s,x,i)=>s+BigInt(x)*10n**BigInt(i),0n);
 const digits=n=>n.toString().split("").reverse().map(Number);
 const carryByPrefix=w=>{let n=0n;return [0,...w.map((x,i)=>{n+=BigInt(x)*10n**BigInt(i);return Number(n/(10n**BigInt(i+1)));})];};
 const rows={};
 for(const n of names){
   const w=exp[n].word,c=carryByPrefix(w),L=w.length;rows[n]={word:w,carries:c,width:L};
   check(n+".positive-width-head",L>0&&w[0]>0);
   for(let i=0;i<L;i++){
     check(n+".coefficient."+i,Number.isInteger(w[i])&&0<=w[i]&&w[i]<=18);
     check(n+".reflection."+i,w[i]===w[L-1-i]);
     if(i===L-1-i)check(n+".true-center-even",w[i]%2===0,{i,coefficient:w[i]});
   }
   for(let i=0;i<=L;i++)check(n+".independent-carry."+i,c[i]===exp[n].carries[i]);
 }
 const modes=[1,0,0,0,1,0,0,1,0];
 for(let z=0;z<names.length-1;z++){
   const from=rows[names[z]],to=rows[names[z+1]],d=digits(sumWord(from.word));
   check(names[z]+".terminal-mode",from.carries[from.width]===modes[z]);
   check(names[z]+".true-next-width",d.length===to.width);
   for(let i=0;i<d.length;i++)check(names[z]+"->"+names[z+1]+".map."+i,d[i]+d[d.length-1-i]===to.word[i]);
 }
 const c=(n,i)=>rows[n].carries[i],x=(n,i)=>rows[n].word[i];
 const W=rows.q.width,P=rows.g.width;
 check("widths",rows.A.width+1===W&&["rho","u","v","q"].every(n=>rows[n].width===W)&&P===W+1&&["h","p","g"].every(n=>rows[n].width===P)&&rows.R.width===P+1&&rows.S.width===P+1);
 for(let i=0;i<P+1;i++){
   const a=x("R",i),l=c("R",i),b=c("R",P-i);
   check("whole-SourceGuard."+i,(a===9&&1<=l+b)||(a!==9&&2*(a%10)+l+b<=9));
   check("whole-final-low."+i,x("S",i)<=9);
 }
 check("S.terminal-zero",c("S",rows.S.width)===0);
 const K=i=>4*c("rho",i)+2*c("u",i)+c("v",i);
 const I=i=>4*(K(i)+K(W-1-i)+K(i-1)+K(W-i))+4*(c("q",i)+c("q",W-i))+2*(c("h",i)+c("h",P-1-i))+c("p",i)+c("p",P-1-i);
 const O=i=>4*(K(i+1)+K(W-i)+K(i)+K(W-i+1))+4*(c("q",i+1)+c("q",W-i+1))+2*(c("h",i+1)+c("h",P-i))+c("p",i+1)+c("p",P-i);
 for(let i=0;i<=W;i++){check("K.binary-origin."+i,0<=K(i)&&K(i)<=7);for(const n of ["rho","u","v"])check("K.bit."+n+"."+i,c(n,i)===0||c(n,i)===1);}
 for(let i=0;i<W;i++)check("upstream-balance."+i,x("q",i)+10*(K(i+1)+K(W-i))===8*x("rho",i)+K(i)+K(W-1-i));
 for(let i=1;i<W;i++)check("ancestral-32-balance."+i,x("g",i)+10*O(i)===32*(x("rho",i)+x("rho",i-1))+I(i));
 for(let i=1;i+1<W;i++)check("adjacent-32-balance."+i,32*x("rho",i+1)+I(i+1)+10*O(i)+x("g",i)===32*x("rho",i-1)+I(i)+10*O(i+1)+x("g",i+1));
 const band=i=>x("g",i)===9&&x("R",i)===9&&c("g",i+1)===1&&c("g",P-1-i)===0&&c("R",i+1)===0&&c("R",P-i)===1;
 for(let i=3;i<5;i++)check("all-before-nine."+i,band(i));
 check("first-low-exit5",x("g",5)<=4&&x("R",5)===x("g",5)+10&&c("g",5)===1&&c("g",6)===0&&c("g",P-5)===0&&c("R",5)===0&&c("R",6)===1&&c("R",P+1-5)===1);
 check("least-return6",5<6&&6<P&&c("g",6)===0&&c("g",7)===1&&x("g",6)>=10&&c("g",6)===0);
 check("interior-18-9",7<W&&x("g",6)===18&&x("g",7)===9);
 check("exact-flux756",32*x("rho",7)+I(7)+10*O(6)+9===756&&32*x("rho",5)+I(6)+10*O(7)===756);
 const inputDigits=rows.A.word.map((a,i)=>i<rows.A.width-1-i?Math.floor(a/2):i===rows.A.width-1-i?a/2:Math.ceil(a/2));
 let value=sumWord(inputDigits);const seed=value.toString(),numbers=[];
 for(let t=0;t<names.length;t++){
   const d=digits(value),n=names[t];check("canonical-number."+n+".width",d.length===rows[n].width);
   for(let i=0;i<d.length;i++)check("canonical-number."+n+".column."+i,d[i]+d[d.length-1-i]===x(n,i));
   numbers.push({relative_time:t,value:value.toString(),width:d.length,palindrome:d.every((a,i)=>a===d[d.length-1-i])});
   value+=BigInt(value.toString().split("").reverse().join(""));
 }
 const finalDigits=digits(value);numbers.push({relative_time:10,value:value.toString(),width:finalDigits.length,palindrome:finalDigits.every((a,i)=>a===finalDigits[finalDigits.length-1-i])});
 check("relative-first-palindrome10",numbers.every(z=>z.relative_time===10?z.palindrome:!z.palindrome));
 return {schema:"p196.complete-binary-origin-flux-witness.v1",scope:"Complete symmetric admissible physical words, all nine true maps, exact growing ancestor ports, whole SourceGuard, interior least return and binary-origin flux. No actual196 orbit/absolute clock/FwdW3/Original7 admission; no Lean execution.",checks,passed:checks.filter(z=>z.pass).length,total:checks.length,failures:checks.filter(z=>!z.pass),widths:Object.fromEntries(names.map(n=>[n,rows[n].width])),seed,numeric_reverse_add:numbers,flux:{j:5,r:6,W,P,K:Array.from({length:W+1},(_,i)=>K(i)),I6:I(6),O6:O(6),I7:I(7),O7:O(7),left:32*x("rho",7)+I(7)+10*O(6)+9,right:32*x("rho",5)+I(6)+10*O(7)},words:rows};
}
return verifyCompleteBinaryFlux;
