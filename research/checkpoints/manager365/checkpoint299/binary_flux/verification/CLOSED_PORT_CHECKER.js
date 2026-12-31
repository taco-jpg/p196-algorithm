function verifyImportedClosedPorts(words){
 const out=[]; const check=(name,pass)=>out.push({name,pass:pass===true});
 const x=(n,i)=>words[n].word[i], c=(n,i)=>words[n].carries[i];
 const W=22,P=23;
 const guard=(a,l,b)=>(a===9&&l+b>=1)||(a!==9&&2*(a%10)+l+b<=9);
 const alphabet=(a,l,b)=>(a<=4&&2*a+l+b<=9)||(a===9&&l+b>=1)||(10<=a&&a<=14&&2*(a-10)+l+b<=9);
 const grow=i=>[
  x("q",i)<=18,x("q",i-1)<=18,c("q",i-1)<=1,c("q",i)<=1,c("q",i+1)<=1,
  c("q",W-i+1)<=1,c("q",W-i)<=1,c("q",W-1-i)<=1,
  c("q",i)===Math.floor((x("q",i-1)+c("q",i-1))/10),
  c("q",i+1)===Math.floor((x("q",i)+c("q",i))/10),
  c("q",W-i+1)===Math.floor((x("q",i-1)+c("q",W-i))/10),
  c("q",W-i)===Math.floor((x("q",i)+c("q",W-1-i))/10),
  x("h",i)+10*(c("q",i+1)+c("q",W-i+1))===x("q",i)+x("q",i-1)+c("q",i)+c("q",W-i)
 ];
 const couple=i=>[
  c("h",i)<=1,c("h",P-1-i)<=1,c("p",i)<=1,c("p",P-1-i)<=1,
  c("h",i+1)===Math.floor((x("h",i)+c("h",i))/10),
  c("h",P-i)===Math.floor((x("h",i)+c("h",P-1-i))/10),
  c("p",i+1)===Math.floor((x("p",i)+c("p",i))/10),
  c("p",P-i)===Math.floor((x("p",i)+c("p",P-1-i))/10),
  x("p",i)+10*(c("h",i+1)+c("h",P-i))===2*x("h",i)+c("h",i)+c("h",P-1-i),
  x("g",i)+10*(c("p",i+1)+c("p",P-i))===2*x("p",i)+c("p",i)+c("p",P-1-i)
 ];
 const band=i=>[x("g",i)===9,x("R",i)===9,c("g",i+1)===1,c("g",P-1-i)===0,c("R",i+1)===0,c("R",P-i)===1];
 for(const i of [3,4]){
  [...band(i),...couple(i),c("p",i)+c("p",P-1-i)===1,[4,9,14].includes(x("p",i)),
   x("p",i)===4+5*(c("p",i+1)+c("p",P-i)),
   9+20*(c("h",i+1)+c("h",P-i))+10*(c("p",i+1)+c("p",P-i))===4*x("h",i)+2*(c("h",i)+c("h",P-1-i))+1,
   ...grow(i),
   9+20*(c("h",i+1)+c("h",P-i))+10*(c("p",i+1)+c("p",P-i))+40*(c("q",i+1)+c("q",W-i+1))===4*(x("q",i)+x("q",i-1)+c("q",i)+c("q",W-i))+2*(c("h",i)+c("h",P-1-i))+1
  ].forEach((p,n)=>check("GrowingCoupledNineAt."+i+"."+n,p));
 }
 const j=5;
 const nineLow=[x("g",j)<=4,x("R",j)===x("g",j)+10,c("g",j)===1,c("g",j+1)===0,c("g",P-j)===0,c("R",j)===0,c("R",j+1)===1,c("R",P+1-j)===1,c("g",P-1-j)<=1,c("R",P-j)<=1,guard(x("R",j),c("R",j),c("R",P-j))];
 const sync=c("h",j+1)===c("h",P-j);
 const zero=x("h",j)===9&&x("p",j)===9&&x("g",j)===0&&c("h",j)+c("h",P-1-j)===1&&c("p",j)===1&&c("p",P-1-j)===1&&!sync;
 const eq=x("g",j)+40*c("h",j+1)+20*c("p",j+1)+40*(c("q",j+1)+c("q",W-j+1))===4*(x("q",j)+x("q",j-1)+c("q",j)+c("q",W-j))+2*(c("h",j)+c("h",P-1-j))+c("p",j)+c("p",P-1-j);
 [...nineLow,...couple(j),c("p",j+1)===c("p",P-j),sync||zero,...grow(j),sync&&x("h",j)<=16&&x("p",j)<=12&&eq].forEach((p,n)=>check("GrowingCoupledLowExit.5."+n,p));
 const guarded=i=>[x("R",i)<=18,c("R",i)<=1,c("R",P-i)<=1,c("R",i+1)<=1,c("R",P+1-i)<=1,c("R",i+1)===Math.floor((x("R",i)+c("R",i))/10),c("R",P+1-i)===Math.floor((x("R",i)+c("R",P-i))/10),guard(x("R",i),c("R",i),c("R",P-i)),alphabet(x("R",i),c("R",i),c("R",P-i))];
 const r=6,i=7;
 [j<r,r<P,c("g",r)===0,c("g",r+1)===1,x("g",r)>=10,c("g",j+1)===0].forEach((p,n)=>check("FirstGReturn.5.6."+n,p));
 const prev=x("g",r-1),curr=x("g",r),total=prev+curr;
 const firstBranch=prev===9&&c("g",P-r+1)===1&&curr<=14&&x("R",r)===curr-10&&2*(curr-10)+c("R",r)+c("R",P-r)<=9;
 const secondBranch=prev<=8&&c("g",P-r+1)===0&&x("R",r)===total-9&&((total<=13&&2*(total-9)+c("R",r)+c("R",P-r)<=9)||(total===18&&1<=c("R",r)+c("R",P-r))||(19<=total&&total<=23&&2*(total-19)+c("R",r)+c("R",P-r)<=9));
 const first=[10<=curr,curr<=18,prev<=9,c("g",r)===0,c("g",r+1)===1,c("g",P-r)===1,x("R",r)+10*(1+c("g",P-r+1))===curr+prev+1,...guarded(r),firstBranch||secondBranch];
 first.forEach((p,n)=>check("FirstReturnColumn.6."+n,p));
 const next=[...first,x("g",i)<=18,c("g",i)===1,c("g",P-r)===1,c("g",P-i)<=1,c("g",P-1-i)<=1,c("g",i+1)===Math.floor((x("g",i)+1)/10),c("g",P-i)===Math.floor((x("g",i)+c("g",P-1-i))/10),x("R",i)+10*(c("g",i+1)+1)===x("g",i)+curr+1+c("g",P-i),c("R",i)===Math.floor((x("R",r)+c("R",r))/10),c("R",P-r)===Math.floor((x("R",i)+c("R",P-i))/10),...guarded(i)];
 next.forEach((p,n)=>check("NextReturnCell.6."+n,p));
 [x("g",i)===9,c("g",i)===1,c("g",P-1-i)===1].forEach((p,n)=>check("UpperNineAt.7."+n,p));
 const p1=x("p",r)===8&&c("p",r)===1&&c("p",P-1-r)===1&&c("p",i)===0&&c("p",P-1-i)===1&&[9,14].includes(x("p",i));
 const p2=x("p",r)===9&&c("p",r)===0&&c("p",P-1-r)===0&&c("p",i)===0&&c("p",P-1-i)===1&&x("p",i)===4;
 const p3=x("p",r)===18&&c("p",r)===1&&c("p",P-1-r)===1&&c("p",i)===1&&c("p",P-1-i)===0&&x("p",i)===14;
 check("EighteenNinePFamily.6",p1||p2||p3);
 return{scope:"Literal closed imported-predicate field checks on the one already-found complete witness; no search and no Lean run.",checks:out,total:out.length,passed:out.filter(x=>x.pass).length,failures:out.filter(x=>!x.pass)};
}
return verifyImportedClosedPorts;
