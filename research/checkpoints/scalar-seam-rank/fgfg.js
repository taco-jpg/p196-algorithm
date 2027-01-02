/* Exact arbitrary-width scalar FGFG rank-gain closure.
   First two padded widths L=d+1, last two L-1.
   X=A-1; pos out +10^D = X+R X, neg out+X+R X=10^D-2.
   One gain strips the literal outer 0 and trailing9 of Xout.
   State stores four full low/high cuts and pending e,b across
   the one-column stagger. Both true center parities exact. */
const assert=(x,m)=>{if(!x)throw Error(m||"assert")};
const STATE_CAP=80000, WORK_CAP=80000000;
let work=0,over=false;
const tab=Array.from({length:2},(_,pos)=>Array.from({length:2},(_,ini)=>Array.from({length:9},(_,cut)=>Array.from({length:19},(_,q)=>{
  let l=Math.floor(cut/3),h=cut%3,cap=pos?1:2;
  if(l>cap||h>cap)return [];
  let t=ini?8:9;
  let lo=pos?(q+l)%10:((t-q-l)%10+10)%10;
  let ln=pos?Math.floor((q+l)/10):(q+l+lo-t)/10;
  if(ln<0||ln>cap)return [];
  let out=[];
  for(let hn=0;hn<=cap;hn++){
    let hi=pos?(q+hn)%10:((9-q-hn)%10+10)%10;
    let hh=pos?Math.floor((q+hn)/10):(q+hn+hi-9)/10;
    if(hh===h)out.push([ln*3+hn,lo,hi]);
  }
  return out;
}))));
const center=(pos,cut,a)=>{
  let l=Math.floor(cut/3),h=cut%3,q=2*a;
  let o=pos?(q+l)%10:((9-q-l)%10+10)%10;
  let c=pos?Math.floor((q+l)/10):(q+l+o-9)/10;
  return c===h?o:-1;
};
const match=c=>Math.floor(c/3)===c%3;
const key=x=>x[0]+9*(x[1]+9*(x[2]+9*(x[3]+9*(x[4]+10*x[5]))));
function run(s1,s3){
 const seen=new Map(), todo=[], starts=[];
 const push=(s,prev,col)=>{let k=key(s);if(!seen.has(k)){if(seen.size>=STATE_CAP){over=true;return k}seen.set(k,{s,prev,col});todo.push(k)}return k};
 // Column 0: X0 padded high0, low4; X1 high5 low4;
 // Y2 high0 low9, next low digit <=8; X0 actual high next4 or5.
 for(let x0 of tab[0][1][0][4])if(x0[1]===4&&x0[2]===5)
 for(let x1 of tab[s1][1][s1][9])if(x1[1]===9&&x1[2]===0)
 for(let en=0;en<=8;en++)
 for(let x2 of tab[0][1][0][en])
 for(let x3 of tab[s3][1][s3][x2[1]+x2[2]])if(x3[1]===4&&(x3[2]===4||x3[2]===5)){
   let s=[x0[0],x1[0],x2[0],x3[0],x3[2],en];
   let k=push(s,null,[4,0,4,5,9,0,x2[1],x2[2]]);
   starts.push(k);
 }
 let term=null;
 for(let at=0;at<todo.length&&!over&&!term;at++){
   let k=todo[at],[p0,p1,p2,p3,b,e]=seen.get(k).s;
   // Odd common L: last two widths even, first two true centers.
   if(match(p2)&&match(p3)){
     let c=center(0,p0,b);if(c>=0&&center(s1,p1,c)===e){term={k,odd:true,centers:[b,c,e]};break}
   }
   // Even common L: last paired cell of first two layers is the
   // true center of the last two; Y2 high f is X2 center.
   for(let a=0;a<=9&&!term;a++)
   for(let x0 of tab[0][0][p0][a+b]){
     if(!match(x0[0]))continue;
     for(let x1 of tab[s1][0][p1][x0[1]+x0[2]]){
       if(x1[1]!==e||!match(x1[0]))continue;
       let z=center(0,p2,x1[2]);
       if(z>=0&&center(s3,p3,z)===a){
         term={k,odd:false,last:[a,b,x0[1],x0[2],e,x1[2]],z};break;
       }
     }
   }
   if(term)break;
   // Four ordinary columns; e_next is the staggered low input digit
   // of phase2, and emitted high result of phase3 is b_next.
   for(let a=0;a<=9&&!over;a++)
   for(let x0 of tab[0][0][p0][a+b])
   for(let x1 of tab[s1][0][p1][x0[1]+x0[2]]){
     if(x1[1]!==e)continue;
     for(let en=0;en<=9;en++)
     for(let x2 of tab[0][0][p2][en+x1[2]])
     for(let x3 of tab[s3][0][p3][x2[1]+x2[2]]){
       if(++work>WORK_CAP){over=true;break}
       if(x3[1]!==a)continue;
       push([x0[0],x1[0],x2[0],x3[0],x3[2],en],k,
         [a,b,x0[1],x0[2],e,x1[2],x2[1],x2[2]]);
     }
   }
 }
 let witness=null;
 if(term){
   let cols=[],k=term.k;while(k!==null){let z=seen.get(k);cols.push(z.col);k=z.prev}cols.reverse();
   function word(j,cent,extra){
     let lo=cols.map(c=>c[2*j]),hi=cols.map(c=>c[2*j+1]);
     if(extra){lo.push(extra[2*j]);hi.push(extra[2*j+1])}
     return BigInt([...hi,...(cent===null?[]:[cent]),...lo.reverse()].join(""));
   }
   let X0,X1,Y2,X3,L;
   if(term.odd){
     L=2*cols.length+1;
     X0=word(0,term.centers[0],null);X1=word(1,term.centers[1],null);
     Y2=word(2,term.centers[2],null);X3=word(3,null,null);
   }else{
     L=2*cols.length+2;
     X0=word(0,null,term.last);X1=word(1,null,term.last);
     Y2=word(2,null,term.last);X3=word(3,term.z,null);
   }
   let A0=X0+1n,A1=X1+1n,A2=(Y2+1n)/10n,A3=X3+1n,d=L-1;
   const phi=(A,w)=>{let Q=10n**BigInt(w),R=BigInt([...String(A-1n).padStart(w,"0")].reverse().join(""));let z=A+R-Q;return z<0n?-z:z};
   assert(A0%11n===0n&&A1%11n===0n&&A2%11n===0n&&A3%11n===0n,"mod11");
   assert(phi(A0,L)===A1&&phi(A1,L)===10n*A2&&phi(A2,d)===A3&&phi(A3,d)===A0,"literal cycle");
   assert([A0,A1,A2,A3].every(x=>x>0n&&x%10n!==0n),"units");
   witness={d,A:[A0,A1,A2,A3].map(String),cols,term};
 }
 return {s1,s3,starts:starts.length,V:seen.size,complete:!over&&!witness,witness};
}
let results=[];
for(let s1 of [0,1])for(let s3 of [0,1]){if(over)break;let r=run(s1,s3);results.push(r);if(r.witness)break}
console.log(JSON.stringify({results,work,over}));
