'use strict';
// Exact necessary local port equations; no full cap search or orbit.
const pairs=[...Array.from({length:10},(_,i)=>[i,i]),[0,9],[9,0]];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const cell=(prev,p,c,a,e,h)=>{const low=prev[1]+p[1]+c,high=prev[0]+p[0]+e,q=low%10+high%10,cl=Math.floor((q+a)/10),ch=Math.floor((q+h)/10);return {next:[q-9*cl,q-9*ch],highAff:Math.floor(high/10),lowAff:Math.floor(low/10),highAdd:ch,lowAdd:cl,q}};
const y=[1,4,9,7],c=[0,0,1,1],a=[0,1,0,0];
const mat=x=>[x,x],third=(t,p,e,h)=>cell(mat(y[t]),p,c[t],a[t],e,h);
let E=[];for(let t=0;t<4;t++)for(let p of pairs){
 let es=[];for(let e=0;e<2;e++)for(let h=0;h<2;h++){
  let o=third(t,p,e,h);if(o.highAff!==c[t])continue;
  let k=pairs.findIndex(q=>eq(q,o.next));if(k<0)throw Error('invalid pair');es.push(((t+1)%4)*12+k);
 }E.push(es)
}
let live=Array.from({length:48},(_,i)=>i),counts=[live.length];
for(let k=0;k<4;k++){live=live.filter(i=>E[i].some(j=>live.includes(j)));counts.push(live.length)}
if(E.flat().length!==142||counts.join()!=='48,38,33,31,31')throw Error('relation')
const wOld=[0,3,6,2],eOld=[1,1,0,1];for(let t=0;t<4;t++)for(let h=0;h<2;h++){let o=third(t,mat(wOld[t]),eOld[t],h);if(!eq(o.next,mat(wOld[(t+1)%4]))||o.highAff!==c[t])throw Error('old')}
for(let p of pairs)for(let b=0;b<32;b++){let [e0,h0,e1,h1,e2]=Array.from({length:5},(_,i)=>(b>>i)&1),o0=cell(mat(0),p,0,0,e0,h0),o1=cell(mat(3),o0.next,0,1,e1,h1),o2=cell(mat(6),o1.next,1,1,e2,0);if(o0.highAff===1&&o1.highAff===1&&o2.highAff===0)throw Error('old fourth possible')}
let w3=[1,4,8,7],w4=[2,7,3,3],e3=[0,1,1,1],e4=[1,1,0,1],q3=[4,17,16,10],q4=[7,3,3,2],c4=[0,0,1,1],a4=[0,1,1,1];
for(let t=0;t<4;t++)for(let h=0;h<2;h++){
 let o3=third(t,mat(w3[t]),e3[t],0),o4=cell(mat(w3[t]),mat(w4[t]),c4[t],a4[t],e4[t],h);
 if(!eq(o3.next,mat(w3[(t+1)%4]))||o3.highAff!==c[t]||o3.lowAff!==c4[t]||o3.lowAdd!==a4[t]||o3.q!==q3[t]||!eq(o4.next,mat(w4[(t+1)%4]))||o4.highAff!==e3[t]||o4.lowAff!==[0,1,1,1][t]||o4.highAdd||o4.lowAdd||o4.q!==q4[t])throw Error('supported local cycle')
}
for(let p of pairs)for(let h4=0;h4<2;h4++)for(let eB=0;eB<2;eB++){
 let cc=Math.floor((1+p[1])/10),prep=cell(p,mat(2),cc,0,0,h4),o3=third(0,p,prep.highAff,prep.highAdd),o4=cell(p,mat(2),cc,o3.lowAdd,0,h4);
 if(o3.highAff===0&&o4.lowAff===0&&eq(o4.next,mat(8))&&Math.floor((4+o3.next[0]+eB)/10)===0)throw Error('scalar fourth')
}
for(let [r,s] of [[2,8],[5,2],[8,5]])for(let h=0;h<2;h++){let o=cell(mat(2),mat(r),0,0,+(r>=5),h);if(o.highAff===1&&eq(o.next,mat(s)))throw Error('scalar fifth')}
console.log('PASS exact third relation 48/142, live31; old fourth obstruction; supported four-column waveform; two direct scalar seam exclusions.');
