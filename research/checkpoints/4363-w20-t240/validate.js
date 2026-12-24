'use strict';
const {periodicBand}=require('./csp.js');
const fs=require('fs'),path=require('path');

function validate(fixture){
const B=periodicBand(10,fixture.left_rows[0],[1,0],240);
const norm=(xs,c=0)=>{const ds=[];for(const x of xs){ds.push((x+c)%10);c=Math.floor((x+c)/10);}return [ds,c];};
let rng=4363;const rnd=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng;};
const leftLow=(t,j)=>norm(B.rows[t].slice(0,j%20),norm(B.rows[t].concat(B.rows[t]),0)[1])[1];
const leftHigh=(t,j)=>norm(B.rows[t].slice(j%20).reverse(),norm(B.rows[t].slice().reverse().concat(B.rows[t].slice().reverse()),0)[1])[1];
const summary={period:240,matched_left_low:0,matched_left_high:0,matched_left_digits:0,random_full_edges:0,accepted_edges:0,ordinary_controls:0};
for(let t=0;t<240;t++)for(let j=0;j<20;j++){
 if(leftLow(t,j)!==B.low[t][j])throw Error('low');
 if(leftHigh(t,j)!==B.high[t][j])throw Error('high');
 if((B.rows[t][j]+leftHigh(t,j+1))%10!==B.dh[t][j])throw Error('digit');
 summary.matched_left_low++;summary.matched_left_high++;summary.matched_left_digits++;
}
function pqstep(P){const [d,c]=norm(P);if(c)d.push(c);return [d.map((x,i)=>x+d[d.length-1-i]),c,d];}
function integerOfPairword(P){const ds=P.map((p,i)=>i<P.length/2?Math.floor(p/2):p-Math.floor(p/2));if(P.length%2)ds[(P.length-1)/2]=P[(P.length-1)/2]/2; if(ds[ds.length-1]===0)throw Error('noncanonical split');return BigInt(ds.slice().reverse().join(''));}
for(let t=0;t<240;t++){
 const nt=(t+1)%240,g=1-t%2,a=t%4===0?1:0,q=Math.floor((t+3)/4),s=[8,16,14,10,2,4][t%6],sn=[8,16,14,10,2,4][nt%6],carry=+(s>=10),sd=(s+carry)%10;
 for(let trial=0;trial<30;trial++){
  const src=Array.from({length:11},()=>rnd()%19);
  const [u,co]=norm(src,B.low[t][q%20]),[hv,ho]=norm(src.slice().reverse(),carry),v=hv.reverse();
  const raw=u.map((x,i)=>x+(g?(i?v[i-1]:B.dh[t][(q+19)%20]):v[i]));
  raw.push(sd+(g?v[10]:sd));
  const target=a?raw.slice(1):raw.slice(0,11);
  const ok=co===carry&&ho===B.high[t][q%20]&&(a?raw[0]===B.rows[nt][q%20]:raw[11]===sn);
  summary.random_full_edges++;
  if(ok){
   summary.accepted_edges++;
   const z=40+q,L=[2,1,1,2][t%4],Ln=[2,1,1,2][(t+1)%4];
   const left=fixture.exterior[t%8].concat(Array.from({length:z},(_,i)=>B.rows[t][i%20]),src);
   const P=left.concat(Array(L).fill(s),left.slice().reverse());
   const right=fixture.exterior[nt%8].concat(Array.from({length:z+a},(_,i)=>B.rows[nt][i%20]),target);
   const expected=right.concat(Array(Ln).fill(sn),right.slice().reverse());
   const [actual,gout,d]=pqstep(P);
   if(gout!==g||JSON.stringify(actual)!==JSON.stringify(expected))throw Error('whole-word mismatch phase'+t);
   const n=integerOfPairword(P),next=n+BigInt(n.toString().split('').reverse().join(''));
   if(next!==BigInt(d.slice().reverse().join('')))throw Error('integer mismatch phase'+t);
   summary.ordinary_controls++;
  }
 }
}
return summary;
}

const fixture=JSON.parse(fs.readFileSync(path.resolve(__dirname,'../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'),'utf8'));
console.log(JSON.stringify(validate(fixture),null,2));
