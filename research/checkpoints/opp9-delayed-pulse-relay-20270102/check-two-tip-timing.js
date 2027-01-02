'use strict';
const assert=require('node:assert/strict');
const emit=(x,a)=>2*x+1+a,norm=z=>Math.min(z,18-z),ff=(x,a)=>norm(emit(x,a)),gf=x=>8-x,dist=(x,y)=>Math.abs(x-y);
const str=(x,y)=>x<=3&&5<=y||y<=3&&5<=x,
 coh=(x,y,a,b)=>emit(x,a)<9&&emit(y,b)<9||9<emit(x,a)&&9<emit(y,b),
 ex=(x,y)=>x===4&&(y<=1||y>=7)||y===4&&(x<=1||x>=7);
let cnt={pairs:0,flat:0,adj:0,large:0,extreme:0,straddle:0};
for(let x=0;x<9;x++)for(let y=0;y<9;y++){
 cnt.pairs++;assert.equal(dist(gf(x),gf(y)),dist(x,y));
 if(str(x,y)){assert(str(gf(x),gf(y)));cnt.straddle++;}
 if(ex(x,y))assert(ex(gf(x),gf(y)));
 for(let u=0;u<2;u++)for(let v=0;v<2;v++){
 if(str(x,y))assert(!coh(x,y,u,v));
 if(!coh(x,y,u,v))continue;
 cnt.flat++;let X=ff(x,u),Y=ff(y,v);assert(2*dist(x,y)<=dist(X,Y)+1);
 if(y===x+1&&dist(X,Y)===1){cnt.adj++;assert(u===1&&v===0)}
 if(x!==4&&y!==4&&dist(x,y)>=2&&!str(X,Y)){cnt.large++;assert((Math.min(x,y)===1&&Math.max(x,y)===3||Math.min(x,y)===6&&Math.max(x,y)===8)&&ex(X,Y))}
 if(ex(x,y)){cnt.extreme++;assert(str(X,Y))}
 }}
const stable=i=>coh(i,i+1,1,0)?Math.min(ff(i,1),ff(i+1,0)):null;
let table=Array.from({length:8},(_,i)=>stable(i));assert.deepEqual(table,[2,4,6,null,7,5,3,1]);
for(let i=0;i<8;i++){let q=i;for(let t=0;t<8&&q!==null;t++)q=stable(7-q);assert.equal(q,null)}
console.log(JSON.stringify({result:'PASS',cnt,table}));
