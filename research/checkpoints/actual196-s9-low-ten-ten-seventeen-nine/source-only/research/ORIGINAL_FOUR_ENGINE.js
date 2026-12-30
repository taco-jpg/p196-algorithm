"use strict";
// Original inverse body retained literally; only the public frontier wrapper changes to length10.
const inverse = (function(target){
 const ngMemo=new Map(),gMemo=new Map(),cy=(a,x)=>Math.floor((a+x)/10),ld=(a,x)=>(a+x)%10;
 function ng(i,x,y){const key=i+":"+x+":"+y;if(ngMemo.has(key))return ngMemo.get(key);if(i===target.length)return[[]];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(cy(a,z)===y&&target[i]===ld(a,x)+ld(a,z))for(const t of ng(i+1,cy(a,x),z))out.push([a,...t]);ngMemo.set(key,out);return out;}
 function gt(i,prev,x,y){const key=i+":"+prev+":"+x+":"+y;if(gMemo.has(key))return gMemo.get(key);if(i===target.length)return[0,1].some(z=>cy(prev,z)===y)?[[]]:[];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(cy(prev,z)===y&&target[i]===ld(a,x)+ld(prev,z))for(const t of gt(i+1,a,cy(a,x),z))out.push([a,...t]);gMemo.set(key,out);return out;}
 const no=ng(0,0,0).filter(w=>w[0]>0);let yes=[];if(target.length&&target[0]>0&&target[0]<=10){const a=target[0]<=9?target[0]+9:9;yes=gt(1,a,cy(a,0),1).map(t=>[a,...t]);}
 return{ng:no,g:yes,preds:[...no,...yes]};
});

module.exports={inverse};
