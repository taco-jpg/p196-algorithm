"use strict";
function noOverflowPred(p,x=0,y=0){if(!p.length)return[[]];const[v,...tail]=p,out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(Math.floor((a+z)/10)===y&&v===(a+x)%10+(a+z)%10)for(const s of noOverflowPred(tail,Math.floor((a+x)/10),z))out.push([a,...s]);return out}
function overflowTailPred(p,prev,x,y){if(!p.length)return([0,1].some(z=>Math.floor((prev+z)/10)===y))?[[]]:[];const[v,...tail]=p,out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(Math.floor((prev+z)/10)===y&&v===(a+x)%10+(prev+z)%10)for(const s of overflowTailPred(tail,a,Math.floor((a+x)/10),z))out.push([a,...s]);return out}
function overflowPred(p){if(!p.length||p[0]<1||p[0]>10)return[];const a=p[0]<=9?p[0]+9:9;return overflowTailPred(p.slice(1),a,Math.floor(a/10),1).map(s=>[a,...s])}
function prefixPredecessors(p){return noOverflowPred(p).filter(s=>(s[0]||0)>0).concat(overflowPred(p))}
module.exports={noOverflowPred,overflowTailPred,overflowPred,prefixPredecessors};
