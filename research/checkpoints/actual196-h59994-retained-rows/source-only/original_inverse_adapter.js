function originalPrefixPred(target) {
 const c=(a,x)=>Math.floor((a+x)/10),d=(a,x)=>(a+x)%10;
 function ng(p,x,y){if(p.length===0)return[[]];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(c(a,z)===y&&p[0]===d(a,x)+d(a,z))for(const tail of ng(p.slice(1),c(a,x),z))out.push([a,...tail]);return out;}
 function gt(p,a,x,y){if(p.length===0)return[0,1].some(z=>c(a,z)===y)?[[]]:[];const out=[];for(let b=0;b<19;b++)for(let z=0;z<2;z++)if(c(a,z)===y&&p[0]===d(b,x)+d(a,z))for(const tail of gt(p.slice(1),b,c(b,x),z))out.push([b,...tail]);return out;}
 const nongrowing=ng(target,0,0).filter(s=>s[0]>0);let growing=[];
 if(target.length&&target[0]>0&&target[0]<=10){const a=target[0]<=9?target[0]+9:9;growing=gt(target.slice(1),a,c(a,0),1).map(t=>[a,...t]);}
 return{target,nongrowing,growing,all:[...nongrowing,...growing]};
}
