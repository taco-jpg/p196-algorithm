function newPrefixDiagnostic(p) {
 const carry=(a,x)=>Math.floor((a+x)/10), digit=(a,x)=>(a+x)%10;
 function ng(p,x,y){if(!p.length)return [[]];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===digit(a,x)+digit(a,z))for(const t of ng(p.slice(1),carry(a,x),z))out.push([a,...t]);return out;}
 function gt(p,prev,x,y){if(!p.length)return [0,1].some(z=>carry(prev,z)===y)?[[]]:[];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(prev,z)===y&&p[0]===digit(a,x)+digit(prev,z))for(const t of gt(p.slice(1),a,carry(a,x),z))out.push([a,...t]);return out;}
 let out=ng(p,0,0).filter(a=>a[0]>0);
 if(p.length&&p[0]>0&&p[0]<=10){const a=p[0]<=9?p[0]+9:9;out=out.concat(gt(p.slice(1),a,carry(a,0),1).map(t=>[a,...t]));}
 return out;
}
