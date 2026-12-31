function prefixEngine(){
 const carry=(a,x)=>Math.floor((a+x)/10),low=(a,x)=>(a+x)%10;
 const nm=new Map(),om=new Map();
 function no(p,x=0,y=0){const key=p.join(",")+";"+x+";"+y;if(nm.has(key))return nm.get(key);let out=[];if(p.length===0)out=[[]];else for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===low(a,x)+low(a,z))for(const s of no(p.slice(1),carry(a,x),z))out.push([a,...s]);nm.set(key,out);return out;}
 function tail(p,a,x,y){const key=p.join(",")+";"+a+";"+x+";"+y;if(om.has(key))return om.get(key);let out=[];if(p.length===0){if([0,1].some(z=>carry(a,z)===y))out=[[]];}else for(let b=0;b<19;b++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===low(b,x)+low(a,z))for(const s of tail(p.slice(1),b,carry(b,x),z))out.push([b,...s]);om.set(key,out);return out;}
 function grow(p){if(!p.length||p[0]===0||p[0]>10)return[];const a=p[0]<=9?p[0]+9:9;return tail(p.slice(1),a,carry(a,0),1).map(s=>[a,...s]);}
 const pred=p=>no(p).filter(s=>(s[0]??0)>0).concat(grow(p));
 return{no,tail,grow,pred};
}
