function zeroSevenFourthMask(){ const low=s=>Math.floor(s/2),high=s=>s%2,first=p=>p%4,second=p=>Math.floor(p/4);
 const out=(x,p,q)=>(x+low(p))%10+(x+high(q))%10;
 const cache=new Map(); const edge=(x,p,q)=>{const k=[x,p,q].join(",");if(cache.has(k))return cache.get(k);const a=first(p),b=first(q),c=second(p),d=second(q),y=out(x,a,b),z=out(y,c,d);const v=Math.floor((x+low(a))/10)===low(b)&&Math.floor((x+high(b))/10)===high(a)&&Math.floor((y+low(c))/10)===low(d)&&Math.floor((y+high(d))/10)===high(c)&&z<=9;cache.set(k,v);return v;};

 const paths=[]; for(let p=0;p<16;p++)if(edge(2,0,p))for(let q=0;q<16;q++)if(edge(2,p,q))for(let r=0;r<16;r++)if(edge(7,q,r))paths.push([0,p,q,r]);
 const rows=[];for(let w=0;w<19;w++)for(let e=0;e<2;e++)for(const path of paths){const label=w%10+(7+Math.floor((w+e)/10))%10;for(let s=0;s<16;s++)if(edge(label,path[3],s))rows.push({w,e,label,path:[...path,s]});}
 return{status:"COMPUTATIONAL_ONLY",paths,rows,allowed:[...new Set(rows.map(r=>r.w))]};
}
