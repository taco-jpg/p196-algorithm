function checkArithmetic(specs,profiles){
const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
const checks=[];
for(const s of specs){let tested=0,satisfying=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){tested++;if(ng(x,s.lo,s.hi,s.y,a,b)){satisfying.push([x,a,b]);if(x!==s.x||a!==s.a||b!==s.b)throw Error("Scalar counterexample "+s.name);}}if(satisfying.length!==1)throw Error("Nonunique scalar "+s.name);checks.push({name:s.name,tested,satisfying,pass:true});}
const profileChecks=[];
for(const p of profiles)for(let i=0;i<4;i++){const pass=ng(p.x[i],p.lo[i],p.hi[i],p.y[i],p.lo[i+1],p.hi[i+1]);if(!pass)throw Error("Profile cell "+p.name+":"+i);profileChecks.push({name:p.name,column:i,tuple:[p.x[i],p.lo[i],p.hi[i],p.y[i],p.lo[i+1],p.hi[i+1]],pass});}
return{scalar_checks:checks.length,scalar_valuations:checks.reduce((n,c)=>n+c.tested,0),profile_checks:profileChecks.length,failed:0,checks,profileChecks,qualification:"Finite ordinary arithmetic evidence only. This does not replace Lean compilation or a global P196 proof."};
}
