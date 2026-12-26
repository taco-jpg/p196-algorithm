// Bounded checks of the newly added scalar implications only. No orbit search or native proof execution.
function scalarReview(){
const bits=[0,1],N=Array.from({length:19},(_,i)=>i),r=[];
const ng=(x,l,u,y,a,h)=>a===Math.floor((x+l)/10)&&u===Math.floor((x+h)/10)&&y+10*(a+u)===2*x+l+h;
const one=[{}],bs=bits.map(b=>({b})),bc=bits.flatMap(b=>bits.map(c=>({b,c}))),bce=bits.flatMap(b=>bits.flatMap(c=>bits.map(e=>({b,c,e}))));
const defs=[
["ng_0_0_fourteen",one,()=>[0,0,14],()=>[7,0,0]],
["ng_fourteen_second",bs,v=>[0,0,1+9*v.b],v=>[5*v.b,0,1-v.b]],
["ng_fourteen_third",bc,v=>[0,1-v.b,4+9*v.c],v=>[12-10*v.b+4*v.c,1-v.b,v.c]],
["ng_fourteen_fourth",bce,v=>[1-v.b,v.c,5+9*v.e],v=>[2+10*v.c+(4+v.b)*v.e,v.c,(v.b+v.e)%2]],
["ng_0_0_seven",one,()=>[0,0,7],()=>[3,0,1]],
["ng_seven_second",bs,v=>[0,1,5*v.b],v=>[10+2*v.b,1,v.b]],
["ng_seven_third",bc,v=>[1,v.b,12-10*v.b+4*v.c],v=>[5+5*v.b+2*v.c,v.b,1]],
["ng_seven_fourth",bce,v=>[v.b,1,2+10*v.c+(4+v.b)*v.e],v=>[11-v.b+5*v.c+(2+v.b)*v.e,1,v.b*(1-v.e)]],
["ng_0_0_three",one,()=>[0,0,3],()=>[1,0,1]],
["ng_three_second",bs,v=>[0,1,10+2*v.b],v=>[15+v.b,1,0]]];
for(const [name,params,input,want]of defs){let tested=0,matched=0;const failures=[],rows=[];for(const v of params)for(const x of N)for(const a of bits)for(const h of bits){tested++;const [l,u,y]=input(v);if(ng(x,l,u,y,a,h)){matched++;const t=want(v);rows.push({parameters:v,x,low:a,high:h});if(x!==t[0]||a!==t[1]||h!==t[2])failures.push({v,x,a,h,t});}}r.push({name,tested,matched,failures,rows});}
for(const [name,y,w]of [["growing_head_seven",7,16],["growing_head_three",3,12]]){let tested=0,matched=0;const failures=[];for(const x of N)for(const a of bits)for(const h of bits){tested++;if(y+10*a===x+1&&Math.floor((x+h)/10)===1){matched++;if(x!==w||a!==1)failures.push({x,a,h});}}r.push({name,tested,matched,failures});}

let tested=0,matched=0,failures=[];
for(const x of N)for(const a of bits)for(const h of bits)for(const j of bits)for(const b of bits){tested++;if(a===Math.floor((x+1)/10)&&h===Math.floor((x+j)/10)&&(x+1)%10+(12+h)%10===10+2*b){matched++;if(!(x===7+2*b+9*h&&a===h&&b<=h))failures.push({x,a,h,j,b});}}
r.push({name:"growing_three_second_scalar",tested,matched,failures});
tested=0;matched=0;failures=[];
for(const x of N)for(const h of bits)for(const j of bits)for(const z of bits)for(const c of bits){tested++;if(j===Math.floor((x+z)/10)&&(x+h)%10+(7+9*h+j)%10===5+2*c){matched++;if(!(c===1&&(x+z)%10<=1))failures.push({x,h,j,z,c});}}
r.push({name:"growing_three_third_bzero_scalar",tested,matched,failures});
tested=0;matched=0;failures=[];
for(const x of N)for(const j of bits)for(const z of bits)for(const c of bits){tested++;if(j===Math.floor((x+z)/10)&&(x+1)%10+(18+j)%10===10+2*c){matched++;if((x+z)%10>2+2*c)failures.push({x,j,z,c});}}
r.push({name:"growing_three_third_bone_scalar",tested,matched,failures});
return{scope:"Only new bounded scalar lemma statements, no orbit or accepted theorem execution.",results:r,tested:r.reduce((n,x)=>n+x.tested,0),matched:r.reduce((n,x)=>n+x.matched,0),failures:r.flatMap(x=>x.failures),native_acceptance:false};
}
