export function runScalar(){
 const div=(x,c)=>Math.floor((x+c)/10),mod=(x,c)=>(x+c)%10;
 const neutral=[];for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let z=0;z<2;z++)if(a===div(x,1)&&div(x,z)===0&&9+10*a===2*x+1+z)neutral.push({x,a,z});
 function ng(head){const out=[];function go(i,l,f,q,ll,ff){if(i===head.length){out.push({source:q,low:ll,far:ff});return;}for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(div(x,z)===f&&mod(x,l)+mod(x,z)===head[i])go(i+1,div(x,l),z,[...q,x],[...ll,div(x,l)],[...ff,z]);}go(0,0,0,[],[],[]);return out;}
 function grow(head){const out=[];function go(i,prev,l,f,q,ll,ff){if(i===head.length){for(let z=0;z<2;z++)if(div(prev,z)===f)out.push({source:q,low:ll,far:[...ff,z]});return;}for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(div(prev,z)===f&&mod(x,l)+mod(prev,z)===head[i])go(i+1,x,div(x,l),z,[...q,x],[...ll,div(x,l)],[...ff,z]);}for(let a=1;a<19;a++)if(1+mod(a,0)===head[0])go(1,a,div(a,0),1,[a],[div(a,0)],[]);return out;}
 const g18=[],ng216=[],g216=[],first16=[];
 for(let v=0;v<=3;v++)g18.push({v,rows:grow([1,8,v])});
 for(let v=1;v<=7;v++){ng216.push({v,rows:ng([2,16,v])});g216.push({v,rows:grow([2,16,v])});}
 for(let a=0;a<19;a++)for(let z=0;z<2;z++)first16.push({a,z,emission:mod(a,1)+mod(11,z)});
 return {schema:"p196.small216-neutral910.independent-scalar.v1",neutral,neutral_domain_size:76,g18,ng216,g216,first16,qualification:"Bounded original carry and remainder equations only. No actual orbit, accepted graph, Lean proof or occurrence is evaluated.",native_actions:0};
}
