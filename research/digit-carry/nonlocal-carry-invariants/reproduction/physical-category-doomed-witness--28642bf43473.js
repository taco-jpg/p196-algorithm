const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const expected={
 G_hi:['19','110','121'], F_cent:['154','605','1111'], G_cent:['726','1353','4884'],
 F_hi:['1595','7546','14003','44044'], G9_11:['7546','14003','44044'],
 G_lo:['9218','17347','91718','173437','907808','1716517','8872688','17735476','85189247','159487405','664272356','1317544822','3602001953','7193004016','13297007933','47267087164','93445163438','176881317877','955594506548','1801200002107','8813200023188'],
 G9_10:['85189247','159487405','664272356','1317544822','3602001953','7193004016','13297007933','47267087164','93445163438','176881317877','955594506548','1801200002107','8813200023188'],
 G9_00:['7193004016','13297007933','47267087164','93445163438','176881317877','955594506548','1801200002107','8813200023188'],
 G_18:['99','198','1089','10890','20691','40293','79497'], G9_01:['198','1089','10890','20691','40293','79497'],
 F_18:['1990','2981','4873','8657','16225','68486']
};
function category(n){let a=n.toString().split('').reverse().map(Number),L=a.length,q=a.map((x,i)=>x+a[L-1-i]),C=[0];for(let x of q)C.push(+(x+C.at(-1)>=10));let g=C.at(-1),out=new Set();for(let i=0;i<L>>1;i++){let x=q[i];if(!g){if(x===18)out.add('F_18');else if(x>=10)out.add('F_hi');}else{if(x===18)out.add('G_18');else if(x===9)out.add('G9_'+C[i+1]+C[L-i]);else if(x>=1&&x<=8)out.add('G_lo');else if(x>=10&&x!==11)out.add('G_hi');}}
if(L%2){let c=q[L>>1];if(!g&&c>=10)out.add('F_cent');if(g&&c>0)out.add('G_cent');}return [...out];}
let out=[];
for(let [cat,path0] of Object.entries(expected)){let path=path0.map(BigInt);if(!category(path[0]).includes(cat))throw Error('category '+cat);for(let i=1;i<path.length;i++)if(path[i]!==path[i-1]+rev(path[i-1]))throw Error('step '+cat);if(path.at(-1)!==rev(path.at(-1)))throw Error('target '+cat);out.push({cat,source:path0[0],steps:path.length-1,pal:path0.at(-1)});}
console.log(JSON.stringify({categories:out.length,out}));
