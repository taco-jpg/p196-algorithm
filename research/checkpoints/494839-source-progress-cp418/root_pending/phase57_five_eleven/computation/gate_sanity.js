// Computational cross-check; the corresponding Lean gates remain uninvoked.
(function(){
const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}

let tested=0,passing=0;const bad=[];
for(const m of [9,14])for(let y=0;y<19;y++)for(let z=0;z<19;z++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 tested++;const q56=step(55,[7,6,7,m,y,z],a).slice(0,6);const q57=step(56,q56,b).slice(0,5);
 if(JSON.stringify(q56.slice(0,5))!==JSON.stringify([14,12,15,9,1])||![0,4].includes(q57[4]))continue;passing++;
 const u=q56[5];const selected=y===10&&((m===9&&((z===11&&a===0&&u===3)||(z===15&&a===1&&u===12)))||(m===14&&((z===1&&a===0&&u===3)||(z===5&&a===1&&u===12))));
 if(!selected||JSON.stringify(q57)!==JSON.stringify([8,9,5,11,4]))bad.push({m,y,z,a,b,q56,q57});
}
const output={tested,passing,bad,status:"COMPUTATIONAL_EVIDENCE_ONLY"};
if(typeof console!=="undefined")console.log(JSON.stringify(output,null,2));
return output;
})();
