// Exploratory computation only; not a Lean proof or accepted certificate.
// Reproduces the preserved six-column query. H57 cut5 is a distinct unmodeled port.
// Original selected inputs are conditional source54 prefixes, not a complete actual caller.
(function(){
const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}

const prefixes=[[5,1,15,12],[5,1,15,17],[5,10,6,3],[5,10,6,8],[5,10,6,12]];
const hits=[]; let tested=0;
for(let qi=0;qi<prefixes.length;qi++)for(let x=0;x<19;x++)for(let y=0;y<19;y++)for(let d=0;d<2;d++)for(let e=0;e<2;e++)for(let f=0;f<2;f++){
 tested++; const q54=prefixes[qi].concat([x,y]);
 const q55=step(54,q54,d).slice(0,6),q56=step(55,q55,e).slice(0,6),q57=step(56,q56,f).slice(0,5);
 if(JSON.stringify(q56.slice(0,5))!==JSON.stringify([14,12,15,9,1]))continue;
 if(JSON.stringify(q57)!==JSON.stringify([8,9,5,11,4]))continue;
 if(hcut(q55,4,e)!==1||hcut(q56,4,f)!==0)continue;
 hits.push({qi,q54,d,q55,e,q56,f,q57});
}
const output={schema:"P196_EXPLORATORY_FINITE_QUERY_V1",status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN_VERIFIED",prefixes,tested,hits,observation:"Target H57cut5=1 remains a separate actual carry not represented in this six-column prefix query."};
if(typeof console!=="undefined")console.log(JSON.stringify(output,null,2));
return output;
})();
