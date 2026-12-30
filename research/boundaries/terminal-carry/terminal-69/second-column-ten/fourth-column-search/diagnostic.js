const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


const targets=[3,5,7], hits=[];let cells=0;
for(const z of targets)for(let w=0;w<19;w++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){
 cells++;
 const sourceCut=z===3?0:1, middleCut=z===5?0:1;
 const q70=step(69,[12,10,z,w],a).slice(0,4),q71=step(70,q70,b).slice(0,4),q72=step(71,q71,c).slice(0,4),q73=step(72,q72,d).slice(0,3);
 if(Math.floor((w+a)/10)!==sourceCut)continue;
 if(Math.floor((q71[3]+c)/10)!==middleCut)continue;
 if(q73[0]!==11||q73[1]!==12||q73[2]<11||q73[2]>16)continue;
 hits.push({z,w,a,b,c,d,q70,q71,q72,q73});
}
return {schema:"P196_NEW69_TEN_FOURTH_DIAGNOSTIC_V1",status:"COMPUTATIONAL_EVIDENCE_ONLY",targets,cells,hits,accepted_classifier_replayed:false};
