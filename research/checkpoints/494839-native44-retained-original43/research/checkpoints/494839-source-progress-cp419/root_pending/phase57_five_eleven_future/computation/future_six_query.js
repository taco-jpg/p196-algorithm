// Exploratory calculation only; no accepted theorem is asserted.
(function(){
const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}

const hits=[],counts={all:0,cut:0,shape:0,later:0,trap:0};
for(let z=0;z<=18;z++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++)for(let e=0;e<2;e++){
 counts.all++;const q57=[8,9,5,11,4,z];if(hcut(q57,5,a)!==1)continue;counts.cut++;
 const q58=step(57,q57,a),q59=step(58,q58,b),q60=step(59,q59,c),q61=step(60,q60,d);
 if(q61[1]!==8||q61[2]!==12||![15,16].includes(q61[3])||hcut(q59,4,c)!==0||hcut(q60,4,d)!==0)continue;counts.shape++;
 const C61=hcut(q61,4,e);if(!((q61[3]===15&&C61===1)||(q61[3]===16&&C61===0)))continue;counts.later++;
 const l57=norm(q57,low(57))[1],l58=norm(q58,low(58))[1],l59=norm(q59,low(59))[1],l60=norm(q60,low(60))[1];
 const p58=(q58[5]+b)%10,p60=(q60[5]+d)%10;
 const trap58=(l58===0&&b===1&&c===1&&p58===0)||(l58===1&&b===0&&c===0&&p58===9);
 const dead58=(l57===0&&a===1&&l58===1&&b===1&&c===1&&p58===0)||(l57===1&&a===0&&l58===0&&b===0&&c===0&&p58===9);
 const trap60=(l60===0&&d===1&&e===1&&p60===0)||(l60===1&&d===0&&e===0&&p60===9);
 const dead60=(l59===0&&c===1&&l60===1&&d===1&&e===1&&p60===0)||(l59===1&&c===0&&l60===0&&d===0&&e===0&&p60===9);
 if(trap58||dead58||trap60||dead60)continue;counts.trap++;
 hits.push({z,a,b,c,d,e,q58,q59,q60,q61});
}
const output={counts,hits};
if(typeof console!=="undefined")console.log(JSON.stringify(output,null,2));
return output;
})();
