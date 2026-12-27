function verifyHead46Scalars(derivation){
const checks=[],rows=[],pred=[],headRows=[],joint=[];
const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
for(let y=1;y<=2;y++)for(let z=0;z<=18;z++)for(let t=0;t<=1;t++)for(let d=1;d<=8;d++){
 const x=(z+1)%10+(y-1)+Math.floor((z+t)/10),m=(d+9*t+Math.floor((z+1)/10))%10+(z+t)%10,eligible=m<=8;
 const row={y,z,t,d,x,m,eligible,identity:!eligible||m+y===d+x,x_le_nine:!eligible||x<=9};rows.push(row);
 ck("balance:"+[y,z,t,d].join(","),row.identity&&row.x_le_nine,row);
 const branch=z<=8?"small":z===9?(t===0?"nine-low-impossible":"nine-high"):"large";
 const formula=branch==="small"?x===z+y&&m===d+z:branch==="nine-low-impossible"?m===d+10&&!eligible:branch==="nine-high"?x===y&&m===d:x===z+y-9&&m===d+z-9;
 ck("analytic-branch:"+[y,z,t,d].join(","),formula,{branch});
 if(eligible&&x>=10)joint.push(row);
}
for(let y=1;y<=2;y++)for(let v=3;v<=18;v++)for(let t=0;t<=1;t++){
 const eligible=y===v%10+Math.floor((v+t)/10),r={y,v,t,eligible,v_equals_y_plus_nine:!eligible||v===y+9};pred.push(r);ck("predecessor:"+[y,v,t].join(","),r.v_equals_y_plus_nine,r);
}
for(let y=1;y<=8;y++)for(let q=0;q<=1;q++)for(let m=0;m<=18;m++){
 const a=2*y+1+q,eligible=(a===4||a===6)&&m+q<=9;
 if(eligible)headRows.push({a,y,q,m});
 ck("head-carry:"+[y,q,m].join(","),!eligible||(y<=2&&q===1&&m<=8));
}
ck("complete-balance-domain",rows.length===608&&rows.filter(x=>x.eligible).length===272);
ck("complete-predecessor-domain",pred.length===64&&pred.filter(x=>x.eligible).length===4);
ck("author-scalar-rows-exact",JSON.stringify(rows)===JSON.stringify(derivation.scalar_rows));
ck("author-predecessor-rows-exact",JSON.stringify(pred)===JSON.stringify(derivation.predecessor_rows));
ck("joint-contradiction",joint.length===0);
const margins=[];
for(const j of [8,9,10,11,12]){const length=8+5;margins.push({width:5,length,current:j,current_strict:j<length,successor:j+1,successor_at_most_length:j+1<=length});ck("minimal-width-current-and-successor:"+j,j<length&&j+1<=length);}
ck("terminal-scan13-allowed",13===8+5&&12<8+5);
ck("profile-zero-index",8+3+1+0===12&&8+3+0===11&&8+3+0+1===12&&0%2===0);
return{schema:"p196.head46-independent-local-arithmetic.v1",scope:"Bounded arithmetic and exact endpoint indices only; no graph census, actual orbit, occurrence, compiler or runtime claim.",rows,predecessor_rows:pred,head_rows:headRows,margins,checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length};
}
