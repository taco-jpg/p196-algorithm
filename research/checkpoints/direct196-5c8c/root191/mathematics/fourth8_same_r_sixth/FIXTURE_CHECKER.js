function checkFixtures(I) {
const checks=[];const need=(id,pass)=>checks.push({id,pass:!!pass});
for(let j=0;j<I.rows.length;j++){const {b,k,s,f,g,x}=I.rows[j];
need("bits:"+j,[b,k,s,f,g].every(v=>v===0||v===1)&&0<=x&&x<=18);
need("context:"+j,(b!==0||k===1)&&(b!==1||f===1)&&(b!==1||k!==1||s===0));
need("reverse:"+j,f===Math.floor((x+g)/10));
need("emission:"+j,9*k+s===x%10+(8+b+f)%10);
need("new-conclusions:"+j,(b!==0||(x===1+s+9*f&&Math.floor(x/10)===f))&&(b!==1||k!==0||(x===10+s&&Math.floor(x/10)===1))&&(b!==1||k!==1||(s===0&&x===9&&Math.floor(x/10)===0&&g===1)));
}
need("no-far-equality-invented",I.rows.some(x=>x.f===0&&x.g===1)&&I.rows.some(x=>x.f===1&&x.g===0));
return {schema:"p196-fourth8-same-r-sixth-fixture-check-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,profile_enumeration:false,occurrence_claim:false,native_actions:0};
}