const results=[];
const third=[];
for(let x=0;x<=18;x++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
 if(0!==Math.floor((9+b)/10))continue;
 if(b!==Math.floor((x+c)/10))continue;
 if(12!==(x+1)%10+(9+b)%10)continue;
 third.push({x,b,c});
}
results.push({name:"one-zero-twelve exact third",profiles:third,pass:third.length>0&&third.every(x=>x.x===2&&x.b===0)});
const lower=[];
for(let x=0;x<=12;x++)for(let b=0;b<2;b++){
 const a=Math.floor((x+1)/10),h=Math.floor((x+b)/10),v=(x+1)%10+(x+b)%10;
 if(h!==1)continue;
 lower.push({x,b,a,v});
}
results.push({name:"next NG fourth cannot reach nine",profiles:lower,pass:lower.length>0&&lower.every(x=>x.v<9)});
const fourth=[];
for(const y of [9,14])for(let x=0;x<=18;x++)for(let c=0;c<2;c++)for(let f=0;f<2;f++){
 if(c!==Math.floor((x+f)/10))continue;
 if(y!==(x+1)%10+(14+c)%10)continue;
 fourth.push({y,x,c,f,low:Math.floor((x+1)/10)});
}
results.push({name:"surviving B8 G fourth",profiles:fourth,pass:fourth.length>0&&fourth.every(x=>x.y===9?x.x===4+9*x.c:x.x===18&&x.c===1)});
return {schema:"p196-b8-new-local-claims-v1",scope:"Three new coefficient checks; no old inverse graph or actual orbit evaluation.",passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,results};