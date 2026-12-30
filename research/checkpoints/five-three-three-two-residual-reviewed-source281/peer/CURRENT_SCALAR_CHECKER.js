
const rows=[],groupCounts={};const add=(group,tuple,condition,conclusion)=>{const pass=!condition||conclusion;rows.push({group,tuple,condition,pass});const g=groupCounts[group]??={cases:0,applicable:0,failed:0};g.cases++;g.applicable+=condition?1:0;g.failed+=pass?0:1;};
const div=(a,b)=>Math.floor(a/b);
for(const u of[7,8])for(const a of[0,1])for(const b of[0,1])for(const c of[0,1]){
 const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10,q=(r+1)%10+(r+c)%10;
 const cond=true;
 const outcome=u===7 ? q>=1&&q<=8&&(q!==2||(t===15&&r===10&&a===0&&b===0&&c===1))&&(q!==3||(t===15&&r===11&&a===0&&b===1&&c===0))&&(q!==5||(t===16&&r===12&&a===1&&b===0&&c===0))
 : q>=9&&q<=16&&(q!==9||(t===17&&r===14&&a===0&&b===0&&c===0))&&(q!==11||(t===17&&r===15&&a===0&&b===1&&c===0))&&(q!==14||(t===18&&r===16&&a===1&&b===0&&c===1));
 add(u===7?"seven_exact_rows":"eight_exact_rows",[a,b,c,t,r,q],cond,outcome);
}
for(const u of[7,8])for(const a of[0,1])for(const b of[0,1]){
 const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10;
 add("outgoing_low_bits",[u,a,b,t,r],true,div(u+1,10)===0&&div(t,10)===1&&div(r+1,10)===1);
}
for(const q of[1,6,10,15])for(const d of[0,1]){
 const v=q%10+2+div(q+d,10);add("forbidden_Q_from_B_small",[q,d,v],true,v===3||v===8);
}
for(let u=7;u<=9;u++)for(const a of[0,1])for(const b of[0,1])for(const c of[0,1]){
 const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10;
 const cond=div(u+a,10)===0&&div(t+b,10)===1&&div(r+c,10)===0;
 add("low011_high010",[u,a,b,c,t,r],cond,u===7&&a===0);
}
for(let q=0;q<=18;q++)for(let dd=0;dd<=19;dd++){
 const d=div(q+dd,10),v=(q+1)%10+(14+d)%10;
 add("fourteen_growing_next_Q",[q,dd,d,v],d<=1&&v<=4,q===9&&d===0&&dd===0&&v===4);
}
for(let u=9;u<=18;u++)for(const a of[0,1])for(const b of[0,1])for(const c of[0,1]){
 const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=(r+1)%10+(r+c)%10;
 const cond=div(u+a,10)===1&&div(t+b,10)===0&&div(r+c,10)===1&&q===9;
 add("low011_high101_Q9",[u,a,b,c,t,r,q],cond,u===13&&t===6&&r===14&&a===0&&b===1&&c===0);
}
for(const e of[0,1])for(const f of[0,1]){
 const v=4%10+(4+e)%10,small=(v+1)%10+(v+f)%10;
 add("future_C9",[e,f,v,small],div(v+f,10)===0&&small<=9,v===9&&e===1&&f===0);
}
for(let q=1;q<=8;q++)add("seven_final_filter",[q],![1,2,3,5,6].includes(q),[4,7,8].includes(q));
for(let q=9;q<=16;q++)add("eight_final_filter",[q],![9,10,11,15].includes(q),[12,13,14,16].includes(q));
for(const q of[5,14])for(const d of[0,1])add("five_or_fourteen_B7",[q,d],true,q%10+2+div(q+d,10)===7);
const vals=[13,6,14,9,4,9],low=[0,1,1,1,0,1],high=[0,1,0,0,1,0],after=[1,0,1,1,0,1];
add("forced_endpoint_six_carries",[...vals,...low,...high,...after],true,vals.every((x,i)=>div(x+low[i],10)===after[i])&&
 ((13+0)%10+(13+0)%10===6)&&((6+1)%10+(6+1)%10===14)&&((14+1)%10+(14+0)%10===9)&&
 ((9+1)%10+(14+0)%10===4)&&((4+0)%10+(4+1)%10===9)&&((9+1)%10+(9+0)%10<=9));
return{schema:"p196-source281-independent-current-scalar-cases-v1",source:load("cap_review281_source").pin,
 count:rows.length,applicable:rows.filter(x=>x.condition).length,failed:rows.filter(x=>!x.pass),groups:groupCounts,cases:rows,
 coverage_qualification:[
 "Independent closed substitutions for the new stated finite implications,not the author's788-case script.",
 "For fourteen_next_Q_nine, q<=18 and d=(q+dd)/10<=1 imply dd<=19; every such scalar row is included.",
 "For low011_high101_Qnine, u<=18 and (u+a)/10=1 with a<=1 imply9<=u<=18.",
 "All rows include failed hypotheses and are retained; compatibility is not an admissible trajectory or196 ancestry.",
 "The unbounded Nat inequalities are independently justified from division/modulo bounds in the mathematical assessment;no finite test replaces those proofs."
 ],native_execution:false,old_suite_execution:false};

