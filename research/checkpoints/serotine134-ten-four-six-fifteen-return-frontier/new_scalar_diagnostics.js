function newScalarDiagnostics(){
 const bits=[0,1],rows=[],failures=[];let tested=0;
 const add=(name,params,predicate,conclusion)=>{const satisfiers=[];for(let x=0;x<=18;x++)for(const l of bits)for(const h of bits){tested++;if(predicate(x,l,h)){const ok=conclusion(x,l,h);satisfiers.push({x,l,h,ok});if(!ok)failures.push({name,params,x,l,h});}}rows.push({name,params,satisfiers});};
 const ng=(x,lo,hi,y,l,h)=>l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
 for(const b of bits)add("ng_zero_zero_six_fifteen",{b},(x,l,h)=>ng(x,0,0,6+9*b,l,h),(x,l,h)=>x===3+4*b&&l===0&&h===b);
 for(const b of bits)for(const e of bits)for(const c of bits)add("ng_zero_bit_terminal_fourth",{b,e,c},(x,l,h)=>ng(x,0,b,5+2*e+9*c,l,h),(x,l,h)=>x===2+10*b+e+5*c&&l===b&&h===1-c);
 for(const b of bits)add("ng_one_zero_three_seven",{b},(x,l,h)=>ng(x,1,0,3+4*b,l,h),(x,l,h)=>x===1+2*b&&l===0&&h===0);
 for(const b of bits)for(const e of bits)add("ng_zero_zero_seven_seventeen",{b,e},(x,l,h)=>ng(x,0,0,7+10*b+e,l,h),(x,l,h)=>x===3+5*b+e&&l===0&&h===1-e);
 for(const e of bits)add("ng_one_one_three_four",{e},(x,l,h)=>ng(x,1,1,3+e,l,h),(x,l,h)=>x===11&&l===1&&h===e);
 const growingRows=[];
 for(const a of bits)for(const h of bits)for(const b of bits){const satisfiers=[];for(let x=0;x<=18;x++){tested++;if(a===Math.floor((x+h)/10)&&6+9*b===(x+1)%10+(14+a)%10){const ok=b===0&&x===1+9*a;satisfiers.push({x,ok});if(!ok)failures.push({name:"growing_third",x,a,h,b});}}growingRows.push({name:"growing_third",a,h,b,satisfiers});}
 for(const a of bits)for(const v of bits)for(const t of bits)for(const e of bits)for(const c of bits){const satisfiers=[];for(let x=0;x<=18;x++){tested++;if(v===Math.floor((x+t)/10)&&5+2*e+9*c===(x+a)%10+(1+9*a+v)%10){const ok=c===0&&x===4+2*e+9*v;satisfiers.push({x,ok});if(!ok)failures.push({name:"growing_fourth",x,a,v,t,e,c});}}growingRows.push({name:"growing_fourth",a,v,t,e,c,satisfiers});}
 return{schema:"p196-task52-new-bounded-scalar-diagnostics-v1",cases:rows.length+growingRows.length,tested_states:tested,ng_rows:rows,growing_rows:growingRows,counterexamples:failures,old_cases_replayed:0,proof_status:"SOURCE_ONLY_UNCOMPILED"};
}
