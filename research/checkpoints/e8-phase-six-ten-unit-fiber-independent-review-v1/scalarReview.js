function scalarReview(){
 const rows=[],q=x=>Math.floor(x/10),m=x=>x%10;
 const record=(name,domain,seen,accepted,conclusion)=>{if(accepted.some(x=>!conclusion(x)))throw Error("Counterexample "+name);rows.push({name,domain,enumerated:seen,antecedent_solutions:accepted.length,solutions:accepted,status:"PASS_FINITE_ARITHMETIC_ONLY"});};
 let a=[],n=0;
 for(let w=0;w<=18;w++)for(let c=0;c<=1;c++)for(let g=0;g<=1;g++)for(let f=0;f<=1;f++){n++;const b=m(w+1)+m(w+c),y=m(b)+q(b+g);if(b<=18&&y<=18&&q(w+c)===0&&q(y+f)===0&&m(y+1)+m(y+f)===10)a.push({w,c,b,g,y,f});}
 record("second_profile",{w:[0,18],c:[0,1],g:[0,1],f:[0,1],b:"(w+1)%10+(w+c)%10",y:"b%10+floor((b+g)/10)"},n,a,r=>r.y===4&&r.f===1&&((r.w===1&&r.c===1&&r.b===4)||(r.w===6&&r.c===0&&r.b===13)));
 a=[];n=0;for(let z=0;z<=18;z++)for(let h=0;h<=1;h++){n++;const w=m(z)+q(z+h);if(w===1||w===6)a.push({a:z,h,w});}
 record("normalized_one_six",{a:[0,18],h:[0,1],w:"a%10+floor((a+h)/10)"},n,a,r=>r.w===1?(r.a===1||r.a===10):(r.a===6||r.a===15));
 a=[];n=0;for(const b of[4,13])for(let x=0;x<=18;x++)for(let g=0;g<=1;g++)for(let f=0;f<=1;f++){n++;const u=m(x+q(b))+m(b+q(x+g)),z=m(u)+m(u+f);if(u<=18&&q(u+f)===1&&(z===1||z===10))a.push({b,x,g,u,f,z});}
 record("third_profile",{b:[4,13],x:[0,18],g:[0,1],f:[0,1],u:"(x+floor(b/10))%10+(b+floor((x+g)/10))%10",z:"u%10+(u+f)%10"},n,a,r=>r.u===10&&r.f===1&&r.z===1&&(r.x===6||r.x===15));
 a=[];n=0;for(let z=0;z<=18;z++)for(let f=0;f<=1;f++){n++;const x=m(z)+m(z+f);if(q(z+f)===1&&(x===6||x===15))a.push({z,f,x});}
 record("high_six_fifteen",{z:[0,18],f:[0,1],x:"z%10+(z+f)%10"},n,a,r=>r.z>=13);
 a=[];n=0;for(let z=0;z<=18;z++)for(let f=0;f<=1;f++){n++;const x=m(z)+m(z+f);if(q(z+f)===0&&(x===6||x===15))a.push({z,f,x});}
 record("low_six_fifteen",{z:[0,18],f:[0,1],x:"z%10+(z+f)%10"},n,a,r=>(r.z===3&&r.f===0&&r.x===6)||(r.z===7&&r.f===1&&r.x===15));
 a=[];n=0;for(const b of[6,15])for(let z=0;z<=18;z++)for(let f=0;f<=1;f++){n++;if(m(z+q(b))+m(b+q(z+f))===7)a.push({b,z,f});}
 record("even_six_seven",{b:[6,15],z:[0,18],f:[0,1]},n,a,r=>r.z===1||r.z===10);
 a=[];n=0;for(let z=0;z<=11;z++)for(let h=0;h<=1;h++)for(let g=0;g<=1;g++){n++;const x=m(z)+m(z+h),v=m(x+1)+m(15+q(x+g));if(q(z+h)===1)a.push({a:z,h,x,g,v});}
 record("last_small_output",{a:[0,11],h:[0,1],g:[0,1],x:"a%10+(a+h)%10",v:"(x+1)%10+(15+floor((x+g)/10))%10"},n,a,r=>r.v<=9);
 return{schema:"e8-early-clock-seven-local-scalar-independent-review-v1",status:"PASS_COMPUTATIONAL_CROSSCHECK_NOT_KERNEL_PROOF",records:rows,compiled:false,global_graph_queries:0};
}
