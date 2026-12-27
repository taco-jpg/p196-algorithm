function createPrefixTransducer(){
 const initial=h=>({overflow:h,low:0,high:h,delay:h===0?-1:1,started:false});
 const next=(s,x,b)=>({overflow:s.overflow,low:Math.floor((x+s.low)/10),high:b,delay:s.overflow===0?-1:(x+b)%10,started:true});
 const emit=(s,x,b)=>s.overflow===0?(x+s.low)%10+(x+b)%10:(x+s.low)%10+Math.max(s.delay,0);
 const choices=(s,y)=>{const out=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){if(!s.started&&x===0)continue;if(Math.floor((x+b)/10)!==s.high||emit(s,x,b)!==y)continue;out.push({x,state:next(s,x,b)});}return out;};
 return {initial,next,emit,choices};
}

const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", gs=[0,0,0,1,1];
const T=createPrefixTransducer();
const decode=k=>[...k].map((ch,i)=>{const c=chars.indexOf(ch);return{overflow:gs[i],low:Math.floor(c%4/2),high:c%2,delay:Math.floor(c/4)-1,started:true};});
const encode=p=>p.map(s=>chars[(s.delay+1)*4+s.low*2+s.high]).join("");
const step=function step(k,y){let paths=[{states:[],inputs:[],output:y}];for(const st of decode(k)){const next=[];for(const p of paths)for(const c of T.choices(st,p.output))next.push({states:[...p.states,c.state],inputs:[...p.inputs,c.x],output:c.x});paths=next;}return paths.map(p=>({inputs:p.inputs,target:encode(p.states)}));};
const centres=function centres(k){const accepted=[],passed=[];const states=decode(k).reverse();for(let d=-1;d<10;d++){let a=d<0?[]:[2*d],ok=true;for(const st of states){let c=st.low;const digits=[];for(const x of a){digits.push((x+c)%10);c=Math.floor((x+c)/10);}if(c!==st.high){ok=false;break;}if(st.overflow===1)digits.push(Math.max(st.delay,0));a=digits.map((x,i)=>x+digits[digits.length-1-i]);}if(ok){passed.push({centre:d<0?[]:[2*d],final:a});if(a.every(x=>x===0||x===11))accepted.push({centre:d<0?[]:[2*d],final:a});}}return{accepted,passed};};
function computeClosure(){
 const nodes=["ABDgg","ABDgl"],seen=new Set(nodes),records=[];let index=0,edges=0;
 while(index<nodes.length&&nodes.length<4096&&edges<30000){const k=nodes[index++],out=[0,11].map(y=>({y,choices:step(k,y)}));for(const o of out)for(const c of o.choices){edges++;if(!seen.has(c.target)){seen.add(c.target);nodes.push(c.target);}}records.push({key:k,outputs:out,centres:centres(k)});}
 return {status:"COMPUTATIONAL_EVIDENCE_ONLY",roots:["ABDgg","ABDgl"],complete:index===nodes.length,nodes,records,expanded:index,edges,accepting:records.filter(r=>r.centres.accepted.length).map(r=>({state:r.key,choices:r.centres.accepted})),carryPassed:records.filter(r=>r.centres.passed.length).map(r=>({state:r.key,choices:r.centres.passed})),source:"Exact five-row growth00011 original-transducer JS evaluator; centre algorithm follows selected c68."};
}
console.log(JSON.stringify(computeClosure()));
