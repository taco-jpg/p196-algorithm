const checks=[];function ck(name,ok){if(!ok)throw Error(name);checks.push(name);}
const rev=n=>BigInt(String(n).split("").reverse().join(""));
const results=[];
for(const target of input.targets){
 const digits=[...target].reverse().map(Number), cases=[];
 for(const growth of [0,1]){
  const L=digits.length-growth, completed=[], trace=[];
  if(growth===1&&digits[L]!==1){cases.push({growth,L,profiles:[],reason:"leading carry is not1"});continue;}
  let states=[{i:0,low:0,high:growth,prefix:[]}],visit=0;
  while(states.length){const s=states.pop(),j=L-1-s.i;if(++visit>input.state_limit)throw Error("explicit state limit");
   if(s.i>j){if(s.low===s.high)completed.push([...s.prefix,...s.prefix.slice().reverse()]);continue;}
   if(s.i===j){const q=digits[s.i]+10*s.high-s.low;if(q>=0&&q<=18&&q%2===0)completed.push([...s.prefix,q,...s.prefix.slice().reverse()]);continue;}
   const edges=[];
   for(const lowNext of [0,1])for(const highPrev of [0,1]){
    const q=digits[s.i]+10*lowNext-s.low,q2=digits[j]+10*s.high-highPrev;
    if(q!==q2||q<0||q>18||(s.i===0&&q===0))continue;
    edges.push({q,lowNext,highPrev});states.push({i:s.i+1,low:lowNext,high:highPrev,prefix:s.prefix.concat(q)});
   }
   trace.push({i:s.i,j,low:s.low,high:s.high,prefix:s.prefix,edges});
  }
  const unique=new Map(completed.map(q=>[q.join(","),q]));
  const profiles=[...unique.values()].map(q=>{
   const d=Array(L).fill(0);
   for(let i=0;i<L;i++){const j=L-1-i;if(i>j)break;if(i===j)d[i]=q[i]/2;else{d[j]=Math.min(9,q[i]);d[i]=q[i]-d[j];}}
   const n=BigInt(d.slice().reverse().join(""));
   ck("actual numeric reverse-add "+target+" "+growth+" "+profilesCounter(),n+rev(n)===BigInt(target));
   ck("canonical positive "+String(n),n>0n&&String(n).length===L&&d.every(x=>Number.isInteger(x)&&0<=x&&x<=9));
   return {columns:q,representative:String(n),reverse:String(rev(n)),digits_lsd_first:d};
  });
  cases.push({growth,L,visited_states:visit,profile_count:profiles.length,profiles,complete_transition_trace:trace});
 }
 results.push({target,target_width:digits.length,residue_mod11:Number(BigInt(target)%11n),cases});
}
let count=0;function profilesCounter(){return count++;}
return {schema:"p196-two-exact-finite-seed-inverse-data-v1",status:"FINITE_DATA_NOT_LEAN_VERIFIED",scope:"Only these two exact numeric seeds; no all-representations or196 ancestry claim.",results,checks,check_count:checks.length,native:0};
