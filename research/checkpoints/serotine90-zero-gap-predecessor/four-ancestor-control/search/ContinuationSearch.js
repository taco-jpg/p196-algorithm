function inversePrefix(out, growing) {
  let rows=[{prefix:[],low:[0],back:[growing?1:0],delay:null}];
  for(let i=0;i<out.length;i++){
    const next=[];
    for(const s of rows)for(let a=(i===0?1:0);a<=18;a++)for(let b=0;b<=1;b++){
      if(Math.floor((a+b)/10)!==s.back[i])continue;
      const c=Math.floor((a+s.low[i])/10);
      const emitted=growing?(i===0?a+1-10*c:(a+s.low[i])%10+s.delay):2*a+s.low[i]+b-10*(c+s.back[i]);
      if(emitted!==out[i])continue;
      next.push({prefix:[...s.prefix,a],low:[...s.low,c],back:[...s.back,b],delay:(a+b)%10});
    }
    rows=next;
  }
  return rows;
}
function stepWord(q){const c=[0],digits=[];for(const a of q){const t=a+c[c.length-1];digits.push(t%10);c.push(Math.floor(t/10));}if(c[q.length])digits.push(c[q.length]);return{q:q.slice(),carry:c,out:digits.map((a,i)=>a+digits[digits.length-1-i]),number:digits.slice().reverse().join("")};}
function history(q,k){const rows=[];for(let i=0;i<=k;i++){const a=stepWord(q);rows.push(a);q=a.out;}return rows;}

function parents(target){const all=[];for(const growing of [false,true]){const L=target.length-(growing?1:0),m=Math.ceil(L/2);if(L<1)continue;const rows=inversePrefix(target.slice(0,m),growing);for(const r of rows){const valid=L%2===0?r.low[m]===r.back[m]:r.prefix[m-1]%2===0&&r.low[m-1]===r.back[m]&&r.low[m]===r.back[m-1];if(!valid)continue;const q=r.prefix.concat(r.prefix.slice(0,L%2===0?m:m-1).reverse());const h=stepWord(q);if(h.out.join()!==target.join())continue;all.push({q,growing,ports:r,number:h.number});}}return all;}
function realizeResidue11(q,want=0){const L=q.length,m=Math.floor(L/2);let states=[{res:0,low:[],different:false}];for(let i=0;i<m;i++){const next=new Map();for(const s of states)for(let a=Math.max(0,q[i]-9);a<=Math.min(9,q[i]-(i===0?1:0));a++){const b=q[i]-a,res=((s.res+(i%2?-1:1)*a+((L-1-i)%2?-1:1)*b)%11+11)%11,different=s.different||a!==b,key=res+","+different;if(!next.has(key))next.set(key,{res,low:s.low.concat(a),different});}states=[...next.values()];}const center=L%2?q[m]/2:null;if(center!==null&&!Number.isInteger(center))return null;const choices=[];for(const s of states){const res=(s.res+(center===null?0:(m%2?-1:1)*center)+110)%11;if(res!==want||!s.different)continue;const digits=s.low.concat(center===null?[]:[center],s.low.slice().reverse().map((a,j)=>q[m+(L%2)+j]-a)),n=BigInt(digits.slice().reverse().join(""));choices.push({n:n.toString(),digits,residue11:res,residue9:Number(n%9n)});}choices.sort((a,b)=>BigInt(a.n)<BigInt(b.n)?-1:1);return choices[0]||null;}
function palindrome(s){return s===s.split("").reverse().join("");}
function seekRange(m,start,end){const limit=19**(m-3);end=Math.min(end,limit);const out={schema:"p196.different-s-two-ancestor-search.v1",status:"EXACT_INTEGER_EXPLORATION_NOT_LEAN",width:2*m,start,end,limit,counts:{scanned:0,excluded_old_seven:0,clock_and_head:0,all_D_low:0,mod9_S7:0,no_early_palindrome:0,has_parent:0,has_two_parents:0,qualified11zero:0},candidates:[],unmet_examples:[]};for(let mask=start;mask<end;mask++){out.counts.scanned++;let x=mask,half=[5,7,4];for(let j=3;j<m;j++){half.push(x%19);x=Math.floor(x/19);}if(half.slice(0,7).join()==="5,7,4,11,13,12,0"){out.counts.excluded_old_seven++;continue;}const S=half.concat(half.slice().reverse()),h=history(S,8);if(h.slice(0,8).map(r=>r.carry[r.q.length]).join("")!=="01000100"||h[2].q.slice(0,3).join()!=="1,6,4"||h[2].q[3]<9||h[5].q.slice(0,3).join()!=="10,9,9")continue;out.counts.clock_and_head++;if(!h[8].q.every(x=>x<=9))continue;out.counts.all_D_low++;if(half.reduce((a,b)=>a+b,0)%9!==7)continue;out.counts.mod9_S7++;if(!h.slice(0,8).every(r=>!palindrome(r.number)))continue;out.counts.no_early_palindrome++;const ps=parents(S);if(ps.length)out.counts.has_parent++;let has2=false;for(const B of ps){for(const A of parents(B.q)){has2=true;const realization=realizeResidue11(A.q);const reasons=[];if(!realization)reasons.push("no nonpalindromic canonical A realization modulo11=0");if(palindrome(A.number))reasons.push("B is an earlier palindrome");if(palindrome(B.number))reasons.push("S is an earlier palindrome");const rec={mask,half,A:A.q,B:B.q,S,growthAB:[Number(A.growing),Number(B.growing)],actualB:A.number,actualS:B.number,realization,forward:h,unmet:reasons};if(!reasons.length){out.counts.qualified11zero++;out.candidates.push(rec);}else if(out.unmet_examples.length<12)out.unmet_examples.push(rec);}}if(has2)out.counts.has_two_parents++;}return out;}
return seekRange(INPUT.m,INPUT.start,INPUT.end);
