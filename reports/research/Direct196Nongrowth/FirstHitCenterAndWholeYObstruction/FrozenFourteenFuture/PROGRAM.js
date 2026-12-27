function analyzeFourteenFuture(I){
const checks=[];function ck(id,ok,detail={}){checks.push({id,passed:!!ok,detail});}
const reverse=n=>BigInt([...n.toString()].reverse().join(""));
const step=n=>n+reverse(n);
function row(n,k){
const digits=[...n.toString()].reverse().map(Number),L=digits.length,q=digits.map((a,i)=>a+digits[L-1-i]),carry=[0],output=[];
for(let i=0;i<L;i++){const a=q[i]+carry[i];output.push(a%10);carry.push(Math.floor(a/10));}
const nextDigits=carry[L]?[...output,carry[L]]:output,normalized=BigInt([...nextDigits].reverse().join(""));
ck("normalize."+k,normalized===step(n),{time:k,width:L,grow:carry[L]});
const bad=q.flatMap((value,index)=>value>9?[{index,value,lower:carry[index],reflected:carry[L-1-index]}]:[]);
return {time:k,integer:n.toString(),width:L,digits,q,carry,back:Array.from({length:L+1},(_,i)=>carry[L-i]),grow:carry[L],palindrome:n===reverse(n),high:bad,center_window:q.slice(Math.max(0,Math.floor((L-1)/2)-5),Math.floor(L/2)+6)};
}
let n=BigInt(I.D.integer);const rows=[];for(let k=0;k<=7;k++){rows.push(row(n,k));n=step(n);}
ck("initial_word_reuse",JSON.stringify(rows[0].q)===JSON.stringify(I.D.q),{fixed_witness:I.fixed_witness});
for(let k=0;k<7;k++)ck("adjacent_numeric."+k,step(BigInt(rows[k].integer))===BigInt(rows[k+1].integer),{});
ck("width_start",rows[0].width===I.D.width,{});
const terminal=rows[6],last=rows[7];
ck("terminal_nongrowth_criterion",terminal.grow===0 ? (terminal.high.length===0)===last.palindrome : true,{terminal_grow:terminal.grow,high_count:terminal.high.length,last_palindrome:last.palindrome});
return {schema:"p196-frozen-fourteen-row-new-seven-future-v1",status:"EXACT_FIXED_INTEGER_DATA_ONLY",passed:checks.every(c=>c.passed),checks,rows,clock:rows.slice(0,7).map(r=>r.grow),terminal_source:{time:6,integer:terminal.integer,width:terminal.width,grow:terminal.grow,high:terminal.high},seventh_palindrome:last.palindrome,scope:{same_frozen_D:true,new_graph:false,new_census:false,old_history_replayed:false,actual196_reachability:false,general_word_exclusion:false,native:false}};
}