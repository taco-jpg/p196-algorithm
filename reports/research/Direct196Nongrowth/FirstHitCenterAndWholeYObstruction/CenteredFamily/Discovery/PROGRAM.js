function analyzeCenteredFFamily(I){
const checks=[];function ck(id,ok,detail={}){checks.push({id,passed:!!ok,detail});}
function trans(q){let c=[0],o=[];for(let i=0;i<q.length;i++){const x=q[i]+c[i];o.push(x%10);c.push(Math.floor(x/10));}const digits=c[q.length]?[...o,c[q.length]]:o;return{carry:c,output:o,grow:c[q.length],next:digits.map((v,i)=>v+digits[digits.length-1-i])};}
const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
function make(c,h4,h5){const L=2*c+1,p=[18,16,13,5,h4,h5];return Array.from({length:L},(_,i)=>{const j=Math.min(i,L-1-i);return j<6?p[j]:j===c?16:9;});}
function best(a,start,end,allowed){let ans=null;for(let i=start;i<end;){let j=i+1;while(j<end&&a[j]===a[i])j++;if(allowed.includes(a[i])&&(!ans||j-i>ans.end-ans.start))ans={start:i,end:j,value:a[i]};i=j;}if(!ans)throw Error("No run");return ans;}
function profile(a,c,allowed){const mid=Math.floor(a.length/2),l=best(a,0,mid,allowed),r=best(a,mid,a.length,allowed);return{length_delta:a.length-2*c,prefix:a.slice(0,l.start),left:{value:l.value,count_offset:l.end-l.start-c},middle:a.slice(l.end,r.start),right:{value:r.value,count_offset:r.end-r.start-c},suffix:a.slice(r.end)};}
function expand(p,c){if(c+p.left.count_offset<0||c+p.right.count_offset<0)throw Error("Negative run");return[...p.prefix,...Array(c+p.left.count_offset).fill(p.left.value),...p.middle,...Array(c+p.right.count_offset).fill(p.right.value),...p.suffix];}
const cases=[];for(const h4 of I.fourth_values)for(const h5 of I.fifth_values){
const runs=[];for(const c of I.cuts){let q=make(c,h4,h5);const rows=[];for(let k=0;k<=7;k++){const t=trans(q);rows.push({row:I.row_names[k],time_from_F:k,width:q.length,q,carry:t.carry,grow:t.grow});q=t.next;}
const S=rows[7],si=Math.floor(S.width/2),sn=trans(S.q),nc=trans(sn.next).carry;
const s=S.carry[si]+S.carry[S.width-1-si],t=nc[si]+nc[S.width-1-si];
ck("clocks."+h4+"."+h5+"."+c,JSON.stringify(rows.slice(0,7).map(r=>r.grow))===JSON.stringify([1,1,1,0,0,0,1]),{});
ck("center_guard."+h4+"."+h5+"."+c,S.width===2*c+5&&!guard(S.q[si],s,t),{S_center:S.q[si],source_carry_sum:s,next_carry_sum:t});
ck("center_value."+h4+"."+h5+"."+c,S.q[si]===(h5===6?12:8),{});
runs.push({cut:c,rows,terminal_guard_at_center:{index:si,a:S.q[si],s,t,satisfied:guard(S.q[si],s,t)}});}
const reference=runs.find(r=>r.cut===I.profile_cut),profiles=reference.rows.map(r=>({row:r.row,time_from_F:r.time_from_F,width_delta:r.width-2*I.profile_cut,q:profile(r.q,I.profile_cut,[0,9]),carry:profile(r.carry,I.profile_cut,[0,1]),grow:r.grow}));
for(const r of runs)for(let k=0;k<profiles.length;k++){ck("profile.q."+h4+"."+h5+"."+r.cut+"."+k,JSON.stringify(expand(profiles[k].q,r.cut))===JSON.stringify(r.rows[k].q),{});ck("profile.carry."+h4+"."+h5+"."+r.cut+"."+k,JSON.stringify(expand(profiles[k].carry,r.cut))===JSON.stringify(r.rows[k].carry),{});}
cases.push({f4:h4,f5:h5,profiles,runs});}
return{schema:"p196-centered-F-family-profile-data-v1",status:"FINITE_PROFILE_DISCOVERY_ONLY; UNIFORM_PROOF_PENDING",passed:checks.every(c=>c.passed),checks,cases,scope:{new_profile_calculations:true,saved_graph_replayed:false,old_census_replayed:false,actual196_reachability:false,uniform_proof:false,native:false}};
}