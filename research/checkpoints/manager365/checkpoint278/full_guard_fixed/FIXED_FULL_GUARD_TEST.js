return function(seed,expected){
function row(v){const s=v.toString(),d=[...s].reverse().map(Number),L=d.length,q=d.map((x,i)=>x+d[L-1-i]),c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return {value:s,digits_lsf:d,width:L,columns:q,carries:c,palindrome:s===[...s].reverse().join("")};}
const next=n=>n+BigInt([...n.toString()].reverse().join(""));
const rows=[row(BigInt(seed))];for(let i=0;i<3;i++)rows.push(row(next(BigInt(rows.at(-1).value))));
const A=rows[0],R=rows[1],S=rows[2],L=A.width;
const mix=(x,y,a,b)=>(y+Math.floor((x+a)/10))%10+(x+Math.floor((y+b)/10))%10;
const lowGuard=(a,l,h)=>(a===9&&l+h>=1)||(a!==9&&2*(a%10)+l+h<=9);
const coefficients=Array.from({length:L+1},(_,i)=>i===0||i===L?A.columns[0]%10+1:mix(A.columns[i-1],A.columns[i],A.carries[i-1],A.carries[L-1-i]));
const guards=coefficients.map((a,i)=>({i,a,left:R.carries[i],right:R.carries[L-i],holds:lowGuard(a,R.carries[i],R.carries[L-i])}));
const checks={source_head13:A.columns[0]===13,clock100:A.carries[L]===1&&R.carries[L+1]===0&&S.carries[L+1]===0,widths:A.width+1===R.width&&R.width===S.width&&S.width===rows[3].width,source_coefficients_are_actual_first_successor:coefficients.every((a,i)=>a===R.columns[i]),full_SourceGuard:guards.every(x=>x.holds),first_relative_palindrome3:rows.slice(0,3).every(x=>!x.palindrome)&&rows[3].palindrome,final_pre_palindrome_all_low:S.columns.every(x=>x<=9),expected_states:!expected||expected.every((v,i)=>rows[i].value===v)};
return {schema:"fixed-head13-full-guard-test-v1",classification:"COMPUTATIONAL_FIXED_WORD_ONLY_NO_ACTUAL196_ATTACHMENT",seed,rows,sourceCoefficients:coefficients,guards,checks,relative_start_only:true,sourceGuard_definition:"e5d5d29cb75f6f56f11b506034a4caf278272d4b",arbitrary_seed_survey:false};
};