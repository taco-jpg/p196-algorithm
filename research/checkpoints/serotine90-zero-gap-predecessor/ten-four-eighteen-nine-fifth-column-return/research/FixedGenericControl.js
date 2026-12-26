(function(){
const v=[10,4,5,5,18,9,0,9,18,5,5,4,10];
function rowData(q){
 const L=q.length,c=[0];
 for(let i=0;i<L;i++)c.push(Math.floor((q[i]+c[i])/10));
 const digits=q.map((x,i)=>(x+c[i])%10);
 if(c[L]===1)digits.push(1);
 const next=digits.map((x,i)=>x+digits[digits.length-1-i]);
 const admissible=L>0&&q[0]>0&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&q.every((x,i)=>x===q[L-1-i])&&(L%2===0||q[(L-1)/2]%2===0);
 return{width:L,row:q,carries:c,clock:c[L],output_digits_lsf:digits,next_width:digits.length,next_row:next,admissible};
}
const records=[];let q=v;
for(let edge=0;edge<4;edge++){const r=rowData(q);records.push(r);q=r.next_row;}
const initialDigits=[9,4,5,5,9,9,0,0,9,0,0,0,1];
let n=BigInt([...initialDigits].reverse().join(""));
const numeric=[];
for(let time=0;time<=4;time++){
 const ds=n.toString().split("").reverse().map(Number);
 const pairs=ds.map((x,i)=>x+ds[ds.length-1-i]);
 numeric.push({time,value:n.toString(),digits_lsf:ds,width:ds.length,paired:pairs,canonical:ds.at(-1)>0&&ds.every(x=>x>=0&&x<=9),mod11:Number(n%11n),mod3:Number(n%3n)});
 if(time<4)n+=BigInt(n.toString().split("").reverse().join(""));
}
const rows=[...records.map(r=>r.row),q];
if(!records.every(r=>r.admissible)||!numeric.every((r,i)=>JSON.stringify(r.paired)===JSON.stringify(rows[i])))throw Error("SAME canonical control mismatch");
const [vr,cr,br,ar]=records;
const fifth=ar.row[4]===9&&br.row[4]===9&&cr.row[4]===14&&ar.carries[5]===0&&br.carries[5]===0&&cr.carries[5]===1&&ar.carries[ar.width-5]===1&&br.carries[br.width-5]===1&&cr.carries[cr.width-5]===0;
if(!fifth||JSON.stringify(q.slice(0,4))!==JSON.stringify([10,4,18,9]))throw Error("Target/addendum mismatch");
return{schema:"p196-fixed-four-edge-104189-collar-control-v1",status:"EXPLICIT_FIXED_ARITHMETIC_ONLY_NATIVE_PENDING",seed:numeric[0].value,records,numeric,all_four_full_joins:true,all_four_admissibilities:true,clock_word:records.map(r=>r.clock).join(""),source_widths:records.map(r=>r.width),target:q,target_prefix:q.slice(0,4),fifth_column_addendum_holds:fifth,source_widths_V_C_B_A:{V:13,C:14,B:14,A:14},claim_limits:"One explicit non-196 history. Its seed is0 modulo3 and4 modulo11, so this is not a control satisfying actual196 modular invariants. No graph/census, actual196 occurrence or arbitrary-width construction claim.",candidate_enumeration:false};
})