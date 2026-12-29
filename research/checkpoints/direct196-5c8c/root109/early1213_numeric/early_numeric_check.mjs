export function early1213NumericalCheck(){
 const rows=[],checks=[],need=(ok,label)=>{checks.push({label,passed:!!ok});if(!ok)throw Error(label);};
 function reverseDivision(n){let r=0n;while(n>0n){r=10n*r+n%10n;n/=10n;}return r;}
 function digitsDivision(n){const d=[];do{d.push(Number(n%10n));n/=10n;}while(n>0n);return d;}
 let n=196n;
 for(let t=0;t<=100;t++){
  const text=n.toString(),low=text.split("").reverse().map(Number),other=digitsDivision(n),width=low.length;
  need(JSON.stringify(low)===JSON.stringify(other),"independent digit extraction t="+t);
  let v=0n,p=1n;for(const d of low){v+=BigInt(d)*p;p*=10n;}
  need(v===n&&width>=3&&low.every(d=>0<=d&&d<10)&&low[width-1]>0,"canonical finite numeric row t="+t);
  const prefix=low.slice(0,3).map((d,i)=>d+low[width-1-i]);
  const reversed=reverseDivision(n),stringReversed=BigInt(text.split("").reverse().join(""));
  need(reversed===stringReversed,"two reverse algorithms t="+t);
  const excluded=prefix[0]===12&&prefix[1]===13&&(prefix[2]===3||prefix[2]===12);
  if(t<100)need(!excluded,"neither1213-family branch before100 t="+t);
  rows.push({t,value:text,width,low_digits:low,prefix,reverse:reversed.toString(),next:(n+reversed).toString(),family_hit:excluded});
  n+=reversed;
 }
 need(rows[100].value==="44757771534490515617290699271561508443627774644","matches accepted orbit196_100 exact N100");
 need(JSON.stringify(rows[100].prefix)===JSON.stringify([8,8,13]),"matches accepted q100 prefix");
 return{schema:"p196.pre100-1213-computational-observation.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_CERTIFIED",checked_times:[0,99],reference_time:100,rows,checks,check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,early_family_hits:rows.filter(r=>r.t<100&&r.family_hit),native_actions:0,old_certificate_replays:0};
}
