export function continueActual196(anchor) {
const values=[anchor.value],hits={};let current=BigInt(anchor.value),end=2000,checks=0,allAt=null;
const prefix=(str)=>[0,1,2,3].map(i=>Number(str[i])+Number(str[str.length-1-i]));
for(let t=430;t<=end;t++){
  current+=BigInt(current.toString().split("").reverse().join(""));
  const str=current.toString();values.push(str);
  if(t<=2000&&allAt===null){
    checks++;const p=prefix(str);
    if(p[0]===1&&p[1]===7&&p[2]===15&&[10,11,14].includes(p[3])&&!hits[p[3]]){
      hits[p[3]]={time:t,value:str,prefix:p};
      end=Math.max(end,t+7);
      if(Object.keys(hits).length===3){allAt=t;end=t+7;}
    }
  }
}
for(const hit of Object.values(hits)){
  const offset=hit.time-anchor.time;
  hit.rows=values.slice(offset,offset+8);
  hit.widths=hit.rows.map(x=>x.length);
  hit.carries=hit.widths.slice(1).map((w,i)=>w-hit.widths[i]);
  hit.q_prefix=prefix(hit.rows[3]);
  hit.last_source_prefix=prefix(hit.rows[6]);
  hit.final_palindrome=hit.rows[7]===hit.rows[7].split("").reverse().join("");
}
return{status:"COMPUTATIONAL_ONLY",anchor,search_max:2000,checks,all_targets_first_found_at:allAt,last_time:anchor.time+values.length-1,values,hits,unfound:[10,11,14].filter(d=>!hits[d]),prior_rows_recomputed:0,scope:"Actual196 continuation starts from the accepted literal row429. No earlier orbit row is recomputed. All newly generated rows are retained; no global absence claim."};

}
